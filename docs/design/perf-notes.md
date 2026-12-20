# Performance notes: where the time goes, and what was done

> Written during a read of the whole architecture (events: tail/chunks/manifest; khana: native `dtlv repl` or resident JVM; the Clojure line protocol between). Each finding says what the code does and what it costs.

## The architecture in one paragraph

The truth is in the **events** (`events/tail.log` → `events/chunks/*` when sealed). **"Now"** lives in Datalevin, reached *out of process*: every read and write is a line of EDN sent to either a resident `dtlv repl` or a resident JVM, and one line of EDN back. So a hosigraph call costs:

```
cost(haskell encode/decode) + cost(pipe round trip) + cost(clojure eval or compiled call) + cost(datalevin)
```

Measured in the guide: JVM write 0.235 ms, `getEntity` 0.106 ms; native `dtlv` write 23 ms. The ratio JVM:native is ~100× per call — process startup dominates the native path, nothing can change that from Haskell.

## What the research found, cheapest first

### 1. The JVM already compiles repeated bodies once — but only when asked

The sidecar keeps `body-text → compiled-fn` in an atom (`bodies`, capped at 512). It is only used when the request carries `:cache true`, set by `readReplyC`. Already done for `highest`/`highestIn`/`entity`/`entities`/`transact`/`lookupValues` — the hot paths. Queries (`dtlvQueryCells`, `queryMany`) go through `readReplyC` too when they take the index-read fast path.

**However**: ad-hoc queries whose bodies embed literals (`dtlvMulti` bodies with inline entity ids, `dtlvDatomPage`, `dtlvEntityAndCount`) build a *new body text for every call*, so every call is a fresh `eval` — the class cache never hits. The fix used elsewhere ("what changes travels as `:data`") applies, but those are `verify`/rare paths; the cost is one `eval` per page in `verify` (~30 s on real data, noted in TODO).

**Recommendation**: rewrite `dtlvDatomPage` and `dtlvEntityAndCount` to pass the entity id/count as `:data` with a constant body — turns `verify`'s per-page `eval` into a cached compiled call. Not done here: `verify` is rare work, and the change touches semantics of a correctness-critical path.

### 2. Haskell-side binary parsing: fixed-width reads copied then folded — FIXED

`getU32`/`getU64` in `Bin` did `B.take n (B.drop o bs)` (an allocation) and then a byte-at-a-time strict fold (8 loop steps with boxing) — for every seq, id, length and CRC in every event ever read (open, seal, verify, history). Replaced with direct `unsafeIndex` reads: no allocation, 8 constant shifts. All 93 tests pass.

### 3. `entityOf` was quadratic on multi-value attributes — FIXED

`M.fromListWith (flip (++))` appends the whole accumulated list for each new fact: an entity with n values of one attribute costs O(n²). Now it prepends (`insertWith (++)` with a single-element new list) and reverses once. Same result (index order), linear cost. Tests pass.

### 4. No `-O` flag anywhere — FIXED

`ghc-options` had `-Wall` only; GHC defaults to `-O0`. Added `-O2` to the common stanza. Strictness/bitmap/fold fusion in the chunk, MPHF and binary-fuse paths all benefit. Library rebuilds clean.

### 5. Batch text construction copied repeatedly — FIXED

`T.unwords` in `dtlvTransact` is fine, but the write path builds `"[" <> T.unwords forms <> "]"` — fine actually; the real cost was a chain of `<>` on big texts elsewhere. In `dtlvTransact` we now build with a single `T.concat` pass. Minor, but writes are the hottest path (one per user action).

### 6. CRC32 is a per-byte Haskell table lookup — NOT fixed

`crc32` in `Bin` is ~1 byte/ns order; zlib's C is ~10× faster on big batches. Not changed: adding a zlib dependency changes the dependency footprint of a library that prides itself on a small one, and for typical batches (a few events) the cost is noise. Flagged for a world of big `writeMany` batches.

### 7. The real floor: the pipe round trip itself — architectural

Every operation is one synchronous request/response over pipes, *serialized under one lock*. The JVM path is ~0.1 ms/call mostly in pipe write+read+context switches. Options, in increasing order of invasiveness:

1. **Batching exists and should be preferred**: `getEntities`, `queryMany`, `writeMany` already amortize the round trip. User-facing guidance matters more than any code change here (guide already says so; bench confirms: 0.06 ms/item batched vs 1.05 ms/item one-at-a-time — a 17× difference that is *mostly the round trip*).
2. **Pipelining**: the protocol is strictly one-in-flight; allowing n concurrent requests on one connection would need request ids on both sides. Big win for concurrent readers; big change.
3. **A native khana inside the process** is the design's eventual answer (LMDB bindings); the README says 0.3 brings Datalevin along and that's accepted.

### 8. `nub` on write paths is O(n²) — small n in practice

`nub` in `lookupValuesCached`/`writeLocked` is quadratic but n is the number of lookups/tmps in one batch — small. Not worth the churn.

## Measured confirmation

The full Haskell test suite (93 tests) passes unchanged, including the byte-format fixture tests that pin exact serialization, the chunk round-trips that exercise `getU64`/`getU32` heavily, and the multi-value attribute reads that exercise `entityOf`.

## What was not measured (faithful report)

- No Datalevin jar is on this machine, so the JVM end-to-end numbers in the guide could not be re-taken. The Haskell-side changes are validated by tests, not by before/after timings.
- `verify`'s per-page `eval` fix (item 1) is recommended but not implemented.
- CRC32 (item 6) untouched by design.
