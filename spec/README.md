# hosigraph, as a Lean model

A small model of hosigraph's architecture (events, the khana, sealing, erase, readers, backends, sharing, public
ids), with its contracts as theorems.  It is not the code: it is what the code means, written down where it can be
checked.  Every theorem proved, no `sorry` (only Lean's standard axioms).

    lake build            # Lean 4.36.0, Mathlib v4.36.0, CSLib v4.36.0, Iris (lake fetches them; `lake exe cache get`)

CI (`.github/workflows/spec.yml`) runs the same `lake build` on every change under `spec/`: the proofs, and the
Veil model checks, traces and invariants, which run as part of the build (a ❌ in the log fails the job).

Libraries.  Lean 4 keeps no compatibility between versions: every library must be on the same Lean and the same
Mathlib.  On 4.36.0 these are required: Mathlib, CSLib (transition systems, bisimulation, CCS, Kleene algebra, a cost
monad `TimeM`), Iris (concurrent separation logic), and three vendored ports in `vendor/`:

- `vendor/SampCert`: SampCert (verified differential privacy and samplers, Apache-2.0), moved from Lean 4.34.1 to
  4.36.0 with proof-only repairs (`vendor/SampCert/VENDORED.md`).
- `vendor/DBSP`: the DBSP theory (streams, incrementalisation, Z-sets, relational and recursive queries, BSD-2),
  ported from Lean 3 by hand, every file, examples included (`vendor/DBSP/VENDORED.md`).
- `vendor/veil`: Veil (transition-system specifications checked by SMT through cvc5, by model checking and by
  proof, Apache-2.0) and the seven packages it needs, moved from Lean 4.35.0 to 4.36.0 (`vendor/veil/VENDORED.md`).
  Building it downloads the cvc5 1.3.2 release and compiles a C++ binding with `clang -stdlib=libc++`, so the
  libc++ headers must be installed (`libc++-dev` on Debian and Ubuntu).

Six libraries are built: `Hosigraph` (the model, on Mathlib and CSLib only; `Hosigraph/Lib.lean` reads P1 as a
CSLib transition system, `mtr_iff`), `HosigraphViews` (views as DBSP streams, `Hosigraph/Views`),
`HosigraphProtocol` (protocols checked with Veil, `Hosigraph/Protocol`), `HosigraphGhost` (Iris,
`Hosigraph/Ghost`), `HosigraphPrivacy` (SampCert, `Hosigraph/Privacy`), and `HosigraphLibs`
(`Hosigraph/Libs.lean`: every library loaded together with the model).  VCVio is on 4.36.0 and would join, but is large and about cryptography; it is left out.

## Start here: `Core` and `Impl`

`Core` is the verification core: two principles and what follows from them, with no hosigraph types in it.
`Impl` is hosigraph split the way the principles cut it; each module is a part an implementation has, with the
law it must keep.  `Spec`, `Design` and `Hole` below are the meaning (`Spec.step`, `Design.registry`) that `Impl`
is proved against, and the path that led here.

    P1  The history is a list of events, and it only grows: a write appends.  Erasing is an event.
    P2  Every view is a summary: each event gives an element of a monoid; the view is their product.

| module | what it is | what it proves |
|---|---|---|
| `Core/History` | P1: growing is being a prefix (a left factor) | a cut reads the same after any growth (`take_stable`) |
| `Core/Summary` | P2: `Summary`, `run` | `run_append`, `run_flatten` (sealing), `run_perm` (any order, for a commutative monoid), `pair_run` (two views are one), `foldl_eq` (every fold is a summary) |
| `Core/Store` | a store keeping a view: `absorb`, and `read` (what it means, never computed); one law | `read_build`; with `Merge`, chunks built alone and merged in any order (`Merge.chunks`) |
| `Core/Kept` | the log, a store, and `folded` between them | the invariant kept by a write, an uncertain write, a catch-up; a reader's snapshot is one moment |
| `Core/Lattice` | an idempotent commutative view is a join-semilattice (Mathlib's `SemilatticeSup`) | only which events count, not how often (`run_eq_of_mem_iff`); chunks may overlap (`Merge.cover`); catching up may start at or before `folded` (`catchUpFrom_inv`) |
| `Impl/Event` | `Ev` = an operation or an erasure; the log stamps seqs from `next` | seqs only increase (`Seqs`) |
| `Impl/Khana` | the khana: a cell per fact, joined by max; one key per write | `lww_correct`: what Spec's fold says, for any increasing seqs; `khana_chunks` |
| `Impl/Erase` | the erased ids, a set under union; the khana is not touched | a query (erased set, then khana) is exact (`query_correct`); dropping erased records from files changes no answer (`cleanup_invisible`) |
| `Impl/Registry` | public ids: first binding by seq wins | `registry_correct`: what Design 3's fold says |
| `Impl/Lattice` | the khana, the registry and the erased ids are each "take the larger": `hosiS` is idempotent (`Lww.mul_eq_sup`: Mathlib's `⊔`) | `recover_from_start`: recovery needs no `folded`; `rebuild_cover`: overlapping chunks |
| `Impl/Merge` | two worlds that share a past and went apart, merged: their khanas joined | `merge_comm`, `merge_assoc`, `merge_self`; `merge_eq_run`: the shared past counts once; `merge_meaning`: with seqs unique across the worlds (one order of increasing seq holds the records of both), the merge says what Spec's fold in that order says. Without that: `collide_both`, two worlds set a one-valued attribute with the same seq and both values hold, which no order gives (`collide_no_order`) |
| `Impl/Hosi` | the assembly: `hosiS` = khana × registry × erased, one commutative summary; a `Store` of it is the parameter | `write_ready`, `uncertain_inv`, `recover_ready`, `answers`, `resolves`, `snapshot`, `rebuild` |
| `Lib/Refine` | the truth (a log; a write appends or is refused) and the implementation (accept, uncertain, refuse, and recovery as τ) as CSLib transition systems | `impl_weakBisim`: weakly bisimilar (CSLib's `IsWeakBisimulation`): an uncertain write then a recovery is a write, recovery is invisible; `observe`: a caught-up store reads the truth's views |
| `Lib/Consistency` | hosigraph as a replicated data type (`hosiDT`: a read answers the views of the writes it sees; well defined because the views commute and are idempotent), and runs of calls with an interval and a moment of effect | `linearizable`: calls that take effect inside their intervals (khana-rkt-main's in-process readers, and shared mode) give linearizable histories (CSLib's `Linearizability`), so sequentially consistent; `weak_not_sequential`: the tail and the khana fsynced side by side is not even sequentially consistent (a reader sees a write, the writer dies before the tail's fsync, the reader reads again and does not see it) |
| `Lib/Divergence` | a long read under a busy writer (khana-rkt-main, "Chunks that go away"), on CSLib's `LTS` and its infinite executions | `unpinned_may_starve`: without a pin, an infinite execution in which the reader steps infinitely often and never finishes (each write moves the generation; the reader starts again); `pinned_finishes`: with a pin already taken and checked, once the reader has taken `K + 1` steps it has finished, whatever the writer did (taking the pin is not bounded) |
| `Lib/Cost` | `highestIn` (a seek for each distinct key's run, newest first, then a merge), and walking the attribute and filtering, counted with CSLib's `TimeM` (a seek or a cursor step is one) | `highestIn_time`: at most keys + n, whatever the keys hold, in this cursor model (a backend may seek more: Datalevin's seeks again on tied rows); `highestIn_top`: it gives the newest n of the keys (as many as there are up to n; newest first; all it leaves are older; a key given twice counts once); `walk_quiet`: the walk looks at every fact of other keys newer than the keys' newest (with quiet keys, the whole attribute). The theory side of TODO's comparison with PostgreSQL's `author = any(...)` |

What an implementation is, read off `Impl/Hosi`:

* **one append-only log** of records `(seq, event)`, the writer keeping only `next`;
* **one store**, with one operation, `absorb`, and three tables, each written by "take the larger" on one key:
  per fact the cell (khana), per public id the first binding (registry), the erased ids;
* **`folded`**, stored with the store in the same transaction;
* a **write** is: check the rule on the store, append, absorb; if absorbing fails, `recover` later absorbs from
  `folded`;
* a **read** is a snapshot `(folded, store)`; erasure is a mask at read time;
* **sealing** is computing a chunk's summary once; a **rebuild** builds chunks on as many threads as there are and
  merges them in any order (`Store.Merge`).

A backend (khana-rkt, Datalevin) is right exactly when it is a `Store` of `hosiS`: when `read (absorb st r) =
read st * hosiS.of r`.  That is the one law to test it against; every theorem of `Impl/Hosi` then holds for it.

## Views as streams (`Hosigraph/Views`, DBSP)

| module | what it is | what it proves |
|---|---|---|
| `Views/Delta` | the khana as a Z-set (weight 1 on each fact that holds), and a write's change to it (`delta`: +1, −1; a one-valued create can change two facts, a create of a fact that holds changes none) | `zfold_rep`, `zfold_is_set`: it is Spec's fold; `khana_integral`: the khana over time is DBSP's integral of its changes; `delta_local`, `deltas_abs_le_one`: a change touches one (entity, attribute), by at most 1; `maintained`: a linear, time-invariant view is kept by applying it to each change; `attr_count_maintained`: a count, kept write by write; `lww_zset`: Impl's khana agrees |
| `Views/Incremental` | a view kept beside the khana from its changes (`viewFold Q U`: add `U K d` at each write), a filler of Hole 1 | `viewFold_run`: it holds `Q` of the khana, never recounted; `viewFold_cut`: Hole 1's reader cut, for nothing. A linear view needs only the change (`attrCountFold`: the count of an attribute); the timeline (a follow joined with a post's author, DBSP's `equi_join`) is bilinear and needs the change joined with the khana on each side and with itself (`timeline_step`), a lookup on each followee the write adds or takes away (one key for a create or a remove, two when a one-valued follow is replaced); over a stream, DBSP's incremental join (`timeline_incremental`) |
| `Views/Recursive` | who reaches whom by follows: DBSP's recursive `closure` over the khana's follow edges | `reach_seminaive`: semi-naive evaluation gives the naive answer; `reach_incremental`: kept write by write, as DBSP's optimised incremental closure of the follow edges' change, which is the khana's change filtered and projected; no rebuild from all follows |

## Protocols (`Hosigraph/Protocol`, Veil)

Each is a transition system in Veil: model-checked on a small instance, its invariants proved for every instance
through SMT with the proofs reconstructed in Lean (`veil.smt.trust false`), and, to show the check is not empty,
the same protocol with one step taken out, and a trace that breaks it.

| module | the protocol | what is checked |
|---|---|---|
| `Protocol/ReadView` | khana-rkt-main's read of the past from another process (manifest, khana snapshot, tail with a restart after a seal, chunks), beside a writer that appends, folds, cuts back a refused record and seals | `one_cut`: a finished read holds exactly 1..F, the cut of the khana it took (model check: 4,512 states; invariants proved); `ReadViewNoRetry.gap_without_restart`: without the restart, a seal between the manifest and the tail leaves a record out |
| `Protocol/SealOutside` | TODO "seal outside the lock": the chunks are copied without the events lock, then installed under it, while the writer appends, folds, cuts back and erases | `chunks_ok`: copying only up to `folded` and installing only if the generation is unchanged, the chunks always hold the log (model check: 570 states; invariants proved). Each condition is needed: `SealPastFolded.stale_chunk_after_cut` (a copy past `folded` keeps a record that is cut back), `SealNoGenCheck.stale_chunk_after_erase` (an erase between copy and install puts erased records back). With refusals checked before the log (Design/Check), nothing is cut back; the `folded` bound stays all the same, since it also keeps the copy to fsynced records (`folded` ≤ what is fsynced, `Protocol/Crash`), which this model does not have |
| `Protocol/Crash` | a crash and reopen: the fsynced tail and the khana as last flushed survive; reopen rebuilds a khana ahead of the log, and folds to catch up before it serves reads | `never_lost`: absorbing and acknowledging only fsynced records, a crash never takes a write a client was told about or a reader saw; `reads_have_acked`: a read never misses an acknowledged write, across a crash too; the khana is never ahead of the log (`kh_le_log`, so no rebuild is needed) (model check: 807 states; invariants proved). `CrashReadEarly.stale_after_reopen`: serving reads before the khana has caught up misses a write acknowledged before the crash; `CrashParallel.seen_then_lost`: absorbing in parallel with the fsync, a reader sees a write that a crash then takes (the read Lib/Consistency's `weak_not_sequential` rules out); `CrashAckEarly.acked_then_lost`: on top of `CrashParallel`, acknowledging once absorbed, before the fsync, loses an acknowledged write (in `Crash`, `acked < khF ≤ durLen` would still wait for the fsync) |
| `Protocol/Pin` | a long reader's pin (write G, read the manifest again, pin the new one if it moved), and a writer that deletes retired files only if no live pin is ≤ their generation | `never_broken`: the reader never reads a chunk whose files were deleted (model check: 120 states; invariants proved); that it then finishes, within K + 1 steps once the pin is checked, is `Lib/Divergence` (taking the pin under a busy writer has no bound). `PinNoRecheck.gone_before_pinned`: without the second look, the files go between the first look and the pin; `PinIgnored.gone_under_pin`: a sweep that ignores pins deletes under a pinned reader. Not modelled here: the `flock` on a dead reader's pin, `clean`'s wait (`Protocol/PinClean` has both) |
| `Protocol/PinClean` | the pin with a reader that can die (its `flock` goes, its pin file stays; a writer that gets the lock removes the file), erases, and `clean` (sweep, then say whether the erased data is gone) | `never_broken` still; `clean_true`: `clean` says "gone" only when the erased data's files are deleted (model check: 1,620 states; invariants proved); `clean_held_by_reader` and `dead_reader_released`: a live pin holds `clean` up; a dead one can be reaped and `clean` then succeeds (reachable; that it happens needs a fair reaper, not checked). `PinNoFlock.live_pin_removed`: removing a pin file without its lock deletes files under a live reader |
| (V5, shared mode's weaker promise) | the tail and the khana fsynced side by side | no model of its own: `Protocol/Crash`'s `CrashParallel.seen_then_lost` is the trace, and `Lib/Consistency`'s `weak_not_sequential` places it (not sequentially consistent) |
| `Protocol/S3` | TODO "S3, against RustFS": a chunk put to a bucket that can tear a put and go away, a crash anywhere, the local copy that may go after the upload, an orphan cleaner (`list prefix`, delete) beside the uploader, and a reader of the past | Found: data first and manifest last is not enough; the cleaner takes an uploaded, verified, not yet committed object for an orphan (`S3NoIntent.lost_while_uploading`). With the upload's intent in the manifest before the put, and the cleaner rechecking the manifest under the lock: `never_lost` and `never_short` (model check; invariants proved). `S3ManifestFirst.lost_after_torn_put`, `S3CleanStale.lost_to_cleaner`, `S3ShortRead.short_answer`: each other part is needed too. `reachable` is the bucket as a reader finds it; the uploader and the cleaner are not held back by an outage in the model, which only adds runs |

## Resources and programs (`Hosigraph/Ghost`, Iris)

| module | what | what is proved |
|---|---|---|
| `Ghost/Prefix` | P1 as Iris's `MaxPrefixList` resource: the history, and a reader's snapshot as a piece of it | `seen_included`: a snapshot is included exactly when it is a prefix; `snapshots_agree`: two snapshots are valid together exactly when one is a prefix of the other (one past, never two); `history_absorbs`; `write_update`: an append is a local update, and every snapshot survives it (`seen_stays`); `cut_consistent`: Hole 1's reader cut, from the resource's side |
| `Ghost/Publish` | khana-rkt-main's published view, read without the lock: in HeapLang, one location holding how many events the view has folded; the writer publishes with a CAS (`Counter.incr`), a reader loads it (`Counter.read`) | `readTwice_spec` (Iris, with the monotone counter's invariant): a reader that reads twice, with writers beside it, never sees the view go back; `publish_spec`; `view_extends`: so the two views it folds are cuts of one history, the second at or after the first |
| `Ghost/PublishView` | the location holds the view itself (`view n`); one writer, owning the whole of a fractional counter (so it knows the published count exactly), publishes `writeMany` of `k` events with one store; readers load without a lock | `publish_spec`, `readView_spec` (Iris): a reader gets `view n` for a commit point `n`, at or after any it knew: never part of a `writeMany`, never back; `read_is_batch_cut`: with the ends of the batches that wrote the history as commit points, a reader's view is the history cut, within it, at the end of a whole batch |

## Counts published (`Hosigraph/Privacy`, SampCert)

SampCert's neighbouring databases (one element added or taken away) are "this account is there" and "this account
was erased" (`EraseOwnedBy`).

| module | what | what is proved |
|---|---|---|
| `Privacy/Count` | counts sukhi might publish, noised with SampCert's Laplace mechanism | `accountCount_dp`: how many accounts satisfy a property (sensitivity 1) is `ε`-DP; `total_unbounded`: how many facts (posts) has no sensitivity as it is; `clippedTotal_dp`: counting at most `B` from each account, it is `ε`-DP with `Δ = B` |

## The model it came from

| module | what it says |
|---|---|
| `Basic` | an operation `OpOf R`, over the kind of id `R`; `Op = OpOf EId` |
| `Khana` | the khana is `fold` of the events, one `step` each |
| `Events` | the world is sealed chunks plus the tail; `events_sealTail`: sealing keeps the events; `erase` moves the generation |
| `Hosi` | the one invariant `khana = fold (take folded events)`, kept by a write, an uncertain write, a catch-up, a rebuild and a seal; `catchUp_truth`; `write_needs_caughtUp` (a counterexample) |
| `Reader` | `cut_consistent`: a reader that takes the khana at F and reads events later, up to F, sees one moment, as long as the generation is unchanged; `erase_does_not_grow` |
| `Backend` | a backend is a record of functions with one law; `view_fold` and `agree` hold for every backend, with no case on which |
| `Sharing` | the sharing mode from the world's mark: `mark_writer_never_refused`; from each writer's config: `config_writer_refused` |
| `PublicId` | `khana_forgets`: resolving a public id through the khana loses the history of an entity whose identity was deleted; resolving through the events is stable (`resolvesHist_grows`) |
| `Refusal` | the khana refuses, the log is cut back: `cut_does_not_grow` (and the generation does not say so), `cut_keeps_readers` |

## Is the architecture clean?

What came out clean, in that the proofs are a few lines and say no more than the design does:

* **The khana is a fold.**  Every recovery path (catch-up, rebuild) ends at `fold events`, and they are equal
  (`catchUp_eq_rebuild`).  The one number `folded`, kept in the khana's own transaction, is the whole contract
  between the truth and the cache; an uncertain write needs nothing more than "leave it behind".
* **Sealing is invisible.**  `events_sealTail` is `simp`.
* **Readers need no lock.**  Append-only plus a generation that only an erase moves is exactly what a reader
  needs (`Steps.grows_of_gen`, `cut_consistent`): read the khana, take its `folded` as the cut, read the events
  up to it whenever, check the generation.  This is the plan in `docs/khana-rkt-main.md`, and it is sound.
* **Backends are interchangeable** by one law (`view_apply`); nothing above them cases on which one it is.
* **Sharing from a mark** makes "a writer refused because of a reader" impossible by construction.

What did not, in that the model had to say something the design does not want to say:

* **The khana decides what the truth may hold** (`Refusal`).  The log is written first, then the khana checks
  (unique identities, the schema) and may refuse, and the refused batch is cut back out of the log.  So the
  events are not simply the truth: they are the truth the cache accepted, and the log is not append-only.  It is
  safe for readers only because what is cut is always past `folded` (`cut_keeps_readers`); a reader that read the
  tail past its cut could see an event that is then taken back, with no generation to tell it.  A check that
  needs only the events (or a check before the log) would make the events the truth on their own.
* **Writes need a catch-up first** (`write_needs_caughtUp`).  The code keeps that (`hNeedsRecovery`,
  `ensureKhanaLocked`), but as a flag every write path must remember; the model's `write` would rather take
  "caught up" as an argument.
* **Public ids are resolved through the khana** (`khana_forgets`).  A question about history (the truth) depends
  on the present (the cache): once an identity is deleted, its entity's history cannot be found by its public id.
  Resolving from the events is monotone and needs no khana.
* **Two copies of the operation types** (the public API's and `Raw`'s).  In the model it is one type over the
  kind of id (`OpOf R`) and a `map`; the code could do the same.
* **Erase is the one place that breaks append-only**, and it pays for it with the generation, pins and retries.
  The model shows that this is the only cost it has (`Steps.grows_of_gen`); it is well placed.

## The four, designed (`Hosigraph/Design`)

Each of the four above, made so that the model no longer has to say it.  About 280 lines, all proved.

| module | the fix | what is proved |
|---|---|---|
| `Ready` (2) | two types: `Live` (the khana may be behind) and `Ready` (it has every event); only a `Ready` is written, and `catchUp` is the one way to it.  In Haskell, a newtype over the handle that only the catch-up makes. | `Ready.khana_eq`: in a `Ready`, the khana is `fold events` |
| `Check` (1) | a rule is a predicate on the events so far; a rule on the present (`Check`) is one, answered by a caught-up khana.  Check first, on a `Ready`, then log; the khana's own transaction never refuses (only fails, and is caught up). | `Write.grows`: the log only grows, no cut; `Write.lawful`: every logged event was allowed when written |
| `Registry` (3) | a second fold of the events, public id → the entity it was first given to, never forgotten; the rule `idOnce`: a public id is never given to another entity, even after a delete.  It can live in the khana's store under the same `folded`. | `registry_iff`: it finds exactly what the events say; `registry_grows`: once found, found in every later world |
| `Ids` (4) | one `OpOf R`: the public API speaks `OpOf PubId`, the store `OpOf EId`; to the store is `traverse registry`, back is `map`. | functor laws; `traverse_some`; `resolveOp_back`: the round trip gives back the public operation |

What it would take in the code: (1) the uniqueness and schema checks move in front of the log append, done on
the caught-up khana under the events lock, and the cut-back paths go; the backend's own unique constraint stays
only as an assertion.  (2) `ensureKhanaLocked` becomes the constructor of a `Ready` handle that every write takes.
(3) a registry table in the khana, filled by the same fold, and history resolving through it; public ids are
never reused.  (4) the public `Op` types and `Raw`'s become one type over the id.

Where the code is: (2) is done (`Raw.hs`: `Ready`, made only by `readyLocked`; `writeReady`, `prepareBatch`, the
conditions of `writeIf` and the unique check take one).  (1) is done for every rule the code knows of (types,
tuples, the primary key, and since `uniqueClashes`, a unique value another entity holds), checked before the log
on the caught-up khana; the cut-back paths are not gone yet: they stay as a safety net for what the check does not
see (two entities that swap a unique value inside one batch: the khana, like `Design/Check`, checks event by
event and refuses it, while `uniqueClashes` looks at the end of each batch and lets it through), and for a schema changed under logged events.  (3) and (4) are not started.

## The holes (`Hosigraph/Hole`)

Read again, the proofs show shapes the architecture leaves open on purpose: not gaps in the logic, but places
where anything with the right shape fits, and the contracts hold for it with no new proof.  Some are already
filled in the code, each on its own; one is waiting.

| hole | its shape | what holds for any filler | filled by | waiting |
|---|---|---|---|---|
| `Fold` (1) | a state, a start, a step | the `folded` invariant, the uncertain write, `catchUp_truth`, the reader's `cut_consistent`, once; two fillers are one (`prod_run`) | the khana, the registry; since: counts and the timeline (`Views/Incremental`, from the khana's changes) | a words/full-text index (linear in the facts, so `viewFold` with `U K d = Q d` fits it) |
| `Summary` (2) | each event to a monoid, multiplied | cut the events anywhere and multiply the pieces (`run_flatten`: what sealing is); every summary is a fold; commutative: any order (`run_perm`, `run_reverse`) | which entities a chunk speaks of (`seen`, what the chunk filter approximates); Backfill.hs's newest-first fold relies on this shape without saying so | filled since: **the khana itself** (`Lww`, below) |
| `Mask` (3) | the world as two things that only grow: the log, and the erased ids (Erase.hs's `EraseSet`) | no step shrinks it; a reader's cut is (F, the erase set it read), and is consistent with no generation (`cut_consistent`); a newer erase set only takes away (`later_sublist`) | Erase.hs (the set), readers asking it first | the generation, then needed only for files rewritten in the clean-up, not for the logic |

### The khana, filling Hole 2 (now `Hosigraph/Impl/Khana.lean`)

The khana as last-writer-wins.  Per fact (e, a, v) it keeps two numbers, each only ever raised: the stamp of its
last event (2·seq + 1 for a create, 2·seq for a delete) and the seq of its last create.  Two such khanas join by
the larger of each: a commutative monoid, each event one element.  A fact holds when its last event is a create
and, for a one-valued attribute, its last create is the newest of (e, a).

* `lww_correct`: for every log, this khana says exactly what Spec.Khana's fold says.
* from Hole 2, with no further proof: `khana_any_order` (the stamped events in any order), `khana_chunks` (chunks
  folded alone, grouped and ordered any way, joined), `khana_backfill` (newest first), `khana_halves` (two halves
  side by side, joined: a parallel rebuild).

What the store would keep: per (e, a, v) the stamp of the last event, and per (e, a) of a one-valued attribute
the value with the newest create; a write is "take the larger" and never needs to read the old fact first.  Merging
two *different* worlds needs seqs unique across them (a seq with the world's name): `Impl/Merge`.
