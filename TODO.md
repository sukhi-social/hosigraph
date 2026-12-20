# TODO

What is left to do. What hosigraph does now is in [the guide](docs/guide.md); how it came to be is in git.

S3 waits for 0.4, as the README and the guide say; the S3 part alone is twelve steps. For the rest, which release it goes in is not decided.

## The release now

This tree is `0.3.0` (tag `v0.3.0`). The versions are `hosigraph` and `hosigraph-abi` 0.3.0.0, `takka` 0.2.0.0, `setu` 0.0.1.0, and `hosigraph-ex` at 0.3.0 (tag `hosi-ex-v0.3.0`) and `ecto_hosi` at 0.3.4 (tag `ecto-hosi-v0.3.4`). See `scripts/release.sh` for the tag checks and `hosigraph-ex/README.md` for prebuilt bundles.

## Contents

* [Open for nyanrus](#open-for-nyanrus)
* [Would help](#would-help)
* [What the questions of 0.2 leave](#what-the-questions-of-02-leave)
* [What sukhi's use of `ecto_hosi` asks of hosigraph](#what-sukhis-use-of-ecto_hosi-asks-of-hosigraph)
* [Backfill: live serving](#backfill-live-serving)
* [Compare cases in PostgreSQL and in hosigraph, and write down how to design the query and the data](#compare-cases-in-postgresql-and-in-hosigraph-and-write-down-how-to-design-the-query-and-the-data)
* [S3, against RustFS](#s3-against-rustfs)
* [Erase after the cold archive](#erase-after-the-cold-archive)
* [Not built, no plan](#not-built-no-plan)

## Open for nyanrus

* **How strongly to say "embedded".** The khana needs a program outside the process. The README and the guide say it plainly: embedded, and it brings Datalevin along **(a)**.
  The other way **(b)** is a khana inside the process. That work has started: khana-rkt (`KhanaRacket`, and inside libhosi with `:khana [:racket DIR]`) holds the whole database in the host's process, with no other program. It is experimental, and has no `fulltext` yet. The README now names it as a third way, beside (a).
  Still to decide: whether 0.3 promises (a) only and calls khana-rkt experimental, or waits until (b) can be promised too. If the first users are sukhi and tacchaka-matrix, (a) probably promises enough; that is a guess, not something asked.
* **The C door.** `libhosi` has been seen working on macOS and Linux (in CI: the conformance, and ecto_hosi on a real libhosi), not on Windows, and has its own version. Does the library's promise cover it, or not yet?
* **Which attributes mean "owned by" in sukhi.** They are an argument of each `EraseOwnedBy`, so hosigraph needs no setting; a separate S3 object for each owner, and a dictionary for the cold data, are proposed in the S3 plan and not built.
* **Asked in their own place:** where the comparison with PostgreSQL lives, and the rest of its setup ([Compare cases](#compare-cases-in-postgresql-and-in-hosigraph-and-write-down-how-to-design-the-query-and-the-data)); whether a chunk stays on the local disk after a verified upload ([S3, item 5](#5-upload)).

## Would help

* **A shared lock for readers.** A world has one opener: a second process that only wants to read (a backup, an inspector, a second reader of the same world) gets `WorldBusy`. A `LOCK_SH` on the same `events/lock` is possible with the same `flock`: readers share it, the writer takes it exclusively.
  Open: a reader would see a world whose owner may seal or erase underneath it (a chunk directory swapped, a file gone), so it needs a read that survives that, or a promise that its answers are for one manifest.
  **Planned** with khana-rkt as the main khana: [docs/design/khana-rkt-main.md](docs/design/khana-rkt-main.md), "Readers" (reader processes beside the writer through redb's `SingleWriter` mode, one cut of the khana and the events, pins for long reads). The store can already share its file.
* **Many threads.** Not tested: `clean` from two threads at once, many readers while `seal` or `erase` runs, and "the world changed between the read and the lock" in a rewrite.
* **A `verify` that walks both khanas in one `dtlv` process.** It asks for a page at a time, and each page is a `dtlv` process (about 110 of them on real data; the 65 s is 34 s of rebuild and about 30 s of this walk, not measured call by call). The JVM keeps one process and takes 22 s. `verify` is rare work.
* **A time limit for a call to the resident khana.** Done in fixed form: a silent `KhanaDtlvRepl` or JVM sidecar call fails after five minutes and the process is restarted on the next call. Remaining: make the limit configurable if real workloads need longer.
* **A `dtlv repl` left behind.** Addressed with a best-effort POSIX watchdog: when the Haskell process disappears, a small watcher kills the repl; when the repl exits, the watcher exits. Remaining: prove it on macOS/Linux in CI and consider a cleaner close-all-on-EOF mechanism inside `dtlv` itself.
* **`KhanaDtlvRepl` against a power cut, and with the JVM side by side.** Only `kill -9` was tried (200 acknowledged writes, all kept). The measurement of the repl was not taken beside the JVM's, the tests that write with the JVM and read with the repl do not exist, and CI does not run the native `dtlv` at all. The JVM path itself has now run on Linux with JDK 21.
* **Linux, for real.** CI runs on ubuntu with the JVM khana (job `test`) and, since 2026-12-01, with the native `dtlv` 1.2.11 (job `dtlv`; by hand on Linux x86_64 with GHC 9.10.3 the whole suite passed, 196 of 196). The JVM/Datalevin suite and focused real Ecto tests have also run manually on Linux x86_64. Not yet tried: writing with the JVM and reading with `dtlv` on Linux (the jar in CI is 1.2.10), and `dtlv` on Linux arm64. The `abi` job has been seen to pass on macOS only. Windows has no `System.Posix`.
* **The khana backend that fails, as a kind of error.** Partly done: process death, startup failure and silence now become `KhanaFailed` on writes, and unique constraint failures become `WriteUniqueViolation` with the attribute and holder when Datalevin names them. Remaining: distinguish caller-caused query/value errors from backend failures consistently outside writes, and carry structured violation fields through the C/Elixir boundary instead of only the `unique-violation` kind.
* **When two values are equal, said once.** A `Value` can hold a `Double`, and `Value`'s `Eq` and `Ord` are derived: so `NaN` is not equal to itself (a fact holding `NaN` is never found again in a `Set`, and a Delete of it takes nothing out of the pure fold), and `-0.0` equals `0.0` (two facts that the khana may keep apart are one). Datalevin and khana-rkt may answer otherwise. Open: settle it in code (refuse `NaN` at write, and one zero; or compare doubles by their bits), or only write down what each side does, in the spec and the guide.
* **A tail mark.** `tail.log` has no header; its first four bytes, `HOSI`, are reserved for a later format. A mark that tells a tail from a file that is not one can be added later, beginning with those four bytes.
* **Measured above this size.** Nothing was measured above 530,000 events, or on a disk that waits for `fsync` (macOS waits since `F_FULLFSYNC` was used, and the cost of that was not measured).
* **Stability, what is left of the plan** (items 1 and 2 are done: the in-place catch-up after a lost reply, and `F_FULLFSYNC` with the new names synced):
  * **Errors by kind, not by words.** `backendFailure` and `uniqueViolationOf` (`Raw.hs`) read Datalevin's English; a reworded message would change whether a batch is cut. Classify in the Clojure form (`ex-data`) and answer `[:refused {:kind ...}]`, and say "transport" only from typed Haskell exceptions. Put the `dtlv` version in the khana's mark.
  * **One slow call holds a runtime.** A short deadline for folds and a configurable one for queries; a restart budget (stop restarting after N deaths in M seconds and fail fast); a health status the C door and Elixir can read.
  * **Seal outside the lock.** Build and hash the chunks for the events up to a seq without the events lock; take it only to swap the manifest and drop that part of the tail. Checked in `spec/Hosigraph/Protocol/SealOutside.lean`: copy only up to `folded` (which is also at most what is fsynced, so the bound stays even with refusals checked before the log), and install only if the generation has not moved since the copy (else drop the copy). The tests to write are its two failing traces: a refused record cut back after the copy (`SealPastFolded.stale_chunk_after_cut`), and an erase between the copy and the install (`SealNoGenCheck.stale_chunk_after_erase`).
  * **Crashes, everywhere.** Failpoints on the file steps (crash at each, reopen, check: acknowledged is there, nothing doubled, the khana is the fold of the events); a power cut on Linux in CI with LazyFS; the many-threads cases above.
  * **Not proved on macOS:** the `F_FULLFSYNC` code is compiled only there; the same `capi` call was checked on Linux with another command, not on a Mac.

## What the questions of 0.2 leave

* **Making `highest` and `highestIn` stable.** They are under "Experimental" in 0.2, because `highestIn` may grow (an order part that is not a long, the other direction) and its call may change with it. They move up when those are settled.
* **`highestIn`:**
  * **the floor of 2 to 6 ms for every call** (through hosigraph, JVM khana: 400 keys with 400 notes each take 3.9 ms; the same walk written as compiled Clojure took 0.27 ms in a spike). Probably the script, which the khana reads and runs afresh each time, and the key list sent as text. Open: define the walk once in the khana and call it; look at where the time goes first;
  * what a note's *write* costs with the tuple, against without it (the tuple is one more datom and one more index entry for each note);
  * more than 5,000 keys at once (the cost is one seek for each key; a very long list is a long call), and the call through the C door and from Elixir (only the shape was tested there, on a small world);
  * an order part that is not a long (a double, a string), and the other way, smallest first (`lowestIn`);
  * **a filter that is not "the key is one of these"** (muted, hidden, followers only): the way is "ask for more than you need, drop what fails, and go on from the last fact looked at". How that does when the filter drops most of what it sees is not measured.
* **`highest`:** the walk upwards (`lowest`: `seek-datoms` on `:ave`, a few lines when it is wanted); a long string as the walked attribute was not tried.
* **Fulltext without the JVM.** The analyzer is an `inter-fn`, which the native `dtlv` cannot run (`Can only freeze an inter-fn`), so without a tokenizer the native khana refuses the schema. Also not tried: a phrase search, other analyzers, an attribute name that is not `ns/name`.
* **The tokenizer (`hcTokenizer`), what is left:**
  * **A faster AND that gives every answer.** A many-valued, indexed word attribute beside `<attribute>.words` would let an AND look up the rarest word first, without scoring every candidate. Not built.
  * **The JVM khana with a tokenizer** now has its tests running on Linux x86_64 with JDK 21. Whether its default analyzer takes the `<attribute>.words` attributes exactly as the native one does in every case is still not known.
  * **The rough edges of the words attribute:** it shows in `entity`, `datoms` and the counts, `?a`/`?v` of a `fulltext` call are the words, and the default analyzer of Datalevin still drops English stop words from them.
  * **An option of the C door** (`:tokenizer`): a `Tokenizer` is Haskell, so what the door could take is a way to name one the library knows.
  * **A cost not measured:** a write that has a long text (the tokenizer is asked once for each batch); a world with 100,000 posts made again (the words are made once for each text, in batches).
  * What is left of the Sudachi one (more of the real-post check, the program's version in the mark) is in the README of `example/hosi-mikke`.
* **Tuples.** Not checked at open: a tuple of an attribute that is not in the schema, or of itself (Datalevin refuses `many` itself, when the schema is made). A pull of a tuple attribute was not tried.

## What sukhi's use of `ecto_hosi` asks of hosigraph

Written 2026-11-26, from putting `hosi_keyword` (a string field kept as a keyword) and `hosi_unique … tuple: true` (a combination kept as a tuple) into `ecto_hosi`, and those into sukhi's `Boost`, `Reaction` and `Note.visibility`.
Both ride on what hosigraph has today, so **nothing here blocks them**. Each item says what was seen and what was only read or guessed. "On the jar" means the Datalevin 1.2.10 standalone jar run by itself, not through hosigraph.

* **A keyword attribute took a bare string.** Resolved by strict type validation: Datalevin accepted the string and even read it as a keyword, but the fact was incorrectly indexed and a later lookup could throw a Java `ClassCastException`; hosigraph now refuses it before logging or folding. `ecto_hosi` already writes real keywords.
* **A refusal of a unique value, as a kind.** Done at the Haskell layer: `WriteUniqueViolation` carries the attribute and holding entity when Datalevin names them, and the ABI reports the kind `unique-violation`. Remaining: carry the attribute/holder as structured fields through the C/Elixir boundary; `ecto_hosi` currently treats the new kind as a write rejection and still uses its precheck for exact constraint names.
* **`unique` that is not `identity`, on a tuple.** Done for the present contract: hosigraph's own tests now cover `uniqueValue (tuple …)`, and the guide says that `identity` and `uniqueValue` have the same effect for hosigraph writes because hosigraph allocates the numeric entity id before the khana is asked. Remaining only if a host needs finer Datalevin identity semantics: expose or document that distinction more deeply.
* **A tuple that is not made while a part is missing (SQL's NULL).** A tuple holds `[a nil]`, and two entities with the same `a` and no `b` are the same pair (the guide says so). So `ecto_hosi` refuses a write that leaves a field of a `tuple: true` rule nil, and keeps the rules that need SQL's NULL as a JSON text in an attribute of their own, as before
  (in sukhi: `custom_emojis (shortcode, domain)`, where a local emoji has no domain, and `notifications (account, from_account, type, note)`, where the note is optional).
  Not looked at: whether Datalevin can leave a tuple out while a part is nil. If it cannot, there is nothing to do here.
* **Types the khana cannot hold: instant, bytes, bigdec, idoc.** (uuid is done: `TUuid`.) On the jar all of them write and read, and an instant given as `#inst` text is read. None of them is reachable through hosigraph: its `Value` has no constructor for them, its `ValueType` no type, and `Takka.Edn` reads no other tagged literal than `#uuid`. What each would cost, as far as it was looked at:
  * **a new value tag** in `putValue` and `getValueBody`, which the tail log and the chunks share, for instant, bytes and bigdec (tag 6 is the UUID's). A file with the new tag cannot be read by an older build, so it needs the marks that UUIDs got (the log's header, the chunk version, the manifest format), and `Takka.Edn` has to learn the tagged literals;
  * **an instant is milliseconds** (`java.util.Date`; `.123` was kept), where sukhi keeps microseconds in a long (the `_usec` fields of at least ten schemas), and `highestIn` takes a long as its order part. An instant as an order wants "an order part that is not a long" (above) first;
  * **idoc needs no new tag if it is JSON.** `:db/valueType :db.type/idoc` with `:db/idocFormat :json` took the JSON text that `ecto_hosi` already writes for its maps and lists, and `idoc-match` found inside it (the keys of a JSON document are strings: `{"shortcode" "inu"}`). A schema type could keep the value a `VStr`.
    Seen on the jar: what is read back is a parsed structure with string keys, which `Takka.Edn` does not read as a value (it reads scalars, and a vector as a tuple); `[?e :attr ?v]` is an error for an idoc (`:db/noindex true` is its default since 1.2.8: read by entity or pull, or search with `idoc-match`); a new value replaces the whole document;
  * **nobody asks for these now.** sukhi keeps times as longs, and keeps its maps as JSON text that it never searches inside. They are written down so that whoever asks next has the cost in front of them.
* **`:db/isComponent`** is not passed (`Khana/Dtlv.hs` passes `valueType`, `cardinality`, `unique`, `tupleAttrs` and `fulltext`). On the jar it works: retracting the parent takes its components, and a ref shared with other entities stays.
  *(A guess:)* it would do little here. The events are the truth, and a cascade done by the khana is not an event, so a khana and one folded again from the events would differ. `ecto_hosi` does the cascade itself and writes the deletes. What it could still give is a `pull` that goes into components. Do nothing until a host asks.
* **A world written before its schema changed.** Partly answered: rebuilding under `TKeyword` refuses an old string fact with `SchemaRefused` (because accepting it corrupts Datalevin keyword indexing), and an old text fact written where a composite tuple now stands also makes open fail with `SchemaRefused`; the old schema still opens the world. Still not tried: what a fold does with facts of an attribute that the schema no longer names. There is no controlled rewrite in 0.3; migration must be explicit.

## Backfill: live serving

Built: `startLiveBackfill` (see [the guide](docs/guide/maintenance.md#a-live-backfill-writes-go-on-and-it-can-take-the-khanas-place)) reads a step at a time with the lock held for that step only, folds the writes that arrive meanwhile
(forward, and settled in `Back` so an older event cannot override them), and swaps a whole backfill in (`swapInBackfill`). A partial one (from a later month) is a separate thing you ask by name, never the world's khana.
What is left:

* **Chunks that go away.** While a live backfill runs, `erase`, `clean` and `freeze` are refused. Letting them run needs chunks that stay readable after a retire until the reading is done (or a reading that skips
  a chunk that was rewritten, and reads its replacement).
* **A restart.** A live backfill does not outlive its `Hosi`; the next open removes it. Taking it up again would need its `Back` and its plan kept on disk.
* **The order.** The reading is by write order (newest first). Reading by month (the newest month first, all its chunks) also works and makes each month whole as soon as it is read; see note 10, item 1, of
  `docs/design/design-notes.md`. Only `backPlan` would change (`eventsBackEach` and the live backfill both read what it plans).
* **Speed.** The time was nearly all `dtlv`, one process for each transaction of 2,000 facts (the program's own CPU time was 2.8 s of 107 s on the real world). `KhanaDtlv` (`dtlv exec`) is gone, so a transaction no longer
  pays for a start: 200,000 facts in 1.8 s through the repl against 4.1 s through `exec` (2,000 a transaction; a larger one was slower through the repl: 2.1 s at 20,000). Not measured on the real world (528,000 events).

## Compare cases in PostgreSQL and in hosigraph, and write down how to design the query and the data

**Why.** The queries of 0.2 came from one question, "how would sukhi's timeline be done here?", and each answer was found by measuring (a `:limit` that does not make a query cheaper; a walk that is 0.7 ms or 900 ms depending on who is followed; a tuple that is not unique).
A reader who knows SQL has no map from "I would make this table, this index, this join" to "I would write this schema, this tuple, this call", and nobody has written down where hosigraph is the *worse* choice.

**What it would be.** A set of cases. For each, on both sides:

1. the data: tables and indexes in PostgreSQL; attributes, tuples and identity in hosigraph;
2. the question: the SQL; the query or the call;
3. what it costs, on the same made-up data (sizes, the machine, the versions and the settings written down; medians, with the input changed each time, since both sides keep answers);
4. what it cannot do, or what to watch (the cost of a write, memory, ties and paging, how it grows);
5. **the rule it shows**, in one sentence.

**Cases to start from** (all met already; the list may change):

* The timeline of the people one follows, the newest 20, a page after a page (PostgreSQL: an index on `(author, created_at desc, id desc)` and `author = any(...)`; hosigraph: `highestIn` on a tuple, against `:order-by :limit`).
* "Does A follow B?" (a unique index; an `identity` tuple), and following without looking first.
* A search box, in English and in Japanese (`tsvector` and GIN, `pg_trgm`; `fulltext`, the JVM khana, or any khana with a tokenizer).
* The counts on a profile (`count(*)`, or a counter kept by hand; what hosigraph has instead is not known yet: that is part of the finding).
* Erasing an account (`delete`, vacuum, and the backups; `erase` and `clean`, and what is left, and where).
* The history of one entity (an audit table, or a temporal table; `history`).
* **A report that PostgreSQL does better** (group by across all rows, a window function, a join over big tables). At least one case of this kind has to be in, with the number, or the document is an advertisement.
* A write that must be on the disk before it is answered (`commit` and `write` with `fsync`), one at a time and many at once.

**Fairness.** PostgreSQL is set up the way someone who knows it would (the indexes it wants, `analyze`, a note on `shared_buffers`), not as hosigraph's way copied into SQL. Warm and cold are both given. The JVM's start is given, not hidden. The data is made up, not a copy of a real server.

**Open (for nyanrus):** where it lives (`docs/`, a new file, beside `design-notes.md`?); the PostgreSQL version; the scripts go in `scripts/` like `bench.hs` and not in the cabal package (a guess); whether someone who knows PostgreSQL better reads the SQL side; whether the cases come from sukhi's real queries (by name only, not its data).

**Done when:** each case has both sides with numbers and its rule; a case where hosigraph is the worse choice is in; and the document says what was not measured.

## S3, against RustFS

**Decided (2026-11-12, nyanrus):** the object store we build and test against is **RustFS**
([github.com/rustfs/rustfs](https://github.com/rustfs/rustfs); Apache-2.0, S3-compatible, written in Rust).
**Not decided:** how hosigraph talks to it (see item 1).

### What we know about RustFS (read from its docs on 2026-11-12; nothing has been run here yet)

* S3 API on port **9000**, web console on **9001**.
* **Path-style** addressing is the default: `http://host:9000/<bucket>/<key>`. Virtual-hosted style needs
  `RUSTFS_SERVER_DOMAINS`, wildcard DNS and a TLS certificate. We use path-style only.
* **AWS Signature V4.** Region is `RUSTFS_REGION`, default `us-east-1`.
* The docs list put, get, head, copy, delete, multi-delete, `ListObjects`/`ListObjectsV2`, multipart, versioning, and "range reads".
* The docs **do not say** how range reads behave (syntax, multi-range, edge cases). We only ever send one range, `Range: bytes=a-b`;
  the spike below has to confirm it.
* The docs say RustFS is **not identical to AWS S3 or MinIO** and tell you to validate the release you use.
* Credentials: one source says `rustfsadmin` / `rustfsadmin`; set `RUSTFS_ACCESS_KEY` and `RUSTFS_SECRET_KEY` ourselves in every test.
  Never write a key in the manifest, the repository or the README.
* Docker: image `rustfs/rustfs`, runs as UID/GID 10001, so a bind-mounted data directory must be owned by 10001.
  Pin a version tag in tests, not `latest`.
* On this Mac: `podman` is at `/opt/podman/bin/podman` (whether a machine is running is not checked); there is no `docker` and no `rustfs` binary.
  `curl` is 8.7.1 and knows `--aws-sigv4`.

### 0. Spike first (small, nothing committed)

Start RustFS (podman), make a bucket, then try by hand and write down what really happens:

* PUT a file; GET the whole file; HEAD for the size.
* GET with `Range: bytes=100-199`: is it `206`, is `Content-Range` right, are the bytes exact? A range past the end? `bytes=0-0`?
* GET a key that is not there (status, body); wrong secret key (status, body); a bucket that is not there.
* `ListObjectsV2` with a prefix (needed later for cleaning up chunks that are not in the manifest).
* With `curl --aws-sigv4 "aws:amz:us-east-1:s3" --user ...`: does a PUT need `x-amz-content-sha256` set by hand (e.g. `UNSIGNED-PAYLOAD`) or does curl add it?
* How long one range GET takes on localhost (only to have a floor; it says nothing about a real network).

The answers decide items 1 and 4. Put them in `docs/design/design-notes.md` when known.

### 1. Open decision: the transport

| | what | cost |
|---|---|---|
| **A. `curl` subprocess** (the leaning) | `--aws-sigv4` signs, `-r` asks for a range; one process per request | no new Haskell package, no C; needs `curl` on the machine; ~ms of process start for each request |
| B. HTTP library + our own SigV4 | one connection kept open | today the package needs only `aeson` besides GHC's own libraries and has no C; an HTTP + TLS stack usually brings a large tree of packages (the crypto ones often with C inside), and our own signing code to test |
| C. plain HTTP by hand over `network` | same | the same signing code as B, and no TLS (fine for localhost, not for a real deployment) |

Whatever we choose, it sits behind the interface in item 2, so it can change later.

### 2. An object-store interface (`Hosigraph.ObjectStore`)

A small record, like `ChunkSource`: `put key bytes`, `getRange key offset len`, `getWhole key`, `headSize key`, `list prefix`.
(`delete` waits for the S3 side of Erase.) Errors keep three things apart: **the object is not there**, **the store cannot be reached**, **we are not allowed**.

### 3. A fake bucket for tests (no network)

A directory-backed (or in-memory) store with the same interface that **counts requests and bytes**.
Everything below is first tested on it, and it always runs. This is where "a question about the past skips the chunks it does not need" is proved with numbers.

### 4. The RustFS client

Path-style, SigV4, endpoint / region / bucket / key prefix in `HosiConfig`; credentials from the environment or the caller, never stored.
Single PUT first; add multipart only when a chunk is big enough to need it (the limits are not in RustFS's docs: find them in the spike).

### 5. Upload

After `seal`: put `chunk.hosi` and `filter.bin` (not `mphf.idx`: the block table is enough on the deep path, and it was bigger than the data in our measurement).
Order: **the intent, the data, then the manifest**. Under the events lock, first write the upload's intent into the manifest ("being uploaded"); then put; then compare the size and sha256 with the manifest; only then does the manifest say "remote" (and the intent goes). A crash leaves an object that nobody points at (like a chunk that is not in the manifest today); the open drops an intent that has no uploader, and the object is then an orphan like any other.
The intent is needed: with data first and manifest last alone, the cleaner (step 6) takes an uploaded, verified, not yet committed object for an orphan and deletes it, the upload commits, and the manifest points at nothing (`spec/Hosigraph/Protocol/S3.lean`, `S3NoIntent.lost_while_uploading`). Checking before the manifest says "remote" is needed too (`S3ManifestFirst.lost_after_torn_put`).
**Question for nyanrus:** after a verified upload, does the local copy stay (a cache) or go (remote only)? Freezing probably decides; for now keep it.

### 6. Manifest: where a chunk lives

A chunk entry gains a place (local, or remote with bucket and key prefix). Old manifests must still read as "local".
Check how the manifest hash and signature cover it. Cleaning of objects the manifest does not list: `list prefix`, then, for each, under the events lock, read the manifest again and delete only if it still neither lists the object nor has an intent for it (once the store has `delete`). Deleting on the manifest as it was at the list loses a chunk whose upload was retried and committed in between (`S3CleanStale.lost_to_cleaner`). The model (`S3`) checks that the chunk is never lost and no answer is short, with one chunk; more chunks and bucket versioning are not modelled yet.

### 7. Events picks a source for each chunk

`sourceFor :: ChunkEntry -> ChunkSource`. A remote chunk's filter is one whole GET (~11 KB for 4,000 ids). Open question: keep filters on local disk
so that a restart does not fetch all of them again? Also the known gap: filters are cached with no limit.

### 8. When the store is unreachable

`history` must **fail**, never return a shorter list that looks complete (`S3.never_short`; `S3ShortRead.short_answer` is the bug). Add a `HosiError` for it. Timeouts. Retry with backoff for 5xx and connection errors;
no retry for 403 and 404. Test this with the fake bucket (it can be told to fail).

### 9. `verify` for remote chunks

Cheap by default (size and `headSize`), a deep option that downloads and checks the sha256 and the filter.

### 10. A test against a real RustFS (gated by environment, like `HOSIGRAPH_DTLV`)

For example `HOSIGRAPH_S3_ENDPOINT`, `HOSIGRAPH_S3_BUCKET`, `HOSIGRAPH_S3_ACCESS_KEY`, `HOSIGRAPH_S3_SECRET_KEY`. It checks: upload then read back, the range reads give
exact bytes, open = 4 ranges, one lookup = 1 range, a missing object and a wrong key give the right error. In CI: a `rustfs/rustfs:<pinned tag>` service container on ubuntu-24.04
(mind UID 10001). Locally: podman.

### 11. Measure and write it down

Open and lookup against RustFS on localhost, with the request counts from item 3. Localhost is a floor, not a forecast: say so in the README.

### 12. Docs

README: how to configure the store; how to start RustFS for the tests. `docs/design/design-notes.md`: what the spike found, and where RustFS differs from the S3 the design document pictures.

### Not now

* Erase and bucket versioning: the design document says an Erase is complete only after the old versions are deleted too (line 123 of the design document). Check what RustFS does with versioning then.
* Freezing / cold chunks, garbage collection of remote chunks, lifecycle rules.
* Expanding RustFS: a single-node single-drive deployment cannot be grown in place (its docs say so). Not our problem for tests; it matters for a real deployment.

## Erase after the cold archive

**Why.** Erase is planned for local chunks (an erase record at once, the rewrite in `clean`). Nothing yet says how a part of a chunk is erased once the chunk is cold, or in S3: the rewrite of a remote chunk, its old versions, an upload that runs while the erase does, a reader in the middle of a range read, a thawed copy, and the dictionary proposed for cold data.

**Two promises, not one.**

* **A small erase** (a post, a few IDs): gone from every answer at once (the erase record, as now); gone from the files within a time *T* (30 days, say), not at once. Lazy, like the compaction of tombstones in an LSM tree: each chunk counts its erased share and the age of its oldest erase not yet applied, and is rewritten when the share is worth it, or when *T* is near. One rewrite pays for many erases. `clean` reports what is still waiting, and by when. Without *T*, "lazy" has no bound, and the promise is empty.
* **An account** (`EraseOwnedBy`): done properly, as a job of its own that a crash does not lose (its progress in the manifest): the erase record; the account's IDs, from an index from owner to IDs (scanning the Create chunks, as now, would fetch every cold chunk from S3); every chunk that holds them rewritten, local and remote; the dictionary, if there is one; thawed copies and the khana (Datalevin keeps retracted bytes: a compacted copy); old objects and their versions deleted, after the pins; then a check, and a report of what is gone and what is left (IDs as traces, other people's pointers, backups).

**What the rewrite of a remote chunk needs** (found while modelling S3 in `spec/Hosigraph/Protocol/S3.lean`; not yet modelled with erase):

* A new key for each rewrite (the sha256 in the key, say). Overwriting one key lets a reader that reads in several range GETs get pieces of two objects; `If-Match` on the ETag is the other way.
* An upload of the content from before the erase must not commit after it: the commit checks the erase generation, as the seal outside the lock does (`spec/Hosigraph/Protocol/SealOutside.lean`).
* The upload's intent in the manifest before the put, so the orphan cleaner does not take an uploaded, not yet committed object (`S3NoIntent` in the same file).
* Old objects deleted only when no pin holds them, as for local files.

**Crypto-shredding: a complement, not the main way.** Each account's *content* (the text of posts, a profile; not IDs, times or who-points-at-whom) encrypted with a key of its own; erasing the account destroys the key. Where hosigraph can rewrite, it still deletes for real; the key covers what it cannot rewrite: S3's old versions, backups, a frozen archive ("put beyond use"). The promise says three things apart: what is gone from the files, what is unreadable because the key is gone, and what stays (IDs as traces, pointers).
Its legal standing, read on 2026-12-04, not advice: no regulator was found to approve it in so many words. Under the GDPR, encrypted data is personal data while the key exists; the CJEU's EDPS v SRB (C-413/23 P, 2025-09-04) leaves room to argue that ciphertext nobody can decrypt is not, and the EDPB is revising its guidance after it. The UK ICO accepts "beyond use" for backups. Japan's guideline (通則編) is remembered to count "making the data unusable, including no longer identifying the person" as 消去; check the text of the current edition.

**Later (for nyanrus):**

* **Where the keys live**: a local file beside the world, a KMS, the operating system's store; and how they are backed up without the backup defeating the shredding (a key copied into a backup, a KMS replica, a log).
* Keys per account, not derived from a master key (destroying a derived key destroys nothing); rotation; what happens when a key is lost (the content is lost too).
* Exactly what is encrypted, and what that costs: a dictionary shared across accounts and compression do not work on ciphertext.
* *T* for small erases, and whether it is the caller's setting.
* The owner index, or a separate S3 object for each owner (proposed in the S3 plan): the second makes an account's erase a delete of a few objects, and makes a month's scan many small reads.
* Which law applies to sukhi (Japan only, or users in the EU too), and a lawyer's or DPO's reading before the promise is written for users.
* In the spec: *T* as a deadline (a Veil model with a clock), the account job (never reports "done" while a copy is left, survives a crash anywhere), and the rewrite of a remote chunk with the points above, each shown needed by a broken variant.

## Not built, no plan

Distribution and sync, metrics and capacity forecasts, anonymous metrics, JSON-LD import, thaw and compression of cold chunks, merging of cold chunks, a timer inside hosigraph, compression of chunk values (a general compressor on top of chunk version 2 did not make it smaller),
a dictionary for IRIs from outside the ID space, pruning horizons. Windows, and a directory on a network file system.
