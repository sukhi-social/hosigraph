# Changelog

## hosigraph (unreleased)

* **An added tuple no longer makes the khana again** (khana-rs). The khana is copied, the tuples are made from their parts in the copy, and a packed copy of that takes its place; the events are not read, and the old khana is left alone until the new one is whole. It needs room for the copies beside the khana. A unique tuple, a tuple of a tuple, khana-rkt and Datalevin still fold the events again, as does any failure on the way. Going back to the schema without the tuple makes the khana again.
* **Haskell, sara and Rust by default.** The cabal flags `khana-rust` and `sara-rules` are on. A build now needs cargo (`scripts/khana-rs.sh` first) and a C compiler with C23 (gcc 13 or newer, or clang); `-f -khana-rust -f -sara-rules` builds as before. `-f khana-racket` still takes khana-rkt. `khanaRust` is the backend value, `khanaIsRust` says whether the build has it. The Rust khana is linked statically. The released libhosi and hex packages are built as before.
* **khana-rs takes `KHANA_CACHE_MB`**, as khana-rkt does: redb's page cache of each file opened, in MiB. Unset, it is redb's own 1 GiB, and the process grows with its file up to that.
* **khana-rkt moved to `legacy/khana-rkt/`.** Inside the released bundles its folder keeps the name `khana-rkt/`. Whoever builds from a path in this repository has to change it.
* **A trial flag `sara-rules`** (off by default at first): the carry is decided by the sara rules (`sara/hosi/impl/carry.sara`, made into Haskell by `sara/generate.sh`). With `khana-rust` too, Haskell does the IO, sara decides and Rust keeps "now".
* **A trial khana in Rust** (`khana-rs/`), behind the cabal flag `khana-rust`: `KhanaRacket` talks to it in place of khana-rkt. [What it does not do](khana-rs/README.md#what-it-does-not-do).
* **The sara rules for one fact, called from Haskell** (`sara/bridge/`, a trial; the library does not use it).
* **A schema that only adds attributes no longer makes the khana again** (KhanaRacket). The khana is kept when every old attribute is as it was (type, cardinality, uniqueness, tuple, fulltext), none is gone, the new ones are not fulltext (for tuples see above), and no event in the log has a new one (also not one written while it was undeclared). Anything else, and every Datalevin khana, is made again as before. Going back to a schema without the new attributes still makes it again.
* **`carry`: a closed month keeps only what makes now** (experimental). In each month, of the events up to a cut, only the last Create of each fact that holds at the cut stays; a Create and its Delete, a cardinality-one value a newer one replaced, and a Delete of nothing go from the disk. IDs and seqs stay, "now" stays (checked with QuickCheck and against a rebuilt khana), the khana is not touched, and the tail is not read. A month is written again as at most two cold chunks. What it costs is the past: `history` before the cut answers only what held at the cut, and `EraseOwnedBy` no longer finds a thing by an owner it had before. Not yet at the C door, in `hosigraph-ex` or in `ecto_hosi`. [The guide](docs/guide/maintenance.md#carry-a-closed-month-keeps-only-what-makes-now).
* **An erased public id is not given again.** `erase` used to take an entity's primary id out of the khana with its facts, so a later write could give the same id to a new entity, and whatever outside pointed at the old one now named the new one. The erase now keeps a SHA-256 digest of each primary id it takes, in `events/erase/retired-N.txt` (that file holds no id itself; the erased Create events keep it until `clean` writes their chunk again), in the same manifest swap, and a write that gives one of them to an entity is `WriteRejected`. `clean` keeps the file. This is what Design 3's registry (`spec/Hosigraph/Design/Registry.lean`) says: a public id goes to one entity, ever.
* **The manifest is `hosi-manifest/4` once a public id is retired.** It lists the file (`retired`) and says the UUID mark in a field of its own (`uuid`). A build that does not know `/4` refuses the world instead of giving an erased id again. A world that never erased an entity with a primary id is written as before.
* An erase made before this keeps no digest: those ids can still be given again, and erasing such an entity again does not retire its id (it may name a new entity by now).

## ecto_hosi (unreleased)

* **ecto_hosi: a `hosi_keyword` field may be an `Ecto.Enum` of strings.** Elixir then sees the atom (`:public`), the store keeps the keyword as before, and a query compares the field with the atoms or their strings. Every value the enum dumps must be on the keyword's list, or building the model raises. A `:string` field works as it did.

## ecto_hosi 0.3.4 (2026-12-18)

`ecto_hosi` and `khana-rkt` change; `hosigraph`, `hosigraph-abi` and `hosigraph-ex` stay 0.3.0. Tag `ecto-hosi-v0.3.4`.

* **khana-rkt: a write no longer leaves its old read snapshot open** (#103). Each db value held a redb read snapshot that was closed only when Racket's GC finalized it, which pinned freed pages: a store of about 90,000 records took 1088 MB on disk, 175 MB once compacted. `db-release!` closes the snapshot of the value a write replaced (after the reads in flight on it), and `:copy-to` does the same for each chunk. The same store now takes 272 MB.
* **khana-rkt: `KHANA_CACHE_MB`** sets redb's page cache of each store opened, in MiB (the default stays redb's 1 GiB).
* **khana-rkt: EDN text is read straight off the string** (#104). The common forms (vectors, maps, strings, keywords, whole integers, `nil`/`true`/`false`, symbols, `#uuid`/`#inst`) skip the port reader, which stays the fallback for anything else. Parsing a 420 KB write request takes 6.9 ms, not 19.3 ms.

**Upgrading.** The three changes above are in khana-rkt, which is compiled into the Racket bundle, not into the ecto_hosi package: moving the pin to 0.3.4 is not enough for a Repo configured with `khana: [racket: DIR]`. Build the bundle again with `khana-rkt/scripts/bundle-racket.sh RACKET_PREFIX OUT_DIR`, replace `DIR`, and restart the process (Racket boots once per BEAM). Nothing on disk changes format: an existing store is read as it was, and it stops growing from the next write (a store that has already grown is made small again with `:copy-to`).

## ecto_hosi 0.3.3 (2026-12-12)

Only `ecto_hosi` changes; `hosigraph`, `hosigraph-abi` and `hosigraph-ex` stay 0.3.0. Tag `ecto-hosi-v0.3.3`.

* **ecto_hosi reads less for three common queries** (public ids). `id == x` and `id in xs` among other conditions bind the id attribute (in joins too), so the query starts from those records instead of comparing every record of the view. Ordered by `id` with a `limit`, whether an integer id from before exists is read from the store's greatest id, not by looking for one among all matches; a store that holds any such id orders in Elixir. `is_nil` is a `not`, not a `not-join`. On a store of 27,185 notes (dtlv), the id list with one more condition takes 9 ms, not 2.5 s, a join of boosts and notes by 40 ids 15 ms, not 4 s, and the local public page's `is_nil` 0.3 s, not 1.7 s.

## ecto_hosi 0.3.2 (2026-12-12)

Only `ecto_hosi` changes; `hosigraph`, `hosigraph-abi` and `hosigraph-ex` stay 0.3.0. Tag `ecto-hosi-v0.3.2`.

* **ecto_hosi waits for hosigraph to close**: the Repo's supervisor now gives the connection a minute to close (`shutdown:`, in ms or `:infinity`), not a worker's 5 seconds. Closing finishes the khana's files; after writing about 70,000 records (khana-rkt, one CPU) it took 11 s, so it was killed, and the next open redid the work (44 s, not 3). `Repo.stop/1` waits 5 s unless given longer, and `Ecto.Migrator.with_repo/2` always 5 s: a caller that closes a Repo after a large write should stop it with a longer timeout.

## ecto_hosi 0.3.1 (2026-12-11)

Only `ecto_hosi` changes; `hosigraph`, `hosigraph-abi` and `hosigraph-ex` stay 0.3.0. Tag `ecto-hosi-v0.3.1`.

* **ecto_hosi reads ids from `ecto-hosi/id`**: with public ids, a query's Datalog finds the id text itself (`[?e :ecto-hosi/id ?id]`), so hosigraph no longer reads each matching record to turn its entity into a public id. Ordered by `id` alone, with nothing to check on the records, only the records that `offset` and `limit` keep are read. On a store of 20,560 notes (dtlv, one CPU), `Repo.aggregate(Note, :count)` takes 0.6 s, not over 5 s, and the newest 20 public notes 0.7 s, not over 5 s.
* **ecto_hosi orders UUIDv7 ids in Datalog**: with `ids: :uuidv7`, a query ordered by `id` alone with a `limit` asks Datalog for the window (`:order-by`, `:offset`, `:limit`), as UUID text sorts as the ids do. If an integer id from before matches the same `where` (its decimal text sorts otherwise; asked in the same call, so from the same snapshot), or the engine refuses that Datalog, the ids are ordered in Elixir as before. `Repo.explain/1` shows both requests. The newest 20 public notes of 20,560 take 33 ms on dtlv, not 0.7 s.

## 0.3.0 (2026-12-05)

* **`KhanaRacket`** (experimental): khana-rkt (Racket, on redb) as a khana inside the process, with no other process, behind the cabal flag `khana-racket` (`cabal build -f khana-racket --disable-shared`). Racket CS runs on a thread of its own and is called from any Haskell thread. The 67 tests that every backend runs pass on it. `fulltext` attributes are refused for now. [The guide](docs/guide/khana.md#khana-rkt-inside-the-process-khanaracket-experimental).
* **libhosi with khana-rkt inside it** (experimental): `:khana [:racket DIR]` at open, in a libhosi built with the flag `khana-racket` against a Racket built with `-fPIC` (`khana-rkt/scripts/build-pic-racket.sh`). `DIR` is a bundle of that Racket and khana-rkt, made by `khana-rkt/scripts/bundle-racket.sh`; it can be moved anywhere. The host's process then holds the whole database, with no other process. Linux only, so far. [The guide](docs/guide/khana.md#in-libhosi-a-database-with-no-other-process).
* **Elixir on khana-rkt** (experimental): an ecto_hosi Repo takes `khana: [racket: DIR]` (and `mix hosi.doctor` checks the bundle), so the BEAM holds the whole database with no JVM and no other process. ecto_hosi's 288 tests pass on it. With khana-rkt, a write to a composite tuple attribute is now refused, as Datalevin refuses it (it was kept).
* **ecto_hosi: UUIDv7 ids.** A Repo with `ids: :uuidv7` makes UUIDv7 ids, which the app sees as UUID text through `Ecto.Hosi.UUIDv7`, and an insert (also in `write_batch`) may give its own, so a PostgreSQL row and a record can share one id. On the ABI they are UUID text in `ecto-hosi/id`; the integer ids of `ids: :integer` (the default) are unchanged, and a world can hold both. A given id that is taken is refused as such, not as another unique. With a given id, `on_conflict` acts only on the record that has that id (an upsert of it, or nothing to do; an `inc` still runs again); a conflict with another record is refused (`{:id_differs, id}` for a record the view shows, otherwise the unique error). A row of `insert_all` may give its id too, claimed in the one write, with the same rules (#91). With a given id, `conflict_target: [:id]` meets the record that has it (in `insert` too; before, the id was never matched and the insert was refused as taken). `Repo.facts`, `Repo.history` and `Repo.erase_account` take an id as UUID text, and `facts` and `history` answer references as UUID text, not as the kept integer (#90).
* **KhanaRacket reads queries through reader places** (experimental): `query`, `queryMany`, `queryCells`, pages and scans are read by khana-rkt's reader places, beside each other and beside the writes, from the newest commit. Writes and point reads stay on Racket's thread. The readers are one pool for the process, shared by every world (`rpReaders`, 4 by default; `0` keeps every read on Racket's thread). A heavy query from 8 threads goes 3.7× faster with 4 readers (`hosigraph-bench-rkt-reads`). The C host hands calls over with a condition variable for each direction, so callers on several threads no longer wake each other.
* **KhanaRacket's calls are faster** (experimental): the C host (`khana_host.c`) queues the calls for Racket's thread, which runs them one after another, and the waiters spin briefly before they sleep. From 8 threads, point reads go from about 4,000/s to 8,600–9,000/s with 4 readers, and from 3,600/s to 7,300/s with none (`hosigraph-bench-rkt-reads`). In the C host, the longest wait of a call from several threads drops from up to 0.6 s to a few milliseconds. When the pool of readers grows, the heap that lives as long as the process is moved into Chez Scheme's static generation, so a major collection, which stops every place, is about 45 ms shorter. `khana-close` answers every request sent to the readers before it.
* **khana-rkt and `KhanaRacket` on macOS and Windows** (experimental): khana-rkt's tests run on Linux, macOS and Windows. The C host has a Win32 half. On macOS and Windows, the flag `khana-racket` and `khana-rkt/embed/Makefile` link racket-lang.org's Racket dynamically: `khana-rkt/scripts/racket-link-lib.sh` makes the library, and `racketPathsHome` gives that Racket's paths. A closed khana now closes the snapshots it still holds, so its file is let go at once; before, it stayed open until they were collected, which Windows refuses to move or delete. [The guide](docs/guide/khana.md#khana-rkt-inside-the-process-khanaracket-experimental).
* **Racket 9.3** (from 8.10): khana-rkt, `KhanaRacket` and libhosi with khana-rkt are built and tested on Racket 9.3. On Linux, CI links a Racket built from its source (`khana-rkt/scripts/build-pic-racket.sh`, now 9.3 by default; `.github/actions/linux-racket`), since racket-lang.org's Linux builds have no `libracketcs.a` and Ubuntu's package is 8.10. `make -C khana-rkt/embed` takes `RACKET_PREFIX` for such a Racket. Nothing in khana-rkt's Racket code needed changing. With the flag `khana-racket` on Linux, Racket's headers from `--extra-include-dirs` now win over Ubuntu's (before, with both installed, Ubuntu's 8.10 headers were used against the other Racket's library, and it did not boot).
* **khana-rkt's caches no longer take a lock on each query**: the cache of parsed queries (`engine.rkt`) and of store table names (`redb.rkt`) are immutable hashes in a box, read with no lock and replaced with `box-cas!`. Racket 9's parallel threads, which share them, queued on the locks of the mutable tables before (short queries from 4 threads on 4 cores: 90–300 µs each; now 14–15 µs). `khana-rkt/bench-parallel.rkt` compares reader places with parallel threads (Racket 9.0 or later).
* **Smaller with khana-rkt**: hosigraph built with the flag `khana-racket` on Linux is 28 MB, not 63: it exports only Racket's `rktio_*` entry points (`-Wl,--export-dynamic-symbol=rktio_*`), not every symbol (`-rdynamic`), so the linker no longer keeps all the Haskell code for them. The Racket bundle (`bundle-racket.sh`) is 22 MB, not 88: it keeps only the compiled collects khana-rkt loads (`khana-rkt/scripts/collects-used.rkt`; 8 MB of 37), and `build-pic-racket.sh` compresses the boot files (48 MB to 12; Racket starts some 30 ms later). khana-rkt's store library is stripped and built with LTO (1.9 MB to 1.4).
* **khana-rkt and `KhanaRacket` on arm64** (experimental): khana-rkt's tests, its C host and the `[rkt]` tests run on Linux arm64 (with Ubuntu's `racket` 8.10) and macOS arm64. Not Windows arm64: racket-lang.org's arm64 Racket does not start on GitHub's runner, and GHC has no Windows arm64 build. The C host's test programs no longer need POSIX threads on Windows, and take their arguments in UTF-8 there. When a khana cannot be put in place, the world opens again what is there and checks it against the log, instead of holding a closed khana.
* Legacy replay can be enabled at open through Haskell, the ABI, or Ecto. This is for recovering a copy of an older world under its original schema; new writes still enforce types.
* Multi-word searches continue past stop words, preserve explicit options, and size the candidate queue from indexed facts when no cutoff is supplied. Unique write errors carry the conflicting holder in Haskell when Datalevin reports it.
* Resident backend deadlines cover writing and reading the request. A timed-out backend is reaped before the next request starts a replacement. Elixir caller wait timeouts remain separate.
* A write that the backend may have applied before its answer was lost keeps its events in the log, so committed facts are never left without the events that replay them; the khana is made to agree on the next call, and it now reports `UncertainWrite` (`:uncertain-write`), not a refusal. Such a batch was never acknowledged, so a rebuild that finds the khana still refuses it cuts it from the log instead of failing as corruption. A refusal (a bad value, a taken unique) still cuts the batch. `seal` and the write path keep an uncertain batch in the tail until recovery resolves it, and a cut batch drops its cached primary ids.
* After a lost reply, the khana is caught up **in place**: its folded seq is written in the same transaction as the facts, so it says whether the lost transaction committed, and only the events after it are folded. This costs the size of the tail, not of the world (before, every lost reply made the whole khana again from every event while the writes waited). The full rebuild is kept for a khana that holds a batch the log does not, has not followed an erase, is empty, or refuses an acknowledged batch. A backend that still does not answer fails the call, and the next call tries again.
* Durability: on macOS the tail, the chunks and the manifest are synced with `F_FULLFSYNC` (plain `fsync` there does not wait for the drive's cache; a file system that refuses it gets `fsync`). A new world's directories and its new `tail.log` have their names synced too, so the first acknowledged writes of a new world are not lost with the file at a power cut.
* A unique-violation message that echoes a refused value is no longer mistaken for a transport failure by the uncertain-write check.
* The native-repl watchdog kills its backend with SIGKILL (a stopped process would keep SIGTERM pending) and is itself reaped when it exits, so restarts leave no zombies.
* JSON tuple members decode recursively as values: a nested `["hosi/ref", id]` inside a tuple or an escape envelope is the reference, and an ordinary string-headed tuple like `["alice", 42]` is not read as a tag.
* Ecto `on_conflict: :nothing` suppresses a write-time unique violation only when it is on the conflict target; a collision on another unique attribute is still reported. The target resolves to its rule by columns, `lower()` members and `WHERE` conditions (all views that declare it), and the refused attribute is the Datom's own, not a value that echoes its name.
* **Live backfill** (experimental): `startLiveBackfill` reads the past newest first into a khana beside the world's, one step at a time (`liveBackfillStep`), with the events lock held for a step and not for the whole reading, so writes go on meanwhile. Each write that commits is folded into the backfill too, forward, and settles what it touches, so an older event read later never overrides it: at every moment the backfill holds a part of what the world's khana holds now, and when every step is read, all of it. One started from the world's oldest month can then take the world khana's place (`swapInBackfill`: stamped, counted against the live khana, moved in). While one is under way, `erase`, `clean` and `freeze` are refused (`BadArgument`): the chunks it planned must stay. `abandonLiveBackfill`, or closing the `Hosi`, lets it go. [The guide](docs/guide/maintenance.md#a-live-backfill-writes-go-on-and-it-can-take-the-khanas-place).
* Ecto: an `:owned-through` erasure converts integer owner ids like the other erasures; an entity variable in an abbreviated `[?e :attr]` pattern is a column of entities; an out-of-range `:id` on update/delete is stale rather than a crash.
* Ecto: a read while an erase runs leaves out a record whose public id the erase has already taken; before, the query handed back its id as `nil` and the read raised `FunctionClauseError`.

## 0.3.0-rc.2 (not released)

**A breaking API release.** The event format is unchanged: events still carry hosigraph's internal time-sortable numeric ids. What changes is which identity the ordinary API exposes.

* `Hosigraph` is now the public-id API: opening requires `hcPrimaryKey`; writes, reads, history, erase, newest-first walks and queries accept and return host string/UUID ids, with references explicit as `VRef` and unresolvable targets represented as `Unresolved`.
* The numeric-id API of 0.2 is at `Hosigraph.Internal.Raw`. It is available for migration, diagnostics and recovery, but has no normal stability promise.
* `Hosigraph.Migration` counts pre-0.3 entities missing primary ids and assigns generated ids without making callers handle numeric ids. `migrateMissingPrimaryIdsAsNumericStrings` and ABI `migrate-primary-ids` `[:preserve-numeric]` preserve old numeric application ids as decimal-string public ids; `migrateMissingPrimaryIdsProvided` and ABI `[:provided ids]` assign host-generated UUID/string ids in deterministic creation order, in repeatable batches.
* Public queries rewrite `[:hosi/ref id]` literals, distinguish entity inputs explicitly, and use declared result columns (`RRaw`, `REntity`, `RAttr`) so ordinary longs are never mistaken for entity references.

* `ecto_hosi` 0.3 uses adapter-generated positive integers as host public ids, stores them in the reserved unique `ecto-hosi/id` attribute, and converts references at the ABI edge. hosigraph internal numeric ids are not exposed to Ecto. `mix hosi.migrate_ids` migrates pre-0.3 databases while preserving integer ids.

**A world that holds a UUID cannot be opened by 0.2 or older.** A world that holds none is written as before.

### New

* **UUIDs:** a value (`VUuid`), an attribute type (`TUuid`, `:uuid` through the C door), `#uuid "..."` in EDN and in queries, `{"type":"uuid","value":"..."}` in JSON, `{:uuid, "..."}` in Elixir. [The guide](docs/guide/writing.md#uuids-tuuid).
* **Host primary ids:** `hcPrimaryKey` makes a string or UUID attribute the public primary key of new entities; `[:lookup attr value]` names an entity in a write or through the C door without exposing the internal numeric id. Positive public-id→internal-id resolutions use Datalevin's AVE index and are cached in memory; a full cache forgets the entry used longest ago, and `erase` invalidates them. [The guide](docs/guide/writing.md#host-ids-the-primary-key).
* **`hosi` (Elixir): `write`, `write_many`, `erase` and `clean` take `timeout:`.** When it runs out the call exits, and the write goes on without the caller.
* **Ordered reads:** `indexPage` (Haskell), `index-page` (EDN), and `Hosi.index_page` (Elixir) page one attribute or merge the selected keys of a tuple. Both return a continuation cursor only when there is another entry. Elixir also has `query` and `query_cells` for single Datalog queries. [Read paths](docs/reads.md).

### Changed (visible to a host)

* **Ordered Datalog queries:** simple descending pages over a long attribute can use a direct AVE seek, or a merge of key ranges when the query supplies keys and a matching tuple already exists. [Eligible patterns](docs/reads.md#automatic-index-paths-for-datalog).
* **Upgrade from before rc.2:** new writes enforce schema types. Older logs can contain integers in double attributes, floats in long attributes, or strings in keyword attributes. Opening an intact khana can succeed even though verification or rebuilding refuses those events. Back up the closed world first. To recover, open a copy with the original schema and `hcLegacyReplay = True` in the Haskell configuration, then run `verify`. This replays the original values with Datalevin’s old coercions, including its unreliable keyword indexing. The log is unchanged, so keep the option for future rebuilds or export normalized facts to a new world. New writes remain strict.
* **Write failures are more specific:** a backend unique constraint is `WriteUniqueViolation` (`unique-violation` through the ABI) instead of an unclassified `WriteRejected`, and khana process failure or silence is `KhanaFailed` (`khana-failed`) on writes.
* **Resident khanas cannot wait forever:** a silent `dtlv repl` or JVM sidecar call fails after five minutes and is restarted on the next call. Native `dtlv repl` processes also get a best-effort POSIX watchdog if the host process dies without `closeHosi`.
* **Multi-word fulltext:** searches use the complete tokenized text, including when the first word is a stop word. Without a cutoff the candidate queue is bounded by the indexed word facts. Explicit cutoffs and other search options are preserved.
* **`Value` has a constructor more, `VUuid`, `ValueType` one more, `TUuid`, and `Takka.Edn.Edn` one more, `EUuid`.** Keep a catch-all case.
* **A typed attribute refuses a UUID**, and a `TUuid` attribute refuses everything else (`WriteRejected`, before anything is logged; a wrong condition of `writeIf` is a `BadArgument`).
* `takka` is `0.2.0.0`.

### `ecto_hosi`: facts, not tables

**A breaking change.** An Ecto schema is now a *view* of facts. Data written by `ecto_hosi` 0.2.0 (attributes `<schema>/<field>` and a `<schema>/ecto-kind` label) is not converted.

* Every schema of a Repo is `use Ecto.Hosi.View`, and says `hosi_where` (which facts make a record show up) and `hosi_owner` (who made it). A field is the attribute its source names; nothing is put in front of it. `Ecto.Hosi.Vocabulary` declares shared attributes; rules belong to attributes.
* **New:** an update through any view; many values (`hosi_many`); references to any record (`hosi_ref`); `Ecto.UUID` fields; `hosi_final`, `hosi_record_type`, `hosi_file`; tombstones (`hosi_tombstone`) and the delete rule; `hosi/owner` and `Repo.erase_account`; `Repo.write_facts`; `write_batch` steps with `record:`; `Repo.explain`, `Repo.facts`, `Repo.history(struct)` by field, `Repo.datalog(.., load:)`; `mix hosi.attributes`, `mix hosi.doctor`; `khana: [jvm: jar] | [dtlv: exe]`; a [guide](ecto_hosi/docs/guide.md).
* **Gone:** `Ecto.Hosi.Schema` and `hosi_append_only` (use `hosi_final`); `to:` of `hosi_ref`; reading or writing by name (`from "name"`, `insert_all("name", ..)`); the `EXISTS (..)` fragments; `{:error, _, {:other_facts, _}}` (now `{:refused, info}`).
* **Changed:** `Repo.highest` takes an attribute; `Repo.history(struct)` answers by field; `match` in `Ecto.Hosi.Query` asks for the view's facts and takes a field's value as Elixir has it; `Ecto.Hosi.Query.to_request/2` takes the Repo.
* **Loud:** a Repo whose database cannot be opened does not start; writes honour `timeout:`; a delete never removes facts the view does not show; a refused batch names its step; a misspelt attribute in Datalog or in `conflict_target` raises.
* **Fixed:** `not (x.field in ^list)` with two or more values answered records that are in the list; large `insert_all`, `update_all` and `delete_all` took quadratic time.

### The files

* `events/tail.log` begins with `HOSITL2\n` once it holds a UUID; a chunk that holds one is version 3; a manifest after a UUID was sealed is `hosi-manifest/3`.

## 0.2.0.0 (2026-11-26)

**No change to the files.** What 0.1.0 wrote, every 0.1.x and 0.2.x reads (the fixture of 0.1.0 is opened by every build), and a schema that uses none of the new things is the schema it was, so its khana is not made again.
0.2 asks more of "now": an order and a cut, pairs, words, and the newest *n* of what some people wrote. It is still one process on one machine, on a local disk ([what is promised](docs/guide/reference.md#what-03-promises)).

### New

* **`backup`** (experimental): copy the events of an open world into another directory while reads and writes go on; writes wait only for the last step.
  Also an operation of the C door (`backup`) and `Hosi.backup` in Elixir. [The guide](docs/guide/maintenance.md#a-backup-of-an-open-world).
* **`:order-by`, `:limit` and `:offset`** in a query (a relation `:find`; the forms Datalevin would answer without sorting or cutting are refused), **composite tuples** (`tuple`: a pair that is kept by the khana and held once) and **fulltext** (`fulltext`: words, with a CJK-aware analyzer; JVM khana, or any khana with a tokenizer, below; `clean` makes the khana again for it).
  What they are, what they cost and what they do not do: [the guide](docs/guide/queries.md#order-and-cut-tuples-and-words).
* **`highest`**: the *n* facts of one attribute with the largest values, from the end of its index, a page after a page (`:after` is the place of the last one). It reads about *n* facts and not all of them, where `:order-by … :limit` sorts every row first.
  One attribute with a type, and no filter. Also an operation of the C door (`highest`) and `Hosi.highest` in Elixir.
* **`highestIn`**: the same for the facts of *some keys*, "the newest *n* notes of the people I follow". The attribute is a pair `(key, order)` made with `tuple`; the answer is merged from one short walk for each key, so what it costs is the number of keys and *n*,
  not the number of notes those keys have. Also an operation of the C door (`highest-in`) and `Hosi.highest_in` in Elixir. What it costs, measured, and what it does not do: [the guide](docs/guide/queries.md#highestin-the-newest-n-of-some-keys).
* **`highest` and `highestIn` are experimental** in 0.2 (under that heading in `Hosigraph`): what they answer now is not meant to change, but their form may, in a 0.2.x, when an order that is not a long or the other direction is added.
* **A tuple crosses the C door:** a vector, with `nil` for a missing part. It is read, and asked for in an input or a condition; it is never written.
* **`hosigraph stdio`**: the operations of the C door over stdin and stdout, one line each, EDN or (`--json`) JSON; `--ids-as-strings` writes integers past 2^53 as strings. `{"type":"double","value":1}` says the type of a value. An executable of `hosigraph-abi`: [the guide](docs/guide/other-languages.md#hosigraph-stdio).
* **`KhanaDtlvRepl path`**: the khana through one resident `dtlv repl`, so a call costs a fraction of a millisecond (a read about 0.1 ms, a write 0.235 ms) and not the 25 ms of a process for each call, and it needs no JVM. It opens the same files, with the same write-ahead log (relaxed) and `transact-ack!` as `KhanaDatalevinJvm`.
  No `fulltext` without a tokenizer (refused at open). Tried with `dtlv` 1.2.11 only; the power going off was not tried. Also `[:dtlv-repl exe]` in the `:khana` of the C door's `open`.
  What it is, what was tried and what was not: [the guide](docs/guide/khana.md#where-now-lives).
* **Words of your own: a `Tokenizer`** (`hcTokenizer = Just tk`, experimental): the words of a `fulltext` attribute are made by a `Tokenizer` of the host (`tkWords`, `tkMark`, `tkClose`), so **the native khanas have `fulltext` too**, and a language that the analyzer of the JVM cuts badly (Japanese: pairs of characters) gets the words it needs.
  The events and the text are as written; the khana has the words beside it, in `<attribute>.words`. Off by default. A khana made with another `tkMark` is made again. A search of several words finds the entities that have all of them, within the best `:top` (a `:top` as big as the notes gives all of them). Tried with `KhanaDtlvRepl` (and, when it was still there, `KhanaDtlv`); not with the JVM. Not an option of the C door yet.
  What it does, what it does not, and its rough edges: [the guide](docs/guide/queries.md#words-of-your-own-a-tokenizer-experimental).
* **`example/hosi-mikke`**: a `Tokenizer` for Japanese from one resident [sudachi](https://github.com/WorksApplications/sudachi.rs) process (with a [SudachiDict](https://github.com/WorksApplications/SudachiDict) dictionary): 猫, 受付 = 受け付け, and 京都 is not found in 東京都. An example, not a part of the package; you bring the program and the dictionary.
  Tried on 4,602 real notes (a word searched alone was found in every note that has it). [Its README](example/hosi-mikke/README.md).
* The query parser reads a function's binding in every form (`[(f ?x) [?a ?b]]`, `[?x ...]`, `[[?e ?a ?v]]`), `$` and an option map as arguments, and a vector of values as a tuple.

### Changed (visible to a host)

* **`KhanaDtlv` is gone, and with it `dtlv exec`** (one process for each operation) and the `[:dtlv exe]` of the C door's `:khana`. Use `KhanaDtlvRepl path` / `[:dtlv-repl exe]` with the same `dtlv` file: it is the same Datalevin database in `khana-dtlv/`, so nothing has to be migrated.  The backfill is the one that gains most: 200,000 facts went in in 4.1 s through `dtlv exec` and in 1.8 s through the repl.

* **`Value` has a constructor more, `VTuple`, and `AttrSchema` has two fields more (`asTuple`, `asFulltext`).** Keep a catch-all case when you match a `Value`, and build a schema with `attr`, `many`, `identity`, … and not with the constructor. A schema that uses neither of the new things has the schema mark it had, so a world made before is not made again.
  (`takka`, which holds `Value`, is still `0.1.0.1`.)
* **`KhanaBackend` has a constructor more, `KhanaDtlvRepl`.** Keep a catch-all case when you match on it.
* **`HosiConfig` has a field more, `hcTokenizer`** (`Nothing` in `defaultConfig`). Build a config from `defaultConfig` with record syntax, as before, and nothing changes. A new type, `Tokenizer`, and `newKhanaRuntimeWith` (a runtime with a tokenizer).

### Not in 0.2

S3, live serving of a backfill, distribution and sync, metrics, JSON-LD import, thaw and compression of cold chunks. Windows, and a directory on a network file system. What is left is in `TODO.md`, under 0.3.0.
A world still has **one opener**.

## 0.1.0.0 (not released)

The first version you can keep data in: **one process on one machine, on a local disk.** What 0.1.0 wrote, every 0.1.x reads.
What is promised and what is not: [the guide](docs/guide/reference.md#what-03-promises).

### New

* **One opener at a time.** Opening a world that is open already, in this process or in another, stops with `WorldBusy` before anything is touched (`flock(2)` on `events/lock`; let go when the process dies).
* **Errors say which kind they are:** `WorldBusy`, `BackendMissing` (the khana's program is not where the config says), `SchemaRefused` (the khana cannot be made under this schema). The C door tells them as `world-busy`, `backend-missing`, `schema-refused`.
* **The files are a promise, and a test holds it:** `test/fixtures/world-0.1.0/` (chunks of both versions, a cold chunk, an erase record, an unsealed tail) is opened by every build.
* **A tail log of a format this code does not know is refused, not cut:** the first four bytes `HOSI` of `tail.log` are reserved for a later format (`Corrupt`; the file is left as it is).
  A record that cannot be read, with a whole record after it, stops the open with `Corrupt` (the byte where the bad record begins is in the message); a torn end, and a damaged last record (which looks the same), are cut.
* **`verify` holds a page of each khana at a time (10,000 facts), and each chunk while it checks it.** On a real world of 527,971 facts: 165 MB and 65 s with `KhanaDtlv`, 22 s with the JVM (it passes with a 256 MB heap).
  A khana that cannot be read for the comparison is a problem in the list (`khana: cannot compare: …`), and the second khana is closed and removed.
* `Hosigraph` lists what is **stable** and what is **experimental** (`freeze`, `historyTrace`, `stats`, `backfillSince`, and their types).

### Changed (visible to a host)

For a host that was written against 0.0.1.0:

* A khana program that is missing is `BackendMissing` (`backend-missing` at the C door), not `BadArgument`.
* A schema that the khana refuses is `SchemaRefused`, not `BadArgument`.
* `HosiError` has three more constructors. Keep a catch-all case when you match on it.
