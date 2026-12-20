# khana-rkt as the main khana, with many readers

> [!WARNING]
> **This plan is out of date.** Since 2026-12-20 a plain build takes the Rust khana, [khana-rs](../../khana-rs/README.md), and khana-rkt is in `legacy/`.
> So khana-rkt did not become the main khana. The text below is kept as it was written; do not read it as what hosigraph does now.
> For that, see [where "now" is kept](../guide/khana.md).

A plan, written 2026-12-04. Nothing here is promised by 0.3. It says what "khana-rkt is the main khana" means,
what is missing for it, and how readers (many of them, in this process and in others) are to work, since that
shapes the rest.
What is already built of it is listed at the end ("Done").

## What "main" means here (choice A)

* **What is given to people changes.** The prebuilt libhosi and hosi-ex bundles carry khana-rkt (Racket inside,
  about 22 MB of bundle beside the library); ecto_hosi's examples and its default are `khana: [racket: dir]`; the README
  and the guide tell the in-process khana first, and Datalevin second.
* **Datalevin stays.** `KhanaDtlvRepl` and `KhanaDatalevinJvm` keep working and keep their tests. They are what a host
  takes when it wants Datalevin's own analyzers for `fulltext`, or a world from before 0.3.0-rc.2 (`hcLegacyReplay`).
* **The Haskell package does not change its default.** The cabal flag `khana-racket` stays off: with it on, a plain
  `cabal build` would need a Racket CS built from its source with `-fPIC`. A Haskell host that wants khana-rkt turns
  the flag on, as today.

Moving a world from Datalevin to khana-rkt needs no migration: the khana is made again from the events at the first
open (it is derived; that is the point of it).

## What is missing

1. **The same answers.** These tests run on Datalevin and not on khana-rkt: `dtlvTests` (12: the fast path, rules
   as EDN, `:order-by`/`:limit`/`:offset`, `indexPage`, `highest`, `highestIn`, composite tuples, `uniqueValue` on a
   tuple, schema evolution, awkward strings), `wordsTests`, `regionsTests`, `writeQueueTests`. Almost none of them is
   about Datalevin; they move to the tests every backend runs, and what fails on khana-rkt is fixed.
2. **`fulltext`.** khana-rkt refuses a `fulltext` schema today. First, the tokenizer way (`hcTokenizer`, the
   `<attribute>.words` attribute that the native `dtlv` uses) on khana-rkt as well; khana-rkt's own BM25 later, if
   wanted.
3. **Errors by kind.** khana-rkt imitates Datalevin's English so that `uniqueViolationOf` can read it. Instead,
   `hosi.rkt` answers `{:kind :unique-violation :attr … :holder …}` (and the other kinds), and Haskell stops reading
   words. The Datalevin side does the same through `ex-data`.
4. **Rules as data**, not only as EDN text (`InRulesEdn`).
5. **A measurement against Datalevin**, on the same data, before the README says "main".
6. **Readers** (below).

## Readers

### Three kinds

| | where | today |
|---|---|---|
| **in the writer's process** | Haskell threads; Racket's reader places | queries and scans go to reader places; point reads wait behind a write on Racket's thread; `history` waits for the events lock, and so for a write that is in flight |
| **beside the writer, in another process** | a backup, an inspector, an admin console, a second server process that only reads | `WorldBusy`: one opener per world |
| **with no writer** | the same, while the writer is down | `WorldBusy` is not raised then, but a reader would open the world as a writer |

The design gives all three **one way to read**: a *read view*. The writer's own threads use it too, so there is
one code path to get right, and one set of tests.

### What a reader is promised

* **One cut.** A read sees the khana at one commit and, for the past, the events up to the seq that commit has
  folded (`hosi.meta/folded-seq`, F). Never part of one write.
* **In the writer's process**, a read that starts after a write returned sees that write (as today).
* **In another process**, too: in shared mode (below) the khana's commit is on the disk before the write
  returns, so a read that starts after that sees it.
* **What a reader does not see:** a write that is in the tail but not yet in the khana (an uncertain write, or a
  khana that is catching up). `readerLag` says how far behind the khana is (`lastSeq` of the events minus F).
* **After a crash, no read until the khana has caught up.** The khana on disk can be behind writes that were
  acknowledged before the crash (it is flushed after the events). In the writer's process the open folds the tail
  before it returns the handle, so this holds already. A reader process must not read while the writer is still
  doing that: the writer holds an exclusive `flock` on `events/recovering` from the open of the events until the
  khana has caught up, and a reader takes it shared at the start of each read (and waits, or answers `WorldBusy`).
  Without it a read misses an acknowledged write (`spec/Hosigraph/Protocol/Crash.lean`: `reads_have_acked`, and
  `CrashReadEarly.stale_after_reopen` for the read that does not wait).

### Sharing is a property of the world

redb 5.0 (the version the store pins) has `ConcurrencyMode::SingleWriter`: one process writes, any number open the
file read-only and see each newest commit. Two facts, both checked here (see "Done"), decide the shape:

1. **A write that is not durable cannot be shared.** In that mode redb refuses `Durability::None`: such a commit lives
   in the writer's memory only. Today every khana write is `Durability::None` (the events are already fsynced, and
   the khana can be made again), so shared mode costs **one more fsync for each write**. Measured on this machine
   (redb alone, one row): 9 µs for a commit today, 276 µs shared; 20 rows: 22 µs and 372 µs. On a Mac with
   `F_FULLFSYNC` it will be more.
2. **A reader shuts out an exclusive writer.** An `ExclusiveWriter` open beside a reader fails
   (`DatabaseAlreadyOpen`). So if each writer chose its mode from its own configuration, a backup left running
   would stop the server from starting.

So:

* **Shared mode is opt-in, and it is recorded in the world**, as a file `sharing` in the khana directory
  (`khana-rkt/sharing`, one line: `readers`). A writer reads it at open and opens the khana in that mode,
  whatever its configuration says. `hcReaders = OtherProcesses` (`:readers :others` through the C door) writes the
  file at an open; `hcReaders = ThisProcess` takes it away, and is refused (`WorldBusy`, "readers are open") while a
  reader has the file open.
* **The cost of the fsync is shared out where it can be:** `writeMany` and the write queue already put many writes
  into one khana transaction, so they pay one fsync for all of them.
* **Later, if the fsync is too dear:** fsync the tail and the khana side by side (two threads), and answer when both
  are done. A crash between the two can leave the khana ahead of the events; the open sees that (F > `lastSeq`) and
  makes the khana again. A reader may then have seen a write that was not kept (`CrashParallel.seen_then_lost` in
  `spec/Hosigraph/Protocol/Crash.lean`). That is a weaker promise, so it is a setting of its own, not the default
  of shared mode. Even there the answer to the writer waits for the tail's fsync: answering once the khana has it
  loses an acknowledged write (`CrashAckEarly.acked_then_lost`).

### The khana file is made again under a reader

A rebuild (`rebuildKhana`, a schema change, `clean`'s compaction) makes a new khana beside the old one and renames
it into place (`placeFreshKhana`). A reader keeps reading the old file, which is still whole, until it lets go.
At the start of each read, a reader asks whether the file at the path is still the one it opened (`store-replaced?`:
one `stat`). If not, it opens the path again and checks the schema mark; a different mark is `SchemaChanged` for
that reader, and nothing is read under the wrong schema.
On Windows a file that is open cannot be renamed over: there a rebuild while a reader is open fails with
`WorldBusy` ("readers are open"), and is tried again at the next open.

### Reading the past from another process

The writer keeps the tail in memory (`TailState`); a reader in another process reads `events/tail.log` from the disk.
A read of the past takes a view in this order:

1. read the manifest (its generation G, `sealedSeq` S, the chunks, the erase records);
2. take a khana snapshot, and read F from it;
3. read the tail, keeping the records with S < seq ≤ F. Every record S + 1 … F must be there: if F > S and the
   tail is empty, starts past S + 1, or ends before F, a seal happened between 1 and 3 (it moved those records into
   a chunk that the manifest of step 1 does not list): start again at 1;
4. events from the chunks are kept only up to seq ≤ F as well (the khana can be behind a seal, after an uncertain
   write).

A batch that the writer takes back out of the tail (a refused write, `rollback`) was never folded, so step 3 never
shows it. A record cut short at the end is a write in progress; `readTail` already stops before it.

**Chunks that go away.** A rewrite, an erase or `clean` retires chunk directories and erase records. `history`
already handles this in the writer's process: if a chunk cannot be read and the manifest's generation has moved, it
takes a new view and tries again (`historyTraceAfter`). A point read in a reader process does the same.
That is not enough for a **long read** (`eventsAfter` for a backfill, a backup, a verify): it may never finish
under a busy writer. Long reads **pin** a generation:

* Each long read holds a pin file of its own, `events/readers/<random id>`, with a shared `flock` on it for as long
  as the read runs (a writer that can take the lock exclusively knows that the reader is dead, and removes the
  file). Two long reads in one process have two files, so neither can overwrite or clear the other's pin.
* Before the read it writes G into its file, then reads the manifest again and checks that it is still G (if not,
  it writes the new one and checks again). When the read is done it removes its file.
* The writer, when it retires files of generation G or older, deletes them only if no live pin is ≤ G. Otherwise it
  lists them in `events/retired`, and sweeps that list at the next seal, `clean` and open.
* `clean` promises that what was erased is gone from the disk. A pin holds that up. So `clean` reports what is still
  held, and by which readers (`crHeldByReaders`), and takes a time to wait (`coReaderWaitMs`) before it answers.
* A chunk name can be used again by a rewrite, so a reader's cache of open chunks is keyed by the name **and** the
  sha256 that the manifest gives.

### In the writer's process

* **A read never waits for a write.** `history` stops taking the events lock: at each commit the writer publishes
  the view (the manifest, the tail state, the erase records) in one `IORef`, and a reader reads it without the lock.
  `readKhana` keeps the lock only for recovery, as now.
* **Point reads stop waiting for a write on Racket's thread.** While a write is in flight there, a point read goes to a
  reader place instead (it costs about 150 µs more, which is less than waiting for the write); when nothing is being
  written, it stays on Racket's thread (tens of µs).
* The pool of reader places stays one for the process (about 60 MB each). A reader process has its own Racket and
  its own pool; `rpReaders` is how many it wants.

### The calls

* **Haskell:** a new module `Hosigraph.Reader`, with `openHosiReader :: HosiConfig -> FilePath -> Schema -> IO HosiReader`
  and `closeHosiReader`. A `HosiReader` has the reads only (`getEntity`, `getEntities`, `query`, `queryCells`,
  `indexPage`, `highest`, `highestIn`, `history`, `readerLag`, `stats`): a write is not a refusal at run time, there
  is no function for it. The writer's `Hosi` gives its own read view to the same functions (`readerOf :: Hosi -> HosiReader`),
  so in-process code can be written against `HosiReader` and moved to another process unchanged.
* **The C door:** `open` takes `:mode :reader`. The reads are the same operations; a write, `seal`, `erase`, `clean`,
  `freeze`, `rebuild` and a backfill answer `:read-only`. A world that is not in shared mode, or whose writer is not, answers
  `:world-busy` with the reason.
* **Elixir:** a Repo with `read_only: true` (ecto_hosi already has a `Fake` and a real backend; a read-only Repo
  raises on `insert`, `update`, `delete`). For an admin console, a reporting node, a backup job.
* **Datalevin under choice A:** LMDB lets many processes read too, so the read view can have a Datalevin form later
  (the `dtlv repl` or the JVM opening the same files to read). The first version has reader processes for khana-rkt
  only; `openHosiReader` on a Datalevin world answers `BackendMissing` with that reason.

### Not in this design

Many writers (redb has `MultiWriter`; hosigraph's events have one writer, and keep it). A world on a network file
system (redb's range locks are not safe there, and neither is `flock`). Reader processes on Windows are not tried.

## The order of the work

| | what | done when |
|---|---|---|
| 0 | **The store can share its file** | done (below) |
| 1 | The khana backend as a record of functions, with a read view apart from the writes (`KhanaWrite` / `KhanaRead`) | `Khana.hs` has no case on the backend outside the constructors; a fake khana can be given in tests |
| 2 | The same answers: the tests listed in "What is missing" run on every backend; `fulltext` with a tokenizer on khana-rkt | `[rkt]` runs them, and they pass |
| 3 | Errors by kind from `hosi.rkt` (and `ex-data` on the Datalevin side) | `backendFailure` and `uniqueViolationOf` read no words |
| 4 | Readers in the writer's process: the published view, point reads off Racket's thread while writing | a read during a slow write does not wait for it (a test with a write held open) |
| 5 | The `sharing` mark, `hosi.rkt`'s reader open, `openHosiReader`, the cut for the past | a reader process sees each write after it returns; a rebuild under a reader; the tail cut during a seal |
| 6 | Pins and `events/retired`; `clean` with readers | a long read through a busy writer finishes; `clean` says what readers hold |
| 7 | The C door, hosi-ex, ecto_hosi `read_only: true` | `abi_racket.py` with a reader process beside a writer |
| 8 | Measured against Datalevin; bundles with Racket by default; the README and the guide tell khana-rkt first | the numbers are in `docs/design/perf-notes.md`, including where Datalevin is better |

Steps 1 to 3 do not depend on readers, and can go first, in any order.

### What the spec requires of steps 5 and 6

Each rule was checked on a model in `spec/Hosigraph/Protocol` (Veil), with the same protocol minus the rule shown
to fail. The test named is the one the step is done with.

| step | rule | model | test |
|---|---|---|---|
| 5 | no read in a reader process while the writer catches up after a crash (`events/recovering`, above) | `Crash.reads_have_acked`; fails: `CrashReadEarly.stale_after_reopen` | a reader opened during a slow recovery (a fault hook in the catch-up) answers only after it, and sees every write acknowledged before the crash |
| 5 | the tail must hold every record S + 1 … F; if F > S and it is empty, starts past S + 1 or ends before F, start again from the manifest (one function, used by the read and by the tests) | `ReadView.one_cut`; fails: `ReadViewNoRetry.gap_without_restart` | a seal between the reader's steps 1 and 3, by a fault hook, including a seal that leaves the tail empty |
| 6 | one pin file per long read: write G, read the manifest again, pin the new one if it moved; remove the file when done | `Pin.never_broken`; fails: `PinNoRecheck.gone_before_pinned` | two long reads in one process keep both pins; a read through a busy writer finishes |
| 6 | the writer deletes retired files only if no live pin is ≤ their generation | `Pin.never_broken`; fails: `PinIgnored.gone_under_pin` | files of a pinned generation stay through seals and an erase |
| 6 | a pin file is removed only by one who takes its lock; `clean` tries the locks itself before it sweeps (so a dead reader's pin does go, not only may) | `PinClean.clean_true`, `dead_reader_released`; fails: `PinNoFlock.live_pin_removed` | a reader killed with a pin: the next `clean` reaps it and says the erased data is gone |

## Done

* **The store (`legacy/khana-rkt/store`) can share its file.** `Store::open_with(path, Sharing)`: `Exclusive` (as before),
  `SharedWriter` (redb's `SingleWriter`; every write durable, whatever the caller asked), `Reader` (read-only; a write
  is `KHS_READ_ONLY`; it does not make or repair a file). An open that another process's open rules out is
  `KHS_BUSY`. `replaced()` says when another file was put at the path. The C entry points are `khs_open_shared`,
  `khs_sharing`, `khs_replaced`; `khs_open` is unchanged.
* **Racket (`khana/redb.rkt`):** `(store-open path #:sharing 'exclusive | 'shared-writer | 'reader)`,
  `store-sharing`, `store-replaced?`, and the kinds `'busy` and `'read-only`.
* **Tests:** `cargo test` (13, among them a reader in another process that follows 200 writes, which CI now runs in
  `khana-rkt.yml`) and `tests/store-test.rkt` (a reader beside a shared writer, `'busy` both ways, a khana swapped
  under a reader).
