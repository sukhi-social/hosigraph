# Errors, limits and promises

Look here to learn what can go wrong, what hosigraph does not do, and what will stay the same in 0.3.x.

[All documents](../README.md)

## Errors

A `HosiError` says which kind it is, so you can act without reading the text. The C interface gives the same kind as `{:error :kind ...}` (with status `HOSI_ERR_APP`).

| `HosiError` | C kind | What it says | What you do |
|---|---|---|---|
| `WriteRejected` | `write-rejected` | the batch was refused (for example a wrong type); nothing was kept | change the batch |
| `WriteUniqueViolation` | `unique-violation` | a unique value is already held; it carries the attribute and holder when the backend named them | read or choose another value, then retry |
| `KhanaFailed` | `khana-failed` | the khana backend failed or stopped answering; nothing was kept | retry; check the backend process or installation |
| `UncertainWrite` | `uncertain-write` | the khana's answer was lost, so the batch **may have been written**: its events are kept and will replay | **do not send it again blindly**; read first |
| `BadArgument` | `bad-argument` | the call itself is wrong: an empty batch, an id that is not an entity, a range that ends before it starts | change the call |
| `Corrupt` | `corrupt` | a file does not match what its hash or format promises | stop; look at the world with `verify` |
| `WorldBusy` | `world-busy` | the world is open already, in this process or another | close the other one, or try later. Nothing was touched |
| `BackendMissing` | `backend-missing` | `dtlv`, or `java` and the Datalevin jar, is not where the config says | install it, or fix the path |
| `SchemaRefused` | `schema-refused` | the khana cannot be made under this schema (a type that clashes with the data, a unique value that is not unique); nothing was changed | open again with the schema the world was made with |

On writes, a khana backend that dies, cannot start, or stays silent is `KhanaFailed`; a Datalevin unique constraint is `WriteUniqueViolation`. Errors caused by the caller in queries and values, outside writes, are still not fully separated from backend failures; that work is in [`TODO.md`](../../TODO.md).

## Limits

**Queries**

* `query` does not accept `InRules`, because a `Rule` is a structure and not EDN text. Write the rules inside the query.
* **`dtlv` 1.2.10 cannot do `(max ?x)` or `(min ?x)`** (`KhanaDtlvRepl` runs the same interpreter as `dtlv exec` did). In `dtlv exec` 1.2.10 they returned the whole collection of values. They seem to resolve to `clojure.core/max` and `min`. `count`, `sum`, and `avg` are correct, and the same jar on a JVM is correct too, so the problem is in the native `dtlv`'s interpreter. hosigraph returns an error and does not read the result. **`dtlv` 1.2.11 does them right** (tried through `KhanaDtlvRepl`; its test asks for both). The canary test for `dtlv exec` went with it.
* The query parser refuses aggregates such as `distinct` or `(max 2 ?x)` before they reach Datalevin, so no backend can send them.
* NaN and ±Infinity have no EDN form, so hosigraph refuses to write them.
* **The order of rows is not guaranteed** (a Datalevin answer is a set), unless the query has `:order-by` (see [Order and cut](queries.md#order-and-cut-tuples-and-words)). Sort the rows before you compare them otherwise.

**Tested on**

* Datalevin 1.2.10 in a JVM (Temurin 21), on macOS arm64 and, in CI, on Linux x86_64.
* The native `dtlv` 1.2.11 on Linux x86_64 (job `dtlv`).
* The numbers in [Measurements](measurements.md) are from one machine.

**One opener at a time**

* A world (a directory) is open in one place at a time. The first `openHosi` takes a lock (`events/lock`, `flock(2)`) and keeps it until `closeHosi`. A second one, in this process or another, stops with `WorldBusy` before it touches anything.
* The lock is let go when the process dies, however it dies. A `lock` file left behind means nothing.
* It keeps two writers from overwriting each other's records in the tail log.
* **Not promised:** a directory on a network file system (`flock` may say yes to two machines), and Windows (there is no `System.Posix` there).
* This is for readers too: **in 0.3 a world has one opener, and a second process cannot even read a world that the first one has open.** A lock that readers share (for a backup, or an inspector) is not in 0.3; it is in `TODO.md`. To read a world that is open elsewhere, ask its owner for a `backup`, or copy `events/` while its owner is closed.

## Schema evolution and old facts

The events do not store the schema. When you open with another schema, the events are folded again under it, **but old values are not converted.**

* A string fact written under `TString` is refused when the attribute later becomes `TKeyword`.
* A text fact written where a composite tuple now stands is refused when the attribute later becomes `tuple`.
* The open stops with `SchemaRefused`, and the world can still be opened with the old schema.

This strictness is on purpose: Datalevin 1.2.10 accepts a bare string for a keyword attribute, but indexes it wrongly and can fail later with a Java `ClassCastException`. There is no automatic rewrite in 0.3: migrate by writing explicit new facts, or a new world under the new schema.

## What 0.3 promises

hosigraph 0.3 is **an embedded database for one process on one machine, on a local disk.** It brings Datalevin along (the `dtlv` program, or JDK 21 and the standalone jar), and the README says so on its first screen.
A plain build also links the Rust khana (`khanaRust`), which needs no Datalevin and is new: see [where "now" is kept](khana.md).

**What 0.1.0 and 0.2.x wrote, 0.3 reads.** The event format did not change; **the API did.** The default `Hosigraph` module now exposes host primary ids and hides internal numeric entity ids. The numeric-id API moved to `Hosigraph.Internal.Raw` and has no normal stability promise.
S3 brings network failures, which is a different promise (0.4).

### The files

| File | What is promised |
|---|---|
| `events/manifest` | `hosi-manifest/1` and `/2` are read by every 0.1.x and 0.2.x. `/3` (a world into whose chunks a UUID was ever sealed; it stays `/3`) is read from the release that has UUIDs. A format this code does not know is refused (`Corrupt`), and nothing is touched. |
| `events/chunks/*/chunk.hosi` | `HOSICHK1`, **versions 1 and 2**, are both read (a world that began before 0.1 has version 1). New chunks are version 2, and **version 3** if they hold a UUID (the same layout, with value tag 6). A later layout will have a new version number, not a changed meaning. |
| `filter.bin`, `mphf.idx` | Version 1 of each. A chunk may have no `filter.bin` (it is read without it) or no `mphf.idx` (a cold chunk). |
| `events/erase/*.bin` | `HOSIERS1`. |
| `events/tail.log` | See below. |
| `khana-dtlv/` | **Nothing.** It is derived. A khana that is missing, behind, or made under another schema is made again from the events. |
| `khana-rkt/` | **Nothing.** It is derived, like `khana-dtlv/`. Used by khana-rs and khana-rkt. |
| `events/access.json`, `events/lock` | Nothing. A hint, and a lock; both may be missing. |

**`events/tail.log`**

* Records of `length:4  crc32:4  payload`, with **no header** while no record holds a UUID.
* A log that may hold a UUID begins with the 8 bytes `HOSITL2\n` (put there by writing a new file and renaming it, before the first such record is appended). The records after the mark are the same.
* The first four bytes `HOSI` are reserved: no record starts that way (read as a length, it would be 1.1 GiB).
* A mark this code does not know is **refused** (`Corrupt`) and not cut. 0.1.x and 0.2.x refuse the UUID mark the same way.
* A **torn end** (a crash in the middle of an append: the last record is short, or does not match its CRC) is cut at the open.
* A bad record with a **whole record after it** is not a torn end but damage: the open is refused (`Corrupt`, with the byte where the bad record begins), and the file is not cut. To open anyway, **keep a copy** and cut `tail.log` at that byte (what follows is lost).
* A damaged *last* record cannot be told from a torn one, and is cut.

**Warning: a world that holds a UUID cannot go back to 0.2 or older.** Their open stops with `Corrupt` (at the log's mark, or at `hosi-manifest/3`) and touches nothing (tried with the build from before UUIDs: an unsealed UUID, a sealed one, and a sealed one with later writes). A world that never held one is written as before, and the build from before UUIDs opens it (tried).

**A test holds this.** `test/fixtures/world-0.1.0/` is a small world that 0.1.0 wrote (made by `spec --make-fixture DIR`), with chunks of both versions, a cold chunk, an erase record, and a tail that is not sealed. Every build opens it, and must show the events listed in `expected.txt`, and (with each khana) answer for each person as `expected.txt` says.
**If a change makes that test fail, it is a change of the format.** It needs a new version number and a reader for the old one. Do not make the fixture again to make the test pass.

Not tried: a world written by a build *older* than 0.1.0 (0.0.1.0). Its chunks are version 1, which the fixture has; its tail has the same shape. It was not opened with a real one.

### The names

`Hosigraph` lists its names in the export list, in groups. Those **before the heading "Experimental"** are stable: within 0.3.x they are not removed, and what they mean does not change.
New names, new fields in `HosiConfig`, in the reports and in `AttrSchema`, and new constructors of `HosiError` and of `Value` may come. So build a config with `defaultConfig { … }`, and keep a catch-all case when you match an error.

| | Names |
|---|---|
| **Stable** | Opening (`Hosi`, `HosiConfig`, `defaultConfig`, `openHosi`, `openHosiWith`, `closeHosi`, `withHosi`, `KhanaBackend`); writing (`Op`, `Ref`, `WriteValue`, `write`, `writeMany`, `writeIf`, `Cond`, `seal`, and their reports); `erase`, `clean`; reading now (`getEntity`, `query`, `queryCells`, and the `…Many` forms); `history`; `rebuildKhana`, `verify`; ids; `HosiError`, `Event`, `Kind`; the words of the khana that `Hosigraph` re-exports. |
| **Experimental** (may change, or go, in a 0.3.x; the changelog says so) | `freeze` (when a month is cold is not settled; the cold chunk's file is promised, the call that makes it is not); `backup`, `BackupDone`; `historyTrace`, `LookupTrace`, `Probe`; `Stats`, `stats`; `Coverage`, `backfillSince`; `LiveBackfill` and its calls; `highest`, `highestIn` (an order that is not a long, and the other direction, may come; what they answer now is not meant to change). |
| **Not promised** | `Hosigraph.Internal.*`, including `Hosigraph.Internal.Raw`. `Internal.Raw` mirrors the numeric database model and is practically stable, but may change when the database changes. |

**One exception:** `Hosigraph.Internal.Events` **used alone** (no khana) is promised for `EventsConfig`, `defaultEventsConfig`, `openEvents`, `closeEvents`, `withEventsLock`, `record`, `recordMany`, `commit`, `rollback`, `seal`, `history`, `eventsAfter`, `lastSeq` and `verifyEvents`. The rest of that module (erase, freeze, rewrite, access stamps, the pieces the khana folds from) is the inside of `Hosigraph`. If you use the events alone, you own "now": there is no khana to keep in step with them.

The C interface (`hosigraph-abi`, `libhosi`) is not covered here. It has been seen working on macOS and Linux (see [other languages](other-languages.md)), and it has its own documents.

### Not in 0.3

S3, distribution and sync, metrics, JSON-LD import, thaw and compression of cold chunks. Windows, and a directory on a network file system.
