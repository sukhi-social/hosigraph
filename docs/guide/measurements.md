# Measurements

How long things took and how much memory they used. **One run on one machine each:** the numbers show how big a thing is, not how fast it will be on yours.
To choose a khana backend, start with [where "now" is kept](khana.md).

[All documents](../README.md)

## Measurements

These compare Datalevin's ways of running. khana-rs is not in them.

**The machine:** taken on **2026-11-16** on an Apple M4 with 16 GB, macOS (arm64), the world on the internal SSD, GHC 9.10.3 (`-O1`), Datalevin 1.2.10 (JVM: Temurin 21), `fsync` on.
**The program:** **`scripts/bench.hs`** does it all (build it with `scripts/build-ghc.sh bench`; it is not part of the cabal package). Run it alone on the machine: the numbers are times.

### What a call costs

An item is a `write` of 2 facts, a name and an age; 200 of each.

| | `KhanaDatalevinJvm` | `dtlv exec` (removed) |
|---|---|---|
| `write`, one item at a time | 1.05 ms | 24 ms |
| the same items through `writeMany` (for each item) | 0.06 ms | 0.14 ms |
| `getEntity`, one at a time | 0.66 ms | 24 ms |
| `getEntities`, 200 together | 2.7 ms | 26 ms |
| 6 queries (one by one → `queryMany`; each asked once before, so it is not the first) | 2.0 → 1.0 ms | 160 → 30 ms |
| `stats` | 1.0 ms | 24 ms |

* **Grouping helps `dtlv exec` (removed) most**, because starting a process is almost all of its time (200 entities: about 180 times faster; 6 queries: about 5 times). A JVM call is cheap already (about 50 times; about 2 times).
* The fsync of the tail log made almost no difference on this Mac (under 0.1 ms; not part of the run above).

### Where the promise ends (power cuts)

* hosigraph called only `fsync(2)` then, and on macOS that does not wait for the disk write cache. Since 0.3.0-rc.3 it uses `F_FULLFSYNC` on macOS, which does wait. A file system that refuses `F_FULLFSYNC` (some network and FUSE ones) gets plain `fsync`, which does not. What that costs is not measured.
* A world's directories, and its `tail.log`, have their names synced at every open, so the first writes of a new world are kept at a power cut, on macOS only where the file system takes `F_FULLFSYNC`.
* An account that may pass through the directory that holds the world but not read it cannot sync that directory. An existing world still opens (the error is let go), and a world it makes there fails to open. If such a world was made anyway (say, by an open that was let go after it made the directory), its own name is not known to be on the disk until something that may read the parent syncs it.

### `KhanaDtlvRepl`

Measured on **2026-11-22**, on the same Mac, with `dtlv` 1.2.11 and **not by `scripts/bench.hs`**, so it is not in the table above.
A small program over `openHosiWith` (not in the repository): a world of 1,000 people, then one call at a time through `Hosi`, median of 500 for the repl and of 60 for `dtlv`, `fsync` on.

| | `KhanaDtlvRepl` | `dtlv exec` (removed) |
|---|---|---|
| `write`, one person at a time | 0.235 ms (0.37 ms without the write-ahead log) | 23.1 ms |
| `getEntity` | 0.106 ms | 22.4 ms |
| `[:find (max ?a) .]` | 0.098 ms | 25.1 ms |

* The slowest of the 500 calls took 2 to 8 ms; the 95th percentile is under 0.35 ms.
* It starts in about 25 to 30 ms (263 ms the first time, when `dtlv` was not in the file cache). That is from a small probe, not through hosigraph.
* In that probe the process held about 53 MB after it opened a database, and about 108 MB after 1,000 writes and 140 point queries. The JVM's memory (below) is from another world; none of these were taken side by side.
* The JVM was not run in this measurement (there was no JDK 21 on the machine), so the table does not say how the repl and the JVM compare.

### What a world costs

A made-up world: 25,000 entities of 4 facts each (name, age, score, tag), so **100,000 events**, written in groups of 500 by `writeMany`.

| | `KhanaDatalevinJvm` | `dtlv exec` (removed) |
|---|---|---|
| the writes | 3.1 s | 2.6 s |
| open, the khana is in step | 1.5 s | 0.1 s |
| open, the khana is 100 batches behind | 1.5 s | 0.1 s |
| **open, the khana is made again from all the events** | 2.8 s | 2.3 s |
| memory of the khana's program | 260 MB after an open, 400 MB at most | 90 MB at most (one process for each call) |
| memory of hosigraph itself (GHC) | about 50 MB | about 50 MB |
| on disk | events 1.4 MB, khana 11 to 22 MB | events 1.4 MB, khana 8 MB |

* Opening with the JVM takes about 1.4 s even when nothing is to be done: that is the JVM starting.
* A world of 25,000 entities is **small**. Nothing here was measured above 530,000 events.
* The memory of `dtlv exec` (removed) is the largest of its processes, from `time -l` over the whole run; sampling every 25 ms misses a process that lives for 25 ms (the sampling saw 40 MB, and `time -l` saw 89 MB).
* On a made-up world of 100,000 *people* (2026-11-13) one `dtlv` took about 260 MB, and the JVM about 300 MB resident that a smaller heap did not remove. The memory depends on the data. The JVM is started with no heap setting.

### Real data is much slower to make again

A copy of a real server's data (527,971 events, 54,402 entities, 288 attributes, 53 chunks, 96 MB, 2026-11-07), one run each:

| Making the khana again | Time |
|---|---|
| `dtlv exec` (removed), world on the Mac's internal disk | **34 s** |
| `dtlv exec` (removed), world on an external SSD | 71 to 111 s (about 0.13 ms for each event, against 0.02 ms above) |
| JVM | **7 s** (an open that has to do it: 10 s) |

The same happens again when the schema changes.
**To plan the worst open:** for `dtlv exec` (removed) take **events × 0.15 ms** (the slower disk), and for the JVM **events × 0.02 ms**. Use these, not the made-up numbers.

### What `verify` costs

`verify` makes a second khana and compares the two a page at a time (10,000 facts, whole entities). So it costs a rebuild and a walk through both, and what it holds is a page, not the khanas.

* On the same real data: `dtlv exec` (removed) **65 s**, and 165 MB for the largest process (`time -l`; hosigraph is 157 MB of it). The JVM **22 s**, and it passes with `-Xmx256m` (23 s).
* A JVM given no limit takes up to a quarter of the RAM: 870 MB of it was resident here, and that is the JVM's choice, not what `verify` needs.
* Each page is asked from Datalevin with a count (`seek-datoms` with `n`). Without the count, Datalevin makes every fact after the start before anything is cut (read in its source), and the JVM ran out of 2 GB.
* A page of 50,000 facts held 605 MB in hosigraph, which is why the page is 10,000.
