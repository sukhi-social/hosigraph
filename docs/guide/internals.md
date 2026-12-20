# How it works inside

Files on disk, what happens after a crash, and how a question about the past finds its events.
**You do not need this page to use hosigraph.**

Read [Concepts](concepts.md) first for *event*, *khana*, *tail log* and *chunk*.

[All documents](../README.md)

## How the files are laid out

| Word in the design document | Form here |
|---|---|
| Tail log | `events/tail.log`. One `write` is one record (length + CRC32). If a record is cut, hosigraph keeps what is before the cut and removes the rest. |
| Hot chunk | `chunk.hosi`, `mphf.idx` and `filter.bin` in `events/chunks/<name>/`. One chunk for each kind and (creation) month. Nobody changes it. A chunk with no `filter.bin` is still read. |
| ID | `(milliseconds since 2026-01-01) << 21 \| sequence number` (63 bits). The id alone tells you the month. |
| MPHF | A *minimal perfect hash*: it gives each known key its own slot, with no collisions. This one is PTHash-style and written for this project (`Hosigraph.Internal.Mphf`). Each slot has a 32-bit fingerprint and the position of the body, which `Probe` checks. |
| Lock | `events/lock`: empty. Held with `flock(2)` for as long as the world is open (see "One opener at a time" under [Limits](reference.md#limits)). A file left behind means nothing. |
| Manifest | `events/manifest`. Line 1 is JSON. Line 2 is `sha256:`. hosigraph writes a tmp file and replaces the manifest by a rename. A chunk that is not in the manifest is outside the world; hosigraph cleans it up at open. A world that has ever erased something is `hosi-manifest/2`, and a build that knows only `/1` refuses it (it must not read it and show what was erased). A world that never erased is still written as `/1`, byte for byte as before. |
| Cold chunk | A chunk made by `freeze`: the events of one (kind, month), in bigger blocks (`hcColdBlockEvents`, 4,096 events; a hot chunk has 256), **no `mphf.idx`**, and `"tier": "cold"` in the manifest. It is found by the footer and one block, as on the deep path. |
| Erase record | `events/erase/<chunk>-<generation>.bin`, format `HOSIERS1`: the ids of that chunk that were erased, as sorted ranges (6 to 8 bytes for each scattered id; a whole day is one range of 28 bytes). The manifest lists it next to the chunk; it is not inside the chunk's directory and not in the chunk's hash, because it belongs to the world, not to the chunk. It goes when the chunk is written again (`clean`, `freeze`). |
| Use of months | `events/access.json`: when each (kind, month) was last read or written. A hint for `freeze`. It exists only when `hcColdAfterMs` is set. |
| Core material | `khana/` or `khana-dtlv/` (`Hosigraph.Internal.Khana`). Create becomes `Add`, Delete becomes `Retract`. The folded position (`folded-seq`) is in the same transaction. |
| Update | None. For an attribute with cardinality one, a newer Create wins. |
| Binary Fuse filter | `filter.bin`: a small structure that answers "is this id in the chunk?". A 3-wise Binary Fuse filter with 16-bit prints over the chunk's entity ids, written for this project (`Hosigraph.Internal.BinaryFuse`, after Graf and Lemire 2022). "Certainly not" is always right; "maybe" is wrong about 1 time in 65,536 for an id that is not there. |
| Zone map | The manifest keeps the month, the id range, and the seq range of each chunk. `historyTrace` shows how many chunks it skipped. |

The names of the file formats (`HOSICHK1`, `hosi-manifest/1`, `hosi.meta/folded-seq`) keep `hosi`.

### When the system stops

`openHosi` repairs these at the next open:

| Where it stopped | What happens at reopen |
|---|---|
| While it wrote the tail log | hosigraph cuts the half record. If the khana saw it, hosigraph builds the khana again. |
| After the tail-log write, before the fold into the khana | hosigraph folds it at reopen. If the khana refuses it, hosigraph drops that record. |
| While it wrote a chunk | hosigraph cleans up the chunk that is not in the manifest. The tail log stays as it is. |
| After the manifest swap, before the tail log is emptied | hosigraph ignores records with a sealed seq. Nothing is doubled. |
| While it wrote `manifest.tmp` | hosigraph removes the tmp file. The old world stays. |
| While `erase` wrote the records, before the manifest swap | hosigraph removes the records that the manifest does not list. Nothing was erased (the seal that came first stands on its own). |
| After the manifest swap of an `erase`, before the khana forgot the entities | The khana's `erase-gen` is behind the manifest's, so hosigraph builds the khana again at open, from the events, which leave the erased ids out. |
| While `clean` or `freeze` wrote a new chunk | The scratch directory (`.rewrite-…`, `.freeze-…`) is not in the manifest, so it goes at open. The old chunk stays. |
| After the manifest swap of a rewrite or a freeze, before the old chunk is removed | The old chunk and its record are not in the manifest any more, so they go at open. |
| While `clean` made the khana new | The old khana stays until the new one is checked and renamed. A leftover `….new` directory goes at open. If it stopped between the remove and the rename, there is no khana at open, so hosigraph builds it again. |
| While `access.json` was written | A leftover `access.json.tmp` goes at open. A missing or unreadable `access.json` means every month was just used, so nothing is frozen early. |

## The filter and the deep path

The design document says "S3 and the deep path. Zone maps, Binary Fuse filters, Range GET." and "A question about the past skips the chunks that it does not need to read." Here are the zone map, the filter and the deep path. **S3 is not here.**

**The order of the gates.** `history` (and `historyTrace`) asks each chunk the cheapest question first:

1. the zone map in the manifest (month, id range): no file is touched;
2. the chunk's erase record, if it has one (see [Erase](maintenance.md#erase-clean-and-freeze)): it is in memory, so an erased id is turned away without a read;
3. the chunk's filter, `filter.bin`: one small file, read once and kept in memory;
4. only for a "maybe": open the chunk reader;
5. the MPHF slot, its fingerprint, and the key check.

A chunk that the record or the filter turns away is **never opened** (a test checks that `xsReadersOpen` stays 0). `LookupTrace` has the fields `ltSkippedByErase` and `ltSkippedByFilter`. `verify` also checks that the filter never says no to an id that is in the chunk. (The design document puts the erase check last. Asking it first gives the same answer for less work; see item 9 of [`design-notes.md`](../design/design-notes.md).)

After the MPHF says "it is here", **Probe** asks the slot twice. It answers one of four things:

| Answer | Meaning |
|---|---|
| `Star` | the key matches |
| `LookAlike` | the fingerprint matches by chance, but the key is different. On the deep path it also means "the id is inside a block's range, but that block does not have it" |
| `NotStar` | the fingerprint is different (on the deep path, with no MPHF: the id is outside every block's range) |
| `EmptySky` | the slot is empty |

**The deep path** reads only the parts of a chunk that it needs.
A reader takes a `ChunkSource` (`Hosigraph.Chunk`): "give me these bytes of this file", "give me this small file whole", "how big is `chunk.hosi`". `localSource` answers from a directory. An S3 bucket would answer the first one with Range GET.
If the source has no `mphf.idx`, the reader does not need it: it binary-searches the footer's block table (first and last id of each block) and reads **one block**.

Measured on one made-up chunk of 4,000 ids (256 events a block), counting the bytes the reader asks for:

| | bytes |
|---|---|
| `chunk.hosi` | 40,428 |
| `mphf.idx` | 52,036 |
| `filter.bin` | 11,296 (about 22 bits an id; with 50,000 ids a test sees 19 to 20 bits, and the paper's formula goes toward 18 for very many) |
| open a chunk: 4 ranges (start, header, trailer, footer) | 645 |
| one lookup, no `mphf.idx`: 1 range | 1,604 to 2,564 |

The tests count the ranges too: opening takes 4 and less than a quarter of the file; one present id takes one range and less than a tenth of the file; an id past the last block takes none. The MPHF way and the block way give the same answers (a property test, for both chunk versions).
`mphf.idx` is bigger than the data here (about 13 bytes an id). On the deep path a chunk could do without it.

**Not here**

* **S3.** There is no S3 `ChunkSource`, no upload, and no manifest tier for a chunk that lives far away. `Events` only builds local sources. The plan is in [`TODO.md`](../../TODO.md).
* The filters are kept in memory with no limit, outside `hcReaderCacheBytes` (about 2.3 to 2.8 bytes an id). A bucket with millions of chunks needs a limit.
* Only a cold chunk (`freeze`) is written without `mphf.idx`; the deep path is reached by it, and by a source that does not have the file.

## What is inside a chunk

**A value dictionary** (chunk format version 2).

* A value that the chunk says many times is written once in the header, and the runs say "number 17" instead (2-3 bytes).
* A value goes in only when that makes the chunk smaller: a value of `len` bytes that appears `n` times is worth it when `n * (len - 4) > len`.
* Values are told apart by their bytes, not by `==`, so `0.0` and `-0.0` stay two values.
* The dictionary is read when a chunk is opened and stays in memory with the reader (it is part of what `hcReaderCacheBytes` counts).
* Chunks of version 1 (no dictionary) are still read; nothing rewrites them.

**Short numbers** (also version 2).

* Every number in a run is variable-length (LEB128, 1-10 bytes): the attribute number, the seq (counted from the chunk's first seq), the entity id (counted from the chunk's first id), the lengths, and integer values (zigzag, so `-1` is short too).
* A text value's length is one byte, not four. Point lookups work as before: the slot still points at the start of a run, and the run's head is read with one read of at most 30 bytes.
* On 20,000 made-up events (4,000 entities with a name, a type, an age, a language and a friend), `chunk.hosi` was 595,208 bytes in version 1 and 205,466 in version 2, with no compressor. (The dictionary alone took version 1 to 474,462; the short numbers did the rest.) Invented data is only a hint: names made of a few repeated words, random friend ids.
* A general compressor on top does not make version 2 smaller than version 1 (xz -9: 72.6 KB vs 70.0 KB; zstd -19: 94.4 KB vs 91.1 KB), because it had been squeezing the same fixed-width zeros.
* `mphf.idx` was not touched (about 13 bytes for each id).
* The dictionary is per chunk. One for the whole khana, or one shared by IRIs from outside the id space, is not built (`TODO.md`).

**Memory limit.** The open chunk readers (each holds the chunk's slot table, 12 bytes per id) have a limit: `hcReaderCacheBytes`, 64 MiB by default. The least recently used reader is closed first; the one just used is always kept, so a single huge chunk still opens. The count is about the slot tables only (`Events.xsReadersOpen` and `xsReaderBytes` show it).

## Notes on the current state

* **Speed is measured only roughly.** Each write fsyncs the tail log and the khana commits once, so one-by-one writes are slow. The design expects grouped writes.
* `Schema` is an argument of open. The events do not store it, but the khana keeps a mark of the schema it was folded under. Opening with another schema makes the khana again (beside the old one; it costs a fold of every event, about 0.13 ms an event with `dtlv`). A schema that the events or the log refuse stops the open with `SchemaRefused`, with the khana and the log untouched. See item 6 of [`design-notes.md`](../design/design-notes.md).
* Writes go one at a time (`MVar`). Reads run in parallel. `history` takes the lock for a moment to see the manifest and the tail log in a stable state, so a seal in progress is not visible.
* The MPHF is a minimal PTHash style (load factor about 89 %, about 4 keys for each bucket, 16-bit pilots). The choice between PtrHash, PTHash, and RecSplit is open.
* `takka/` exports the types (`Value`, `Schema`, …), EDN, and the Datalog and pull syntax (`Takka.Types`, `Takka.Edn`, `Takka.Syntax`). hosigraph needs these to write to Datalevin and to read its answers back.
* **The khanas inside the process are the newer ones.** The khana is Datalevin (through one `dtlv repl` or a JVM), or one inside the process: khana-rs (what a plain build links) or khana-rkt (`KhanaRacket`, experimental). Neither of the two has `fulltext` yet. If Datalevin gets a native core of its own, it would be a new backend next to these.
* The license is the Blue Oak Model License 1.0.0 (see [`LICENSE`](../../LICENSE) and [`dependency-licenses.md`](../dependency-licenses.md)).

## Open questions for the design document

[`design-notes.md`](../design/design-notes.md) gives the details. Each item says what the prototype does and what it asks of the design document.

1. **A chunk also needs a sequence number (seq).** The fold needs the order of Create and Delete, and which Create is newer.
2. **The "month" is the month in which the entity was created, not the month of the event.** A Delete or update of an old entity goes into an old month's chunk. How should this meet the freezing unit?
3. **A khana plus a tail log cannot be read together** (a Datalevin `Db` is one LMDB read transaction). Instead, hosigraph folds into the khana at each write (write-through).
4. **Who decides whether a write is allowed?** A type error or a unique-key conflict shows only when hosigraph folds into the khana.
5. **There are two fast paths.** "Now" comes from the khana. "The events of one id" comes from the MPHF.
6. **The schema is an argument of open; the khana keeps a mark of it.** The cardinality sets the meaning of Create, so it changes the fold; a different schema at open makes the khana again.
7. **The 63 bits of the id have no room for a node id.** Where does the room for distribution go?
8. **The parts have names that the design document does not have** (Events and Khana). Should the design document take these words?
