# Design notes: open points of the Phase 1 prototype

> About names: the design document calls the "now" part the "core material" (芯材). In hosigraph, it is the **khana** (刹那, "a moment" = now).
> The part that groups the tail log, the chunks, and the manifest is called **Events**.
> In these notes, "core material" means the khana (see "What the names mean" in docs/guide/concepts.md).

These notes list the open points of the Phase 1 prototype of the [design document v0.2.0-draft](hosiDB-design-v0.2.0-draft.md).
Each note says what the prototype does and asks what the design document wants. Item 9 was added for Phase 3 (the local part: Erase, cleaning, freezing). Item 10 was added for the backfill (reading the past into a khana, newest first).

## 1. A chunk also needs a seq

In the design document, only the tail log has a sequence number.
But to build the core material again (to fold the chunks), the fold must know
**whether a Create or a Delete came first, and which Create is newer**, from the chunks alone.
A chunk is sorted by kind, then month, then ID, so the sort order does not give the time order.
So each event in a chunk has a `seq` (8 bytes).
The fold sorts the events of all chunks and of the tail log by seq.

Suggestion: add "an event has a seq, and the chunk keeps it" to the "Data model" of the design document.

## 2. The "month" is the month in which the entity was created

The design document sorts by kind, then creation month, then ID. The ID tells you the creation month. It does not sort by update date.
In the prototype, a Delete and a newer Create go into the chunk of **the month in which the target entity was created**.

* Good: the ID tells you the month, so a point lookup skips whole chunks of other months (a test checks this).
* Concern: each time somebody changes an old entity, a small chunk appears in an old month.
  A "cold month" also gets new hot chunks. Inside one freezing unit (kind × month), frozen and hot data live together.
  This must be decided together with the freezing rule (how cold is cold) and with thawing (copy to a new hot chunk).

## 3. Read the core material and the tail log together

Design document: "When you read, look at the core material and the unsealed tail log together."
A Datalevin `Db` is one LMDB read transaction (the same was true of the in-process engine this prototype once had). It has no place to put other data on top of it.
To make the whole Datalog engine read two sources together is a big job.

The prototype uses **write-through**: `write` appends to the tail log (fsync), and then folds into the core material.
The core material is the fold of all events, not only of the sealed chunks.
But it can still be built again (from the chunks and the tail log), and "now" never stays old.

Other ways: (a) before a read, fold the tail log into the core material (lazy). (b) Read the two sources together only for ID lookups, and show Datalog results only after the seal.
Open question: which way is closer to the intent of the design document?

## 4. Who decides whether a write is allowed

A type error (a string for `age`) or a unique-key conflict shows **only when the fold runs** (the khana holds the schema).
But the design writes the tail log first. If the tail log keeps an event that the core material refuses, the fold fails at every restart.

The order in the prototype:
1. Append to the tail log and fsync.
2. Fold into the core material (one transaction).
3. If the core material refuses, cut that one write from the tail log and return `WriteRejected`.

If the system stops in the middle, the next open folds again. It drops a record that the core material refuses (nobody got a reply).
The promise for events in chunks is: "every accepted event can be folded".

## 5. There are two fast paths

The fast path in the design document is: the MPHF returns a number, the system compares the key, checks the invalidation, and answers.
In the prototype, **the core material answers "now", and the MPHF answers "the list of events of this ID"** (each chunk has its own MPHF).

* `getEntity` (now) → the core material
* `history` (the past) → narrow by month → narrow by ID range → MPHF → fingerprint → key in the body

In Phase 3, the invalidation record (Erase) joins the `history` path (and asks earlier than the design says: see item 9).
How Erase works on the "now" path (does the data stay in the core material until the cleanup?) is answered in item 9 too: yes, it stays until `clean`.

## 6. The schema is an argument of open, and the khana keeps a mark of it

Whether an attribute has cardinality one or many changes the meaning of Create (replace or add).
So **the result of the fold depends on the schema**.
You give the schema when you open. The events do not store it.
The khana does keep a mark of it (a hash of every attribute's name, type, cardinality and uniqueness), written when the khana is whole.
At open the mark is compared with the schema you gave:

* the same: the khana catches up in place, as before;
* different (or from a khana made before the mark was kept, or a khana that holds nothing while events exist): the khana is made again from the events, **beside the old one**, and takes its place only when it is whole;
* the events (sealed) or the log (unsealed) refuse the new schema: **open stops** with `BadArgument`, and the old khana and the log are left as they were. Open again with the schema they were made with.

To read the mark, the old khana is opened with only its own bookkeeping declared, and the schema you gave goes to it only when it is kept. Datalevin writes the schema it is opened with into the file (even one that holds data of another type), so a schema that may still be refused must not be given to a khana that is to be left as it was. (A refused open used to change the type of an attribute in the old khana's catalog; a test now compares the whole of what `dtlv dump` shows, before and after.)

A batch in the log that the khana refuses is cut (as a crash leftover: nobody was told it was written) only when the khana says it was made under this very schema. Under a different or an unknown schema it may be the schema that refuses it, so nothing is cut.
Any change of the schema, even a new attribute, makes the khana again: a new attribute may already have events (Datalevin takes attributes nobody declared), and the events cannot be asked cheaply.

## 7. The 63 bits of the ID

The ID has a 42-bit millisecond count and a 21-bit sequence number. This gives about 139 years and up to 2 million IDs in one millisecond.
The entity ID of the khana is a signed 64-bit number, so 63 bits is the limit.
To make IDs that never collide across nodes (room for distribution), the ID needs node bits or random bits. There are no spare bits.
One option: a 12-bit sequence and 9 bits for the node. Phase 0 ("ID scheme") must decide this.

A UUID is now a value (`TUuid`), so a host can give its records a UUID of its own (UUIDv7, say) beside the ID. That does not change the ID, and does not answer this question.

## (Extra) What the tests check

* MPHF: any set of different keys maps one-to-one to [0,n) (QuickCheck, 300 runs); a serialization round trip; 50,000 keys (the shape of real IDs).
* Chunks: any list of events that you write is the same when you read it; every ID finds only its own events; an ID that is not in the chunk is not found; a damaged file gives `Corrupt`.
* Tail log: a round trip; detection of a cut tail.
* The 5 places where the system can stop; a core material that is ahead of the events or behind them (it catches up from the chunks and the tail log); a deleted core material; a changed manifest or chunk.
* A record that is in the log but that the core material refuses (right after a stop) is dropped at open, and its seq number is left free.
* A refused write (type error, unique-key conflict) leaves no trace in the log and none in the sequence numbers.
* The zone map: the system does not read chunks of "other months" or "outside the range"; the fingerprint refuses without a read of the body.
* IDs still grow when the clock goes back; 3000 IDs in one millisecond; 4 parallel writers × 25 writes.
* Seal 20,000 events in 4 steps → look up every ID → reopen → `verify`.

## 8. The parts have names that the design document does not have

The code has two parts that the design document does not name.

* **Khana** (刹那 = now = core material): the part that the system builds from the events and that you can throw away. It sits on Datalevin.
* **Events**: the tail log, the chunks, the manifest, and "find the events of one ID". This part holds the truth. It knows no khana and no Datalog.

`Events` has an interface of **three beats: write (record) → see if the khana accepts → confirm (commit) or cancel (rollback)**.
Suggestion: name these three beats (especially the cancel) in the "write flow" of the design document.
They make it easy to put another khana on top.

## 9. Phase 3 (the local part): where the prototype differs from the design document

What `erase`, `clean` and `freeze` do is in [the guide](../guide/maintenance.md#erase-clean-and-freeze). These are the places where the prototype chose differently from the design document,
or where the document says nothing. Each one asks the design document to take the choice, or to say why not.

1. **The erase record is asked right after the zone map, not last.** The design's read order is "filter → MPHF → key → invalidation". Here it is "zone map → record → filter → MPHF → key".
   The record is in memory, so an erased ID is turned away with no file read at all; asked last, the same ID would first cost a filter and a block. The answer is the same, and
   `LookupTrace` has a field of its own for it (`ltSkippedByErase`).
2. **The record is not part of the chunk's hash.** `ceHash` stays the identity of the chunk's content, which the design wants for distribution (the same chunk, the same hash, on every node).
   The record belongs to the *world*: it is a file of its own (`events/erase/<chunk>-<generation>.bin`), listed in the manifest next to the chunk and not inside the chunk's directory.
   That also means it works the same when the chunk is on S3. `verify` checks the record's own hash.
3. **The manifest is `/2` once the world has ever erased.** An old build must *refuse* such a manifest, not ignore the field it does not know and show what was erased. A world that never erased
   is still written as `/1`, byte for byte as before. It is `/2` when the erase generation is above 0, not only when a record exists, because the counter must only go up: if `/2` depended on the
   records alone, `clean` taking away the last record would write a `/1` without the counter, and it would start again at 0. The price is that a world that erased once stays `/2`.
   The other way would be to reset the counter in memory when the last record goes. Which one does the design want?
4. **One manifest swap for each rewritten chunk, not one for the whole run.** The design says one swap per run. Small steps keep each swap cheap, and they let a host call `clean` a little at a time,
   in each quiet moment (`coMaxChunks`). The price is more swaps; a crash between two leaves a world in which some chunks are clean and some are not, which is a good world.
5. **Ranges, not Roaring bitmaps.** The design suggests a Roaring bitmap for single IDs. An ID is 63 bits and a month holds about 2^52 of them, so a million erased IDs are a density of 2^-32:
   a Roaring container would hold one ID each. A list of sorted ranges (a single ID is a range of one) took 4 to 8 bytes for each ID, and a lookup took 70 to 160 ns, for 1,000 to
   1,000,000 IDs (a probe, in the plan; the guide gives the table). A whole day or a whole month is one range. A flag for "single ID" would save about one byte an ID (17 %); not worth
   a second file format until a number asks for it.
6. **"Now": the entity's own facts go, and the file is made new.** The khana retracts the *entity's own* facts only (not `:db/retractEntity`, which would also take other entities' references to it), so
   that "now" stays equal to a fold of the events minus the erased ones, and `verify` agrees. A retract leaves the bytes in Datalevin's LMDB file (measured, on the native `dtlv` and on the JVM),
   so `clean` ends by making the khana a new file: a compacted copy, and a full rebuild when the copy cannot be made. The crash recovery is a rebuild too: if the khana's `erase-gen` is behind the
   manifest's, the khana is built again at open. This is where the design's question "does the data stay in the core material until the cleanup?" is answered: it does.
7. **The user unit is found in the events, not in "now".** An account's things are not one range of IDs (an ID is a time), and a post the account already deleted is gone from "now" but its Create and
   Delete are still in the chunks. So `EraseOwnedBy` reads the Create chunks for the attributes the caller names. This costs a scan of the chunks it reaches; the design's "a range suits everything
   of this user" fits the date unit, not the user unit. (If the design wants this to be cheap, it needs an index from owner to IDs; the plan has a proposal for per-owner objects, not built.)
8. **Freezing and note 2.** A late write into a frozen month makes a new hot chunk (the month is that of the entity, note 2). The prototype lets the next freeze turn it into a second cold chunk,
   and never merges cold chunks, and has no thaw. Whether a month that is written again should be thawed, or its cold chunks merged, is not decided; it needs the numbers of a real world.
   The first rule of freezing is the design's version 1 (last read or write older than a threshold); the other rules are not here.
9. **After a record goes, the guard goes.** While a chunk has a record, a write to an erased ID is refused. When the chunk is written again, or was dropped whole, there is no record, and the ID is
   free: a write would make a new, lonely entity. Keeping the erased IDs for ever would stop that, but the list would grow without bound; the design's "pruning horizon" is the place to decide it,
   together with distribution (a node that was away must still learn what was erased).
   A **public** id (the host's primary id) is kept, though: an erase writes its SHA-256 to `erase/retired-N.txt` in the same swap, and a write that
   gives it to a new entity is refused (Design 3: a public id goes to one entity, ever). Someone outside may still point at it, and a new entity
   behind it would be someone else. The list grows by 32 bytes an id (64 as hex text) and is read into memory at open; the pruning horizon is the place to decide that too.
10. **What "physically gone" does and does not mean.** It means gone from hosigraph's own files (chunks, records, tail log, the khana); a test puts a marker text in the data and looks in every file.
    It does not mean gone from freed disk blocks, SSD wear-levelling, snapshots and backups, an S3 bucket's old versions, or a copy the caller made. An ID carries its creation time, so while a record
    exists it says that something was created at that moment and erased; there is no content in it, but it is a trace, and it goes with its chunk's rewrite. The design document should say this
    in plain words wherever it promises that Erase makes data gone.
11. **A pointer to an erased entity stays as a number.** Someone else's reply to an erased post, or a mention of an erased account, keeps the ID it points at, which now points at nothing.
    Blanking such pointers rewrites other people's entities, a different and bigger operation, and it is not planned.

## 10. Backfill: reading the past into a khana, newest first

`backfillSince` builds a khana for the entities created from a month onward, reading the events from the newest to the oldest, and says after each step what can be asked
(what it does is in [the guide](../guide/maintenance.md#reading-the-past-into-a-khana-newest-first)). The design document does not have this; these are the choices.

1. **The order is the order of writing, not of creation.** The newest writes come first, and the creation month is only the stop line. This was the choice for this version: show today's content first and go back into the past.
   The other order also works: read the newest *month* first, all its chunks together, newest event first. An entity's events all live in the chunks of its creation month (item 2), so each month would be whole as soon
   as it is read, and `Coverage` would be simpler. The price of the order taken is that a month is whole only when its oldest chunk has been read (an old month that is edited today stays pending until the end).
   Which order the design wants is open; the fold needs only that the events of *one entity* come newest first, which both orders give, so changing the order changes `eventsBackEach` only
   (and the sentence in `backStep`'s comment that every step is older than the steps before, which would then hold for each entity, not for the whole).
2. **An update may arrive before its Create.** The khana holds the update as it is, so the entity shows with the facts known so far. The rule that makes this safe is one line: *an older event never overrides a newer one*.
   For one attribute with cardinality one, the first Create read settles it, unless a newer Delete took out exactly that value (then it is settled as absent). For cardinality many, each value is settled by its newest event.
   So a fact that is put in is never taken out later, and at any step the khana holds a part of what the finished khana holds. The tests check this against folding oldest first (a property test, with any step sizes) and by cutting the
   rules one at a time (five breaks, each caught).
3. **"Queryable" is about whole entities, not about the whole khana.** A chunk is made for a creation month, and an update or a delete of an entity goes to the chunks of the month it was *created* in (item 2). So when every chunk
   of a month has been read, every entity created in that month is whole. `Coverage` says which months are so (`cvComplete`) and which are not yet (`cvPending`); `cvQueryable` is "nothing pending". It is cautious on purpose:
   an entity of a pending month may already be whole (its Create came first), and the report does not say so. A question that joins through a reference to an entity of another month may still see a pointer to nothing.
4. **The state grows with what was read.** To know that an attribute is settled, the fold remembers its (entity, attribute) until the end, and for cardinality many each value it has seen. With the chunks in memory one group at a time
   this is the only thing that grows; it is about one entry for each fact read.
5. **Live serving** (`startLiveBackfill`). The choices:
   * *Writes that arrive meanwhile* are folded forward into the backfill khana as the world's khana folds them, and remembered in the same `Back` the reading keeps (`backForward`): what they remember is exactly
     what `backStep` remembers for the same events; only what goes into the khana differs (the newer word wins, where the reading ignores the older one). A write that deletes a fact the backfill has not read yet
     holds it back, as a Delete read from a chunk does. The catch-up is by seq (everything after the last seq folded in), so a seal in between changes nothing.
   * *The partial khana is never the world's own.* It is a separate thing, asked by name (`liveSnapshot`), and becomes the world's only when it is whole: every step read, and nothing left out. A backfill from a later
     month is never whole (TODO's second open point, the first answer).
   * *The lock* is held for one step, not for the reading. What is read is planned under the lock (the log and the manifest as they are then), and the chunks it planned are held: `erase`, `clean` and `freeze`
     are refused meanwhile, rather than reading a chunk that a retire took away. Letting them run (a snapshot that keeps retired chunks readable until the reading is done) is not built.
   * *Swapping in* stamps it as `buildKhana` does (folded seq, erase number, schema mark), checks its count against the live khana, and moves it in with `installFreshKhana`. It is built in the world's directory
     so that the move is a rename.
   (This is not the Phase 2 of the design document, which is S3 and the deep path.)
