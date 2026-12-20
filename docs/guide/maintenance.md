# Erase, freeze, carry, back up, rebuild

Jobs you run on a world now and then. hosigraph has **no timer**: your program decides when to run them.

| You want to | Use | Loses data? |
|---|---|---|
| delete entities (a user asks, or a retention rule) | [`erase`](#erase-make-entities-gone) | **yes** |
| remove what was erased from the disk | [`clean`](#clean-let-it-go-from-the-disk) | **yes**, this is what makes it final |
| pack a quiet month into one file | [`freeze`](#freeze-a-quiet-month-goes-cold) | no |
| keep only what makes "now" in old months | [`carry`](#carry-a-closed-month-keeps-only-what-makes-now) | **yes**, the past |
| copy a world that is in use | [`backup`](#a-backup-of-an-open-world) | no |
| build a khana, newest events first | [backfill](#reading-the-past-into-a-khana-newest-first) | no |

**Before you use `erase`, `clean` or `carry`, make a [backup](#a-backup-of-an-open-world).**

Words used on this page: a **chunk** is a file of sealed events that never changes. The **manifest** is the list of chunks. See [Concepts](concepts.md) and [files on disk](internals.md#how-the-files-are-laid-out).

[All documents](../README.md)

## Erase, clean and freeze

The design document says "Erase, cleaning, freezing". What is here is the **local** part, which needs no S3.
The S3 side (a remote chunk that must be written again, old object versions, the sweep of a bucket) is not here; see [Not here](#not-here).

### Erase: make entities gone

```haskell
r <- erase h [ EraseIds [post]                                       -- a post the user deletes later
             , EraseBetween from to                                  -- everything created in [from, to), UTC
             , EraseRange lo hi                                      -- every id from lo to hi
             , EraseOwnedBy ["post/author", "media/owner"] [account] Nothing ]   -- what an account owns
```

One call makes one new manifest, however many erasures it holds. The report (`EraseReport`) says:
the new erase generation (a counter of erasures), the chunks dropped whole, the chunks that got a record, how many facts left "now", and the ids that `EraseOwnedBy` found.

**By date**

* An id has its creation time in it, so a span of time is one range of ids.
* "Date" is when the *entity* was created, not when an event happened. An edit made today to an old post is in the old month, so erasing that month takes the whole post.
* Boundaries are UTC. You convert.
* A retention rule ("nothing older than N days") is the same call with a moving `to`.

**By owner**

* What an account owns is **not** one range. It is spread over time, and some of it was deleted already (gone from "now", but its Create and Delete are still in the chunks). So `EraseOwnedBy` looks in the events.
* It finds every entity that has, in a Create event, one of the attributes you name with one of the owners as its value. hosigraph does not know what `post/author` means; you give the names on each call.
* The account itself is not something it owns: add `EraseIds [account]` to remove it too.
* A window (`Just (from, to)`) limits it to what was created then.
* Any Create event counts, not only the newest. This finds a thing whose pointer was deleted. The other side: a thing that moved to another owner afterwards is also found for the first owner (hosigraph has no idea of a transfer).
* It does not look at the value's type either: an integer attribute that happens to equal an owner's id matches, if you name that attribute.
* It reads every Create chunk the window reaches, **while writers wait**.

**Several levels.** When a public id is erased, it can no longer name an owner in a later call. To erase several levels together, use `EraseOwnedThrough [["post/author"], ["media/post"]] [account]` (C interface: `[:owned-through [[:post/author] [:media/post]] [account]]`). Each level looks through the historical Create events for the ids found at the level before. All levels are collected before the erase commits. Add `EraseIds [account]` if the account itself should also go.

**An erased public id is never given again.** The erase keeps the SHA-256 of each erased entity's primary id (in `events/erase/retired-N.txt`, in the same manifest swap). That file holds no id itself, while the erased Create events keep it until `clean`. A write that gives one of them to a new entity is `WriteRejected`. `clean` keeps the file. Something outside (a follow, a reply, another server) may still point at the old id, and a new entity behind it would be someone else.

**What it does, in order** (under the events lock):

1. Seal the tail (a record cannot reach the tail log).
2. For each chunk: if the erase covers all the ids it can hold, **drop the chunk** (no record, no rewrite; erasing a whole month is only a manifest swap). Otherwise write a **record** (`events/erase/…`, the ids as ranges).
3. Swap the manifest. **This is the commit point.**
4. Take the entities' own facts out of the khana, and write the erase generation in the same transaction.

**After it**

* `history` of an erased id is empty (the record is asked right after the zone map; no filter and no block is read).
* A rebuild of the khana leaves the id out.
* A `write` to an erased entity is refused (`BadArgument`) for as long as its chunk still has the record. A chunk that was dropped whole leaves no record, so there the id is free again.

**What stays.** A fact of *another* entity that holds an erased id as its value (a reply to an erased post, a mention) keeps the number. It points at nothing. This is on purpose: blanking such pointers would rewrite other people's entities, a different and bigger operation that is not here.

**If it stops** after the manifest swap and before the khana step, the erase is committed anyway (the events are the truth), and the next open builds the khana again. If the khana step fails without a stop, `erase` throws the khana's exception; reopening, or `rebuildKhana`, makes "now" agree.

### Clean: let it go from the disk

`erase` hides at once, but the bytes are still in the chunk, and the retracted facts are still in the khana's file. `clean` finishes the job.

(This was measured: after a retract, a marker text was still in Datalevin's `data.mdb` twice, in the native `dtlv` and in the JVM alike. LMDB reuses freed pages *sometime*, which is luck, not a promise. A plain copy keeps the bytes; a compacted copy has none. With the write-ahead log of the JVM khana (and of the repl's) the bytes are also in `txlog/segment-*.wal` and in `snapshots/*/data.mdb`, and *stay there until `clean`*: retracting, writing more, closing, none of it removes them. So the promise is the same, "after `clean` it is nowhere", but the time in between differs: without the log it was sometimes gone by luck, with it it is there for sure. The compacted copy has neither directory, and the old khana directory is replaced as a whole, so the log goes with it.)

It works in this order:

1. **Rewrite the chunks that have a record.** For each: read its events (leaving out the erased), write a **new** chunk (new zone map, filter and MPHF), and then, under the lock, if the old entry is still in the manifest exactly as it was, swap the manifest (one swap for each chunk) and remove the old chunk and its record. A chunk with nothing left gets no new chunk. No lock is held while the new chunk is written, so writes go on. `coMaxChunks` limits the work of one call, so you can call `clean` a little at a time in quiet moments.
2. **When no chunk has a record any more, and the khana file may still hold what an erase took out, make the khana a new file.** The khana keeps `clean-gen` (the erase generation at which the file was last known to hold no erased value) next to `erase-gen`; `clean` acts when it is behind. This also covers an erase that only dropped whole chunks, which needs no rewrite.
    * The quick way is a **compacted copy** of the khana (no replay: what is alive is written, what was taken out is not).
    * It is not trusted: the copy is opened and compared with the live khana (same folded seq, same number of facts). If it cannot be made or does not agree, the khana is built again from the events.
    * `crKhanaRebuilt` says which happened. If it is often `True`, look at your `dtlv` or your disk.
    * This step holds the events lock.

Calling `clean` with nothing to do costs a look at the manifest and at one small fact in the khana. Do **not** call `clean` or `freeze` while you hold any lock of this `Hosi`.

**The proof that it is done** is a test: a marker text is put into some entities; after `erase` it is still in a chunk and in the khana (the test checks that, so it cannot pass by luck); after `clean` it is in no file under the database directory (`events/` and the khana), the other entities are still there, `verify` is `[]`, and it is still so after a reopen.

### What "gone" means

**Gone** means gone from hosigraph's own files: chunks, records, tail log, and the khana.

It does **not** mean gone from:

* freed disk blocks, or SSD wear-levelling
* snapshots, Time Machine or other backups
* an S3 bucket's old versions (S3 is not here yet)
* any copy you made yourself

While a record exists, it says that *something was created at that moment and erased* (an id carries its creation time). There is no content in it, but it is a trace, and it goes when its chunk is written again. After that the manifest stays `/2` and `events/erase/` stays as an empty directory, unless an erased entity had a public id: then the manifest stays `/4` and `events/erase/` keeps the file of retired ids.

### Freeze: a quiet month goes cold

```haskell
cfg = defaultConfig { hcColdAfterMs = Just (30 * 86400 * 1000) }     -- Nothing (the default): nothing is ever cold
...
r <- freeze h defaultFreezeOptions { foMaxUnits = 10 }
```

A **unit** is a (kind, month) pair. The **rule** is the first version of the design document's: a unit is cold when `now - max lastRead lastWrite >= hcColdAfterMs` and it has a hot chunk.

* *Read* is a `history` for an id of that month (for both kinds: "somebody was interested in that month").
* *Write* is a seal that made a chunk there.
* Nothing else counts: not a rebuild of the khana (it reads everything, in order, and would make everything warm), not an erase, a rewrite or a freeze.
* Units are frozen in order of kind, then month, oldest first. `foMaxUnits` limits one call.

A freeze puts the hot chunks of a unit into **one cold chunk**: bigger blocks (`hcColdBlockEvents`, 4,096 events), no `mphf.idx`, `tier` `"cold"` in the manifest. It reads through the erase records, so a freeze **also finishes the Erase** on that unit (the records of the chunks it replaced go with them). `history` answers the same before and after; only where the events are found changes (the footer and one block, not an MPHF slot). The khana is not touched.

* A late write into a frozen month makes a new hot chunk. The next freeze puts it into a **second** cold chunk. Cold chunks are not merged with each other.
* **There is no thaw.** Locally the cold way costs a little more for each `history` than the MPHF way (about 2 times in the probe under [Measured](#measured), and both are microseconds), so a thaw would buy little.
* **There is no compression.** The format has none at all; leaving out `mphf.idx` is what makes a cold chunk smaller.
* `events/access.json` holds the use of each unit. It is written at every seal, at the end of `freeze`, and at close (a tmp file and a rename; no fsync, since it is a hint; a failed write is ignored). Without `hcColdAfterMs`, nothing is kept in memory and the file is never written. A stop between two writes of it loses the reads since the last one, so a month may look colder than it is and be frozen a little early. That costs a slower read, nothing else. A missing or unreadable file means "every month was just used".

### Carry: a closed month keeps only what makes now

**Warning:** `carry` removes history.

```haskell
r <- carry h defaultCarryOptions { carBefore = Just (2026, 9), carMaxMonths = 2 }
```

It does what a bookkeeper does when a period closes: the entries go, the balance is carried forward.
In each month (the creation month of the entities), of the events up to a **cut** (a seq), only those that make "now" at the cut stay: for each fact that holds then, its **last Create**. The rest leaves the disk:

* a Create and the Delete that took it out again;
* a value that a newer Create of a cardinality-one attribute replaced (that leaves no Delete: the newer Create wins);
* a Delete of a value that was not there.

Nothing new is made: what stays keeps its id and its seq, and every event after the cut stays as it is.

* **"Now" does not change**, today or after any later write: the fold goes one (entity, attribute) at a time, and for each the kept events put in exactly the facts that held at the cut (`carryEvents` in `Hosigraph.Internal.Fold` has the reason; the tests check it with QuickCheck, and against a khana folded again from the events). The khana is not touched.
* **The cut** is `carThrough` (a seq), never further than what is sealed: the tail is not touched. `carBefore` limits it to the months before one, `carMaxMonths` to so many, the oldest first.
* **A month is written again** as at most two cold chunks, its Creates and its Deletes, in place of all its chunks, hot and cold. It reads through the erase records, so it also finishes an Erase there. A month with nothing to leave out is not written, so a second carry at the same cut costs a read and changes nothing.
* **The primary key keeps all its events** (a public id goes to the entity it was first given to), and so does every attribute in `carKeep` and every `hosi.` attribute.
* **What it costs: the past.** `history` of an entity tells, for the time up to the cut, only what held at the cut. `EraseOwnedBy` finds an entity by the Creates its events still have, so a thing whose owner was changed, or removed, before the cut is **no longer found by the old owner**. A backup taken before still has everything.
* **Cardinality is the schema's of today.** A khana rebuilt later under a schema that makes an attribute cardinality many does not get back the values a newer one replaced: they are gone.
* While a live backfill runs, `carry` is refused, as `erase`, `clean` and `freeze` are. Call it when the host is quiet.

### From the C door

`erase`, `clean` and `freeze` are operations of the C interface too (`hosi.h` did not change; see [other languages](other-languages.md)):

```
{:op :erase :args {:erasures [[:ids ["acct-1" "acct-2"]]                      ; these entities, by their public ids
                              [:span "post-5000" "post-9000"]             ; every id from the first to the last, in creation order
                              [:between 1767225600000 1769904000000]       ; created in [from, to): ms since 1970-01-01T00:00Z
                              [:owned-by [:post/author :media/owner] ["acct-77"]] ; ...and with a window:
                              [:owned-by-between [:post/author] ["acct-77"] 1767225600000 1769904000000]]}}
  => {:ok {:generation 3 :dropped [...] :recorded [...] :retracted 12 :owned ["acct-1" "acct-2"]}}
{:op :clean}                          ; or {:op :clean :args {:max-chunks 5}}
  => {:ok {:rewritten [{:chunk "…" :into "…"}] :skipped [] :records-left 0 :khana-cleaned true :khana-rebuilt false}}
{:op :freeze}                         ; or {:op :freeze :args {:max-units 2}}
  => {:ok {:frozen [{:kind :create :month "2026-09" :into "…"}] :skipped []}}
```

`open` takes two more keys in `:config`: `:cold-after-ms` and `:cold-block-events`. Without `:cold-after-ms`, `freeze` does nothing.
`:into nil` means that nothing of the chunk was left. The interface does not show the erase record of a chunk (it is a file of the world, as `ceFiles` is).

### Measured

One machine (macOS arm64, GHC 9.10.3 -O1, local APFS), one run each. So these are the *size* of each thing, not promises. **Not measured:** Linux, S3, a world with more than one month.

**The erase record** (ranges of ids; ids are real `makeId` values; a probe that is not part of the package):

| shape | file | bytes a range | build | encode | decode | `member` |
|---|---|---|---|---|---|---|
| 1,000 ids over a year (an ordinary account) | 7,958 B | 7.96 | 0.7 ms | 0.4 ms | 1.0 ms | 160 ns |
| 100,000 ids over a year (a very busy account) | 695 KB | 6.95 | 90 ms | 19 ms | 23 ms | 99 ns |
| 1,000,000 ids inside one month | 5.95 MB | 5.95 | 1.6 s | 217 ms | 246 ms | 121 ns |
| 1,000,000 ids, one for each millisecond (a burst) | 4.00 MB | 4.00 | 0.13 s | 177 ms | 231 ms | 69 ns |

So a record is small, and asking it costs nothing next to reading a block. The slow part is building a set from random ids (it sorts a Haskell list); it happens once, when `erase` writes the record.

**A made-up world through `Hosigraph.Internal.Events`** (no Datalevin; 50,000 entities, 4 events each, 100 owners, one month, a seal every 2,500 entities so 20 hot chunks; `sync` off, so the write time says nothing):

| step | result |
|---|---|
| the world as written | 20 hot chunks, 6.49 MB (`chunk.hosi` 5.70 MB, `mphf.idx` 0.65 MB, `filter.bin` 0.13 MB) |
| `history`, hot, warm | 37 µs an id |
| `ownedBy`, one owner of 100 (500 entities) | 73 ms, over 200,000 events in 20 chunks |
| `erase` of those 500 | 5 ms; every one of the 20 chunks gets a record; `history` stays 34 µs |
| `clean`'s rewrite, 20 chunks | 418 ms; 6.43 MB afterwards |
| `freeze` of the month | 404 ms; one cold chunk, 5.97 MB (`chunk.hosi` 5.85 MB, no `mphf.idx`, `filter.bin` 0.12 MB) |
| `history`, cold, warm | 87 µs an id (about 2.3 times the hot one); the same answers as before the freeze, and `verify` is clean |

**What to take from it**

* `freeze` saved **about 7 %** here, not "half". Its saving is the size of `mphf.idx`, which is large only when an entity has few events. (In the chunk of 4,000 entities with one event each under [the filter and the deep path](internals.md#the-filter-and-the-deep-path), a chunk without `mphf.idx` would be about half the size.) With 4 events an entity the events are most of the bytes and `mphf.idx` is 10 % of them. How much your world saves depends on how many events an entity has.
* The cold read is slower for each id because it reads a block of 4,096 events and not 256; it is still microseconds. A first `history` after a reopen, with nothing cached, took 2 ms on the cold chunk.
* `ownedBy` is a scan: 73 ms for 200,000 events is about 0.4 µs an event, **while writers wait**. If it grows in a straight line, a world a hundred times bigger would hold writers for several seconds.
* The numbers for `clean`'s second half (the khana made new: a compacted copy, or a rebuild) were not taken at this size; in the tests the khana is small.

### Not here

* **S3.** A remote chunk that has an erase record must be downloaded, written again and uploaded, and the old one deleted, with its old versions, and a sweep of the bucket needs a grace period. `ObjectStore.delete` waits for this. The count of deletions still pending belongs in `CleanReport` and `Stats`. Where the upload happens (at seal, as [`TODO.md`](../../TODO.md) item 5 says, or at freeze, which would save uploading a chunk that is soon replaced and deleted) is open. The local side is written so that the remote side plugs into `retire` and the rewrite.
* **Left out on purpose:** thaw, compression of cold chunks, merging cold chunks, a timer inside hosigraph, the other rules of freezing (the share of sequential reads, capacity pressure, free space), metrics and the capacity outlook (Phase 4), pruning horizons.
* **Not tested:** "the world changed between the read and the lock" in a rewrite or a freeze (it needs a second writer at an exact moment; the check reads right to the author, but has not been seen to bite); stamping of use under real clocks and many readers at once; `clean` called from two threads at once.
* **How many chunks a world may have:** below 10,000 nothing was slower than 0.35 s in a probe; at 100,000 a seal took 1.2 to 1.7 s and the first `history` 14 s.

## A backup of an open world

`backup h dir` writes `dir/events`. Then `openHosi` on `dir` gives the world as it was at one moment: every write acknowledged before that moment, and none after it.
The khana is not copied. That first open makes it from the events, so it takes as long as a rebuild.

**To restore:** copy `events/` into the directory of a world that is closed and has no `events/` or khana of its own.

* Reads and writes go on during the backup. Chunks never change, so they are copied first without the lock. Writes wait only while the chunks made meanwhile, the erase records, the manifest and the tail are copied.
* Every chunk file and erase record is checked against the manifest (size and SHA-256). A mismatch is `Corrupt`.
* The copy is made in `dir/events.partial`, synced and renamed. A `dir/events` that exists is whole. A failed call removes its partial; a process that died in the middle leaves it, to be removed by hand. A `dir` that already has either one is refused (`BadArgument`).
* **What `erase` took out and `clean` has not yet removed from the chunks is in the copy too.**

## Reading the past into a khana, newest first

A **backfill** builds a khana from the events, the newest first.
`backfillSince` reads them into **a new khana beside the world**, only for entities created in a given month or after, and says after every step what can be asked.
Use it to know "can I query yet?" before the whole khana is built, or to build only the recent part.

```haskell
import Hosigraph
import Hosigraph.Internal.Khana (khanaEntity, closeKhana)

(k, cov) <- backfillSince h "/path/to/a/new/directory" (2026, 10) $ \step khana -> do
  let c = bfCoverage step
  putStrLn (show (bfIndex step) ++ "/" ++ show (bfCount step) ++ " complete: " ++ show (cvComplete c) ++ " pending: " ++ show (cvPending c))
  khanaEntity khana someId >>= print          -- whatever is known about it so far
closeKhana k                                  -- here cvQueryable cov == True
```

Step 0 is the unsealed log. The next steps are the sealed groups (chunks whose seq ranges overlap), the newest group first. After each step the callback sees the khana as it is, and a `Coverage`.

**What a step puts in.** The rule is one line: *an older event never overrides a newer one*.

| What was read | What the khana holds |
|---|---|
| an update of an entity whose Create is not read yet | the update, as it is: the entity shows with the facts known so far |
| a Delete of a value whose Create is not read yet | nothing now; when the Create comes, it is kept out |
| a Create of a one-valued attribute that a newer event has settled | nothing: the newer one stays |
| a many-valued attribute | each value is settled by its own newest event, a Create or a Delete |

A fact that is put in is never taken out later. So at any step the khana holds a part of what the finished khana holds, and never something else. The tests check that reading newest first, in any step sizes, gives what folding oldest first gives (a property test), and cut each rule in turn to see a test fail.

**What `Coverage` says.** A chunk is made for the *creation* month of its entities, and an update or a delete goes to the chunks of that month (note 2 of [`design-notes.md`](../design/design-notes.md)).
So when every chunk of a month has been read, every entity created in that month is whole, and a question about those entities is answered as the finished khana would.

| Field | Meaning |
|---|---|
| `cvComplete` | the months that are whole |
| `cvPending` | the months with chunks still unread |
| `cvQueryable` | nothing is pending |

It is cautious: an entity of a pending month may already be whole, and the report does not say so. A question that follows a reference to an entity of another month may still meet a pointer to nothing. Entities created before the month you gave are not read at all: their chunks are never opened, and they are not in this khana.

**What it is not**

* It is not the khana that `getEntity` and `query` read. It carries neither the folded seq nor the schema mark, so an open never takes it for a whole khana.
* `dir` must not exist yet (`BadArgument` if it does). If a step fails (or the callback throws), the khana is closed and `dir` is removed.
* It holds the events lock for the whole reading, so **writes wait**, and the callback must not write to this `Hosi`. To let writes go on, and to make the result the world's khana, use [a live backfill](#a-live-backfill-writes-go-on-and-it-can-take-the-khanas-place).
* Erased ids are left out, as a rebuild leaves them out.

**Measured** on the sukhi cold copy (a copy of a real server's data: 527,971 events in 53 chunks, one month, since they were all written when the world was loaded; `dtlv` khana): 54 steps, **106.6 to 109 s** (in the same run the world's own khana took 111 s to build from the events). The Haskell process peaked at **about 131 MB** (the `dtlv` processes are not counted), and the khana it made held the same 527,971 facts as the world's own (the sets are equal). Almost all of the time is `dtlv` (one process for each transaction of 2,000 facts): the program's own CPU time was 2.8 s, and garbage collection 3.5 s. This world has no updates or deletes, so the run says what the reading costs, not how a half-built entity looks; the tests do that.

### A live backfill: writes go on, and it can take the khana's place

`startLiveBackfill` reads the same way (newest first, the same steps, the same rule), but **one step at a time, when you ask**, and holds the events lock for that step only.
Writes go on between steps, and each one that commits is folded into the backfill as well. When every step is read and nothing was left out, it can become the world's khana.

```haskell
lb <- startLiveBackfill h (2026, 1)                 -- the oldest month of the world: it can be swapped in at the end
let go = liveBackfillStep lb >>= \r -> case r of
      Nothing -> pure ()
      Just st -> do
        print (bfCoverage st)
        snapshotGetEntity (liveSnapshot lb) someId >>= print   -- what it holds now (writes included)
        go
go                                                    -- in a thread of its own, say; write as usual meanwhile
whole <- liveBackfillWhole lb
if whole then swapInBackfill lb else abandonLiveBackfill lb
```

**A write that comes meanwhile** is newer than everything the backfill has read and will read. So it is folded forward, the usual way (a Create of a one-valued attribute replaces, a Delete takes out), and it settles what it touches, as the newest word: an older event read later does not override it, and an older Create of a value it deleted is kept out.
So once a write has returned, and at every step, the backfill holds a part of what the world's khana holds *now* (never something else), and when every step is read, all of it (for the entities of its months).
A read of `liveSnapshot` takes no lock: one made while a write is committing may see the backfill as it was just before that write.
A property test checks this with writes between any two steps, against folding everything oldest first; a test on Datalevin checks it with writes and a `seal` between every two steps.

**What is read** is fixed when it starts, under the lock: the log as it is then, and the chunks of the manifest as it is then. What is written after (and sealed after) comes in through the writes. So the chunks it planned must stay where they are: while it is under way, `erase`, `clean` and `freeze` are refused (`BadArgument`, nothing touched); a `clean` or a `freeze` already halfway gives up at its commit point, as when the world changes under it. `seal`, `rebuildKhana`, `verify` and `backup` go on as usual.

**Swapping it in.** `swapInBackfill`, under the lock:

1. The backfill must be whole (`liveBackfillWhole`: every step read, and no event of an entity created before its month, in the past or written since). Otherwise `BadArgument`, and the backfill is left as it was.
2. It is stamped as a khana folded from the events is (the folded seq, the erase number, the schema mark).
3. Its number of facts is checked against the live khana's. If they differ (`Corrupt`), the backfill is let go of and the world's khana stays.
4. It is moved into the khana's place, and the old khana goes.

After that it is the khana: `getEntity`, `query` and writes use it, and an open takes it as it is.

**What it is not**

* **One at a time** for each `Hosi` (a second `startLiveBackfill` is `BadArgument`). If the handle is lost (a `startLiveBackfill` cancelled after the backfill had started), `abandonLiveBackfillOf h` lets go of it.
* **It does not outlive its `Hosi`.** Each run has a directory of its own, under `live-backfill/` in the world's directory (`backfillSince` refuses a directory there). Closing the `Hosi` lets it go, and the next open removes what is left, only if hosigraph made it (the directory holds a mark that says so). A `live-backfill/` without the mark is never touched, and `startLiveBackfill` is refused until it is moved away. It cannot be taken up again after a restart.
* One from a later month can be read to the end and asked, but **never swapped in**: the entities of the earlier months are not in it.
* If folding a write into it fails (its khana does not answer), the write is not failed (it committed). The backfill is marked broken, and its next step says so (`Corrupt`). `liveSnapshot` can still be read then, but it no longer follows the writes: let it go and start again.
* A batch kept after a lost reply (`UncertainWrite`) is folded into it only once the world's khana has settled it.
* `liveSnapshot` is closed when the backfill is swapped in or let go of: do not read it after.
