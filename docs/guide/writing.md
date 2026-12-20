# Writing and reading

This page shows how to open a world, write facts, and read them back.
It also covers ids, writing only if something still holds, and doing many things in one trip.

Read [Concepts](concepts.md) first. A **world** is one directory that holds the events and the khana.

[All documents](../README.md)

## Use it

The steps are: choose a configuration, open a world, write, read, close.

```haskell
{-# LANGUAGE OverloadedStrings #-}
import Control.Exception (bracket)
import Hosigraph
import qualified Data.Map as M

-- Give the real jar. See "Where 'now' lives" for `dtlv`.
cfg :: HosiConfig
cfg = defaultConfig
  { hcKhanaBackend = KhanaDatalevinJvm "java" "/path/to/datalevin-1.2.10-standalone.jar"
  , hcPrimaryKey = Just (PrimaryKey "person/public-id" TString) }

main :: IO ()
main = bracket (openHosiWith cfg "/tmp/hosi" schema) closeHosi $ \h -> do
  r <- write h [ Create (NewEntity 1) "person/public-id" (Lit (VStr "u_frege"))
               , Create (NewEntity 1) "person/name"      (Lit (VStr "Frege"))
               , Create (NewEntity 1) "person/age"      (Lit (VInt 70)) ]
  let frege = wrTemps r M.! 1
  getEntity h frege >>= print
  query h "[:find ?n :where [?e :person/name ?n]]" [] [RAttr "person/name"] >>= print
  _ <- seal h
  history h frege >>= mapM_ print
  where schema = M.fromList [("person/name", attr TString), ("person/age", attr TLong)]
```

* `NewEntity 1` means "a new entity, which I call 1 inside this batch". The report's `wrTemps` gives you its id.
* `hcPrimaryKey` is **required**. Without it, opening stops with `BadArgument`.
* This example uses Datalevin. To use the Rust khana instead, set `hcKhanaBackend = khanaRust`. See [where "now" lives](khana.md).
* `withHosi key dir schema` is a shorter way to open. It uses `defaultConfig`, which wants `datalevin-standalone.jar` in the place where you run, and `java`.

### The calls

**Writing**

| Call | What it does |
|---|---|
| `write` | Create and Delete operations in one call. **All of them go in, or none.** |
| `writeIf` | `write`, but only if some facts of **now** are still true. The check and the write happen under one lock. See [Writing only if](#writing-only-if). |
| `writeMany` | Many independent batches with one append, one fsync, and one khana transaction. Batches that depend on each other run one after another under the same lock. |

**Reading**

| Call | What it does |
|---|---|
| `getEntity`, `query`, `queryCells` | Read **now**. |
| `getEntities`, `queryMany`, `queryCellsMany` | Read **now**, many questions at once. |
| `highest` | The *n* facts of one attribute with the largest values, from the end of its index; a page after a page. See [Order and cut](queries.md#order-and-cut-tuples-and-words). |
| `highestIn` | `highest` for the facts of some keys only (the newest notes of the people one follows), merged from a tuple `(key, order)`. See [`highestIn`](queries.md#highestin-the-newest-n-of-some-keys). |
| `history`, `historyTrace` | Read **the past**: every event of one id, from the chunks and the tail log. `historyTrace` also shows which chunks it skipped (by the zone map, and by the filter) and what each probe answered. |

**Keeping the world**

| Call | What it does |
|---|---|
| `seal` | Turn the tail log into chunks. `HosiConfig` can also make it seal by itself, by size or by age. |
| `verify` | Check the manifest signature, the chunk hashes, the footers, and the MPHF lookup of every id. It also checks that **the khana equals a khana built again from the events** (a second khana is made in a temporary directory beside the first, and the two are compared 10,000 facts at a time). An empty list means all good. It takes about as long as a rebuild, and then some; see [Measurements](measurements.md). |
| `rebuildKhana` | Throw the khana away and fold the events again. |
| `backup` | Copy the events of the open world into another directory. See [A backup of an open world](maintenance.md#a-backup-of-an-open-world). |
| `erase` | Make entities gone, from the events and from "now": some ids, a range of ids, a span of creation time, or what an account owns. See [Erase, clean and freeze](maintenance.md#erase-clean-and-freeze). |
| `clean` | Let what `erase` took out go from the disk: write the chunks again without it, and make the khana a new file. |
| `freeze` | Put a month that nobody has read or written for a while into one cold chunk. Does nothing unless `hcColdAfterMs` is set. |

Words used in these tables ([manifest, chunk, MPHF, zone map](internals.md#how-the-files-are-laid-out)) are about files on disk. You do not need them to use hosigraph.

You can also use `Hosigraph.Internal.Events` alone, without a khana. The tests cover this. Which of its names are promised: see [What 0.3 promises](reference.md#what-03-promises).

## Host ids and UUIDs

This section is about two things: the id **your program** uses for an entity, and UUID values.

### Host ids: the primary key

Your program is the **host**. It chooses the id of every entity. You tell hosigraph which attribute holds it: the **primary key**.

```haskell
schema = M.fromList
  [ ("user/name", attr TString)
  , ("post/by",   ref) ]

cfg = defaultConfig { hcPrimaryKey = Just (PrimaryKey "app/id" TString) }

r <- write h
  [ Create (NewEntity 1) "app/id"    (Lit (VStr "u_frege"))
  , Create (NewEntity 1) "user/name" (Lit (VStr "Frege"))
  , Create (NewEntity 2) "app/id"    (Lit (VStr "p_001"))
  , Create (NewEntity 2) "post/by"   (RefTo (NewEntity 1)) ]

write h [ Create (Entity (wrTemps r M.! 1)) "user/name" (Lit (VStr "Gottlob Frege")) ]
```

In 0.3 the `Hosigraph` module speaks **public ids** only. A public id is your value (a string or a UUID, as the primary key says). It is never hosigraph's internal number.

**Rules**

1. Choose one attribute for all ids: `hcPrimaryKey = Just (PrimaryKey attr type)`, where the type is `TString` or `TUuid`. `openHosi` adds that attribute as a unique value when you did not declare it.
2. A new entity carries its public id in the same batch. hosigraph never makes one.
3. A primary id cannot be changed or deleted.

**References.** A value that points at another entity is a reference.

* When you write one, use `RefTo`.
* When you read one back, it is `VRef (Resolved id)`, or `VRef Unresolved` when the target cannot be named (usually because it was erased).

**Query results** need you to say what each column is, so that ids can be converted:

| Column spec | Effect |
|---|---|
| `RAttr` | converts a column by its attribute's schema |
| `REntity` | converts an entity column |
| `RRaw` | leaves it alone |
| `RPull` | converts pull trees, all the way down |

In query text, an entity literal is `[:hosi/ref id]`. A bare long is an ordinary long.

**The internal number** still exists, but you should not need it. The numeric-id API moved to `Hosigraph.Internal.Raw`, for migration, diagnostics and recovery. It has no normal stability promise. `Hosigraph.Migration` and the `migrationStatus` / `migrateMissingPrimaryIds` / `migrateMissingPrimaryIdsProvided` helpers cover the ordinary move from before 0.3.

**Caching.** Both directions (public to internal, and back) are cached in memory. `hcPrimaryIdCacheEntries` is 100,000 entries by default; `Nothing` is unbounded; `Just 0` turns caching off. When a cache is full, the entry used longest ago goes. A miss is looked up again, so dropping entries never changes an answer.

**The events did not change.** They still hold internal numeric ids, so 0.1 and 0.2 event files are still readable. The conversion happens at the API, and is cached and batched.

### UUIDs: `TUuid`

```haskell
schema = M.fromList [ ("doc/uuid", identity (attr TUuid)) ]
write h [ Create (NewEntity 1) "doc/public-id" (Lit (VStr "d1"))
        , Create (NewEntity 1) "doc/uuid" (Lit (VUuid 0x01a21aecc46b7226 0xb63c5ab791b7584a)) ]
-- [:find ?e :where [?e :doc/uuid #uuid "01a21aec-c46b-7226-b63c-5ab791b7584a"]]
```

* `VUuid` is the value: 128 bits, the high half first.
* `TUuid` is the attribute type (Datalevin's `:db.type/uuid`).
* Values sort as their bytes do, so UUIDv7 values sort by time.
* The host makes UUIDs; hosigraph does not. The internal id stays a 64-bit integer.

**What is checked**

* A `TUuid` attribute takes a UUID and nothing else. A UUID goes into no other typed attribute (an attribute with no type takes it).
* A batch that breaks this is a `WriteRejected` before anything is logged, for `Create` and for `Delete`. In `writeMany`, only that batch is refused.
* A `writeIf` condition with a value of the wrong kind is a `BadArgument`.
* hosigraph checks this itself, because the khana's check is not enough: with Datalevin 1.2.10 (JVM), one retraction of a string from a uuid attribute made every later write fail until the database was opened again.

**Writing a UUID in other places**

| Where | Form |
|---|---|
| query text | `#uuid "..."`. A plain string is not read as a UUID there: the query fails or finds nothing. |
| query input | `InScalar (VUuid ..)` |
| Haskell text | `uuidText` and `parseUuid` (`Takka.Types`): reads either case, writes lower case |
| C interface, EDN | `#uuid "..."` |
| C interface, JSON | `{"type":"uuid","value":"..."}`. A plain string is also read as one for an attribute that `open` declared as `uuid`. |
| Elixir | `{:uuid, "..."}` |

**Warning:** a world that holds a UUID cannot be opened by 0.2 or older (see [the files](reference.md#the-files)). A world without one is byte for byte what it was.

## Writing only if

**The problem.** You read a value, decide something, then write. Another writer can go in between. Two people press "like" at once, and one like is lost.

**The answer** is `writeIf`: it writes only if what you read is still true.

```haskell
data Cond = Holds Id Keyword Value   -- this entity has this value for this attribute, now
          | Lacks Id Keyword Value   -- ...does not have it
          | Unset Id Keyword         -- ...has no value at all for this attribute

writeIf :: Hosi -> [Cond] -> [Op] -> IO (Either [Cond] WriteReport)

-- "add one to the likes", and read again if somebody was first
bump h post = do
  [m] <- getEntities h [post]
  let n = case M.lookup "post/likes" m of Just [VInt k] -> k; _ -> 0
  r <- writeIf h [Holds post "post/likes" (VInt n)] [Create (Entity post) "post/likes" (Lit (VInt (n + 1)))]
  either (const (bump h post)) (const (pure ())) r
```

**Which condition to use**

| Condition | Use it for |
|---|---|
| `Holds` | compare-and-set: a counter, a status that moves from A to B |
| `Lacks` | "if I have not done this yet" (a value in a many-valued attribute) |
| `Unset` | "set it up once" |

"Create it if it is not there" needs none of them for a new entity: a `unique` attribute in the schema already refuses a second one.

**What you get back**

* `Right report`: the conditions held, and the batch went in, as with `write`.
* `Left conds`: these conditions did not hold (in the order you gave). **Nothing was written, and no seq was used.** (A **seq** is the number each event gets, in order.)

hosigraph does not retry for you. Only you know what to do with what you read: read again, and call again.

**Details**

* The check and the write happen with the events lock held. The check reads "now" from the khana (one read, however many entities are named). No other writer can come between.
* The check reads the same "now" that `getEntity` reads. So your read and the check can only differ if somebody wrote in between, and that is what `Holds` is for.
* Bad input is an exception, as in `write`: an empty batch, or a condition whose public id does not resolve, is `BadArgument`. If a condition fails **and** the batch is also bad, you hear about the condition first.
* A condition cannot name a `NewEntity`: a new entity has no state to ask about.
* `writeMany` has no conditions: a later batch may depend on what an earlier one did.
* With `dtlv exec` (removed), a read made at the very moment another call was writing could fail to open the database. The lock only orders writers; it does not stop an outside read. (The JVM backend was not tried for this.) `KhanaDtlvRepl` asks its one process one thing at a time, so two calls of hosigraph do not meet in two processes; the tests of `writeIf` run on it and pass.

**From other languages**

* **C interface:** the same call. `write` takes an optional `:when`, a vector of `[:holds id attr v]`, `[:lacks id attr v]` and `[:unset id attr]`. When one does not hold, the answer is the error kind `:conflict` (status `HOSI_ERR_APP`), and its message is the failed conditions as EDN text.
* **Elixir:** `Hosi.write(db, ops, when: [...])`, which then returns `{:error, {:app, :conflict, message}}`.

## Faster with groups

Every call to a Datalevin khana is a round trip to another process. To save time, ask and write in groups.

```haskell
es <- getEntities h [a, b, c]                                  -- [Map attribute [values]], in the order you ask
rs <- queryMany h [(q1, []), (q2, [InScalar (VInt 70)])]       -- [rows], in the order you ask
cs <- queryCellsMany h [(pullQ, []), (q1, [])]                 -- pull is also accepted

rs <- writeMany h [ batch1, batch2, batch3 ]                   -- [Either HosiError WriteReport], in order
```

**Reading in groups**

* All answers come from **the same moment**. No write comes between them.
* If one question fails, the whole call fails and returns nothing. hosigraph refuses a bad query (and `InRules`) **before it sends anything**.
* `dtlv` starts one process, however many questions you ask. A list of 3000 ids travels as data, so the JVM does not refuse to compile it.

**Writing in groups**

* `writeMany` gives the same result as one `write` for each batch. The batches stay separate: each has its own `NewEntity` names and its own ids.
* A bad batch (empty, or the reserved id 1) becomes `Left (BadArgument …)` in its place. The others go in.
* If the khana refuses the whole lot, hosigraph cuts all the batches from the log and writes them one by one, as `write` does. The good ones go in. Only the refused ones become `Left (WriteRejected …)`. The seq numbers of a refused batch are freed for the next one.
* A seal that falls due happens once, after the last batch. Only that report has `wrSealed`.
* If the system stops in the middle, the log keeps the first batches or none, **never half of a batch.**
* hosigraph does not group `write` calls from many threads by itself. That needs a use case with many writers.

hosigraph also groups work inside: when it opens, it folds all unfolded batches of the tail log in **one** transaction, and reads `foldedSeq` once. A catch-up of 5 batches starts 3 `dtlv` processes, not 8.
