# Writing and reading

How to open a world, write facts, and read them back. It also covers ids, writing only if something still holds, and doing many things in one trip.

Read [Concepts](concepts.md) first.

[All documents](../README.md)

## Use it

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

`hcPrimaryKey` is required: without it, opening stops with `BadArgument`. `withHosi key dir schema` is a shorter way to open, but it uses `defaultConfig`, which wants `datalevin-standalone.jar` in the place where you run, and `java`.

| Call | What it does |
|---|---|
| `write` | Create and Delete operations in one call. **All of them go in, or none.** |
| `writeIf` | `write`, but only if some facts of **now** are still true. The check and the write happen under one lock. See "Writing only if". |
| `writeMany` | Many independent batches with one append, one fsync, and one khana transaction; dependent batches run one after another under the same lock. |
| `getEntity`, `query`, `queryCells` | Read **now**. |
| `getEntities`, `queryMany`, `queryCellsMany` | Read **now**, many questions at once. |
| `highest` | The *n* facts of one attribute with the largest values, from the end of its index; a page after a page. See "Order and cut". |
| `highestIn` | `highest` for the facts of some keys only (the newest notes of the people one follows), merged from a tuple `(key, order)`. See "`highestIn`". |
| `history`, `historyTrace` | Read **the past**: every event of one ID, from the chunks and the tail log. `historyTrace` also shows which chunks it skipped (by the zone map, and by the filter) and what each probe answered. |
| `seal` | Turn the tail log into chunks. `HosiConfig` can also seal by itself, by size or by age. |
| `verify` | Check the manifest signature, the chunk hashes, the footers, and the MPHF lookup of every ID. It also checks that **the khana equals a khana built again from the events** (a second khana is made in a temporary directory beside the first, and the two are compared 10,000 facts at a time). An empty list means all good. It takes about as long as a rebuild, and then some; see Measurements. |
| `rebuildKhana` | Throw the khana away and fold the events again. |
| `backup` | Copy the events of the open world into another directory. See "A backup of an open world". |
| `erase` | Make entities gone, from the events and from "now": some ids, a range of ids, a span of creation time, or what an account owns. See "Erase, clean and freeze". |
| `clean` | Let what `erase` took out go from the disk: write the chunks again without it, and make the khana a new file. |
| `freeze` | Put a month that nobody has read or written for a while into one cold chunk. Does nothing unless `hcColdAfterMs` is set. |

You can also use `Hosigraph.Internal.Events` alone, without a khana. The tests cover this. Which of its names are promised: see "What 0.3 promises".

## Host ids and UUIDs

Which id an entity has for the host, and the value that is a UUID.

### Host ids: the primary key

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

In 0.3 the default `Hosigraph` API is host-id-only. `Id` is the host value (a string or UUID, according to the configured primary key), never hosigraph's internal numeric entity id.

* **Configure one shared id attribute:** `hcPrimaryKey = Just (PrimaryKey attr type)`, where the type is `TString` or `TUuid`. `openHosi` adds that attribute as a unique value when it is not declared.
* **A new entity carries its public id in the same batch.** The host chooses every value; hosigraph never makes one. Primary ids cannot be changed or deleted.
* **References are tagged when they appear as ordinary values.** A value read back is `VRef (Resolved id)`, or `VRef Unresolved` when the target cannot be named (usually erased). Write references use `RefTo`.
* **Queries need result columns.** `RAttr` converts a column by its attribute schema, `REntity` converts an entity column, `RRaw` leaves it alone, and `RPull` converts pull trees recursively. In query text, an entity literal is `[:hosi/ref id]`; a bare long is an ordinary long.
* **The internal number is still available, but not preferred.** The numeric-id API moved to `Hosigraph.Internal.Raw` for migration, diagnostics and recovery. It has no normal stability promise. `Hosigraph.Migration` and the `migrationStatus` / `migrateMissingPrimaryIds` / `migrateMissingPrimaryIdsProvided` helpers wrap the ordinary pre-0.3 migration path.
* **Conversion caches are bounded.** Positive forward and reverse primary-id resolutions are cached in memory; `hcPrimaryIdCacheEntries` defaults to 100,000 entries, `Nothing` is unbounded, and `Just 0` disables caching. When a cache is full, the entry used longest ago goes. A cache miss is resolved again, so eviction never changes answers.
* **The events do not change.** They still contain numeric internal ids, so 0.1/0.2 event files remain readable; the API conversion happens at the boundary and is cached/batched.

### UUIDs: `TUuid`

```haskell
schema = M.fromList [ ("doc/uuid", identity (attr TUuid)) ]
write h [ Create (NewEntity 1) "doc/public-id" (Lit (VStr "d1"))
        , Create (NewEntity 1) "doc/uuid" (Lit (VUuid 0x01a21aecc46b7226 0xb63c5ab791b7584a)) ]
-- [:find ?e :where [?e :doc/uuid #uuid "01a21aec-c46b-7226-b63c-5ab791b7584a"]]
```

A UUID is a value, `VUuid` (128 bits, the high half first), and `TUuid` is the type of an attribute that holds one (Datalevin's `:db.type/uuid`).
Values sort as their bytes do, so UUIDv7 values sort by time. hosigraph does not make UUIDs: the host does. The internal id stays the 64-bit integer.

* **A `TUuid` attribute takes a UUID and nothing else**, and a UUID goes into no other typed attribute (an attribute with no type takes it). A batch that breaks this is a
  `WriteRejected` before anything is logged, for `Create` and for `Delete`; in `writeMany` only that batch. A condition of `writeIf` with a value of the wrong kind is a `BadArgument`.
  The check is hosigraph's own because the khana's is not enough: with Datalevin 1.2.10 (JVM), one retraction of a string from a uuid attribute made every later write fail
  until the database was opened again.
* **A query says that it means a UUID:** `#uuid "..."` in its text, or `InScalar (VUuid ..)` as an input. A string is not read as one there; the query fails or finds nothing.
* **Text:** `uuidText` and `parseUuid` (`Takka.Types`). Read in either case, written in lower case.
* **Through the C door:** `#uuid "..."` in EDN; `{"type":"uuid","value":"..."}` in JSON, where a plain string is also read as one for an attribute that `open` declared as `uuid`. In Elixir, `{:uuid, "..."}`.
* **The files:** a world that holds a UUID cannot be opened by 0.2 or older (see "The files" below). A world without one is byte for byte what it was.

## Writing only if

Read-then-write has a hole: between your read and your write another writer can go in, and your write is made
from a "now" that is no longer there (two people press "like" at once, and one like is lost). `writeIf` closes it.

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

* The conditions are checked with the events lock held, against "now" in the khana (one read, however many
  entities are named), and the batch is written under the same lock. No other writer can come between the check and the write.
* `Right report`: the conditions held and the batch went in, as `write` does.
* `Left conds`: these conditions did not hold (in the order given). **Nothing was written, and no seq was used.**
  Retrying is yours: read again, and call again. hosigraph does not loop for you, because only you know what to do with what you read.
* Which one for which job: `Holds` is compare-and-set (a counter, a status that moves from A to B); `Lacks` is "if I have
  not done this yet" (a value in a many-attribute); `Unset` is "set it up once". "Create it if it is not there" needs none of them
  for a new entity: hosigraph gives the ids, and a `unique` attribute in the schema already refuses a second one.
* Bad input is an exception, as in `write`: an empty batch, or a condition whose public id does not resolve is `BadArgument`.
  If a condition fails and the batch is also bad, you hear about the condition first.
* There is no `NewEntity` in a condition: a new entity has no state to ask about.
* `writeMany` has no conditions: a later batch may depend on what an earlier one did.
* The check reads the same "now" that `getEntity` reads, so what you read and what the check sees can only differ
  if somebody wrote in between. That is what `Holds` is for.
* With `dtlv exec` (removed), a read made at the very moment another call writes could fail to open the
  database. The lock only orders the writers; it does not stop an outside read. (The JVM backend was not tried for this.)
  `KhanaDtlvRepl` asks its one process one thing at a time, so two calls of hosigraph do not meet in two processes; the tests of `writeIf` run on it and pass.

Through the C door it is the same call: `write` takes an optional `:when`, a vector of `[:holds id attr v]`,
`[:lacks id attr v]` and `[:unset id attr]`. When one does not hold the answer is the error kind `:conflict`
(status `HOSI_ERR_APP`), and its message is the failed conditions as EDN text. From Elixir: `Hosi.write(db, ops, when: [...])`
(then `{:error, {:app, :conflict, message}}`).

## Faster with groups

Every call to a Datalevin khana is a round trip. To save them, ask and write in groups.

```haskell
es <- getEntities h [a, b, c]                                  -- [Map attribute [values]], in the order you ask
rs <- queryMany h [(q1, []), (q2, [InScalar (VInt 70)])]       -- [rows], in the order you ask
cs <- queryCellsMany h [(pullQ, []), (q1, [])]                 -- pull is also accepted

rs <- writeMany h [ batch1, batch2, batch3 ]                   -- [Either HosiError WriteReport], in order
```

**Reading in groups**

* All answers come from **the same moment**. No other write comes between them.
* If one question fails, the whole call fails and returns nothing. hosigraph refuses a bad query (and `InRules`) **before it sends anything**.
* `dtlv` starts one process, however many questions you ask. A list of 3000 IDs travels as data, so the JVM does not refuse to compile it.

**Writing in groups**

* `writeMany` gives the same result as one `write` for each batch. The batches stay separate: each one has its own `NewEntity` names and its own IDs.
* A bad batch (empty, or the reserved ID 1) becomes `Left (BadArgument …)` in its place. The others go in.
* If the khana refuses the whole lot, hosigraph cuts all batches from the log and writes them one by one, as `write` does.
  The good ones go in. Only the refused ones become `Left (WriteRejected …)`. The seq numbers of a refused batch are freed for the next one.
* A seal that falls due happens once, after the last batch. Only that report has `wrSealed`.
* If the system stops in the middle, the log keeps the first batches or none, **never half of a batch.**
* There is no automatic grouping of `write` calls from many threads. That needs a use case with many writers.

hosigraph also groups work inside: when it opens, it folds all unfolded batches of the tail log in **one** transaction,
and it reads `foldedSeq` once. A catch-up of 5 batches starts 3 `dtlv` processes, not 8.
