# Choose a read path

There are several ways to read from hosigraph. This page helps you pick one.

* **Now** (what is true at this moment) comes from the **khana**, the database built from the events.
* **The past** comes from the events themselves (`history`).

New to these words? Read [Concepts](guide/concepts.md) first.

| What you need | Haskell | Elixir |
| --- | --- | --- |
| Entities whose IDs you know | `getEntities` with public IDs (`getEntitiesByPrimaryId` in `Hosigraph.Internal.Raw` for numeric ones and migration) | `Hosi.get_entities` with IDs or `[:lookup, attr, value]` references |
| A join, filter, aggregation, or custom projection | `query` or `queryCells` for pull results | `Hosi.query` or `Hosi.query_cells` for pull results |
| The largest values of an attribute, a page at a time | `indexPage` with `ByAttribute` | `Hosi.index_page` with `{:attribute, attr}` |
| The largest values across a set of keys | `indexPage` with `ByKeys` | `Hosi.index_page` with `{:keys, tuple_attr, keys}` |
| The events that changed an entity | `history` | `Hosi.history` |

## Page an index

**Paging** means reading a long, ordered list a little at a time. A **cursor** is the bookmark for the next page.

1. Declare the time attribute, `note/at`, as a long. That is enough for a timeline of everything.
2. For the timeline of chosen authors, also declare `note/by` (a typed author key).
3. Also declare `note/by+at` as `tuple ["note/by", "note/at"]`, a pair made from the two. hosigraph updates it when either part changes.
4. Do not make the tuple unique: one author may write two notes at the same time.

```haskell
wholeSite <- indexPage h (ByAttribute "note/at") Nothing 20

let source = ByKeys "note/by+at" (map VStr followedNames)
page <- indexPage h source Nothing 20
notes <- getEntities h (map entryId (pageEntries page))
case pageNext page of
  Nothing     -> pure ()
  Just cursor -> do
    next <- indexPage h source (Just cursor) 20
    -- Use pageEntries next the same way.
    print (map entryId (pageEntries next))
```

```elixir
source = {:keys, :"note/by+at", followed_names}
{:ok, %{entries: page, next: cursor}} = Hosi.index_page(db, source, 20)
{:ok, notes} = Hosi.get_entities(db, Enum.map(page, & &1.id))

if cursor do
  Hosi.index_page(db, source, 20, after: cursor)
end
```

**Through the C interface (EDN):** use `:index-page` with `:source [:attribute :note/at]` or `:source [:keys :note/by+at ["alice" "bob"]]`, and a positive `:limit`. The reply has `:entries` and `:next`. Pass a non-nil `:next` as `:after`, with the same source. Each entry has `:val` and `:id`, and for the keyed source also `:key`.

**How pages behave**

* Entries are facts, so a many-valued attribute can return an entity more than once.
* Results are in descending order of value, then id.
* A cursor is exclusive (it does not repeat its own entry). So it can resume inside a group of equal timestamps without losing any.
* To know whether there is a next page, one extra fact is checked. `Nothing` or `nil` means no more facts matched on that read, even if the last page was full.
* Later pages, and separate entity reads, can see writes made in between.

## Automatic index paths for Datalog

You can also write the first page as a Datalog query. When the query has exactly one of these two forms, hosigraph reads the existing index directly, which is fast:

```clojure
;; One typed long attribute: one reverse AVE seek.
[:find ?e ?at
 :where [?e :note/at ?at]
 :order-by [?at :desc ?e :desc]
 :limit 20]

;; Collection of authors: merge their ranges in :note/by+at if the schema
;; declares that tuple with [:note/by :note/at] as its components.
[:find ?e ?at
 :in $ [?author ...]
 :where [?e :note/by ?author]
        [?e :note/at ?at]
 :order-by [?at :desc ?e :desc]
 :limit 20]
```

For the second form, pass the keys as `InColl` in Haskell, or `[:coll, keys]` as the one input in Elixir.

**Conditions**

* The time attribute must be a declared long.
* For the keyed form, both component attributes must hold one value each (cardinality one), and the key must be a typed string, long, or ref.
* The literal limit is 1–1,024. The keyed form takes at most 1,024 keys.

Both forms return `[entity, time]` in Datalog result order, with entity ids descending at equal timestamps.

**What is recognized.** The vector forms as written; variable names and whitespace may differ. The global form may spell out `:in $`. The two patterns of the keyed form can be in either order.
**Anything else goes to Datalevin:** predicates, joins, other columns or directions, offsets (even zero), map queries, comments, and other variations. A keyed query also goes to Datalevin if there is no matching tuple. The same choice applies to single queries and batches.

Use `indexPage` when you want a cursor you can reuse.

## How the paths fit together

| Path | How it works | Use it for |
|---|---|---|
| **Entity lookup** | uses the entity id index to fetch facts. A unique public key can first be resolved through Datalevin's attribute and value index | ids you already have |
| **Datalog** | uses the direct index paths above when it can, and Datalevin's query planner otherwise | conditions such as visibility, tags or relationships. A limit alone does not promise a short index read |
| **Ordered pages** | uses the `highest` and `highestIn` scans: one attribute is a reverse seek; a tuple is a reverse seek per chosen key, merged in order. Both call Datalevin's public index API, and the page layer adds one shared entry and cursor shape | timelines |
| **History** | reads events by entity; it does not ask the khana for old values | the past |

The direct scans trade flexibility for predictable cost. A keyed page does one starting seek for each distinct key, even for keys with no matches, and moves only the runs that give results. Large groups of equal values can need extra work when resuming from a cursor.
