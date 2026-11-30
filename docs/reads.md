<!-- coderabbit-ai-generated:v1 -->

# Choose a read path

| What you need | Haskell | Elixir |
| --- | --- | --- |
| Entities whose IDs you know | `getEntities` for internal IDs, `getEntitiesByPrimaryId` for configured public IDs | `Hosi.get_entities` with IDs or `[:lookup, attr, value]` references |
| A join, filter, aggregation, or custom projection | `query` or `queryCells` for pull results | `Hosi.query` or `Hosi.query_cells` for pull results |
| The largest values of an attribute, a page at a time | `indexPage` with `ByAttribute` | `Hosi.index_page` with `{:attribute, attr}` |
| The largest values across a set of keys | `indexPage` with `ByKeys` | `Hosi.index_page` with `{:keys, tuple_attr, keys}` |
| The events that changed an entity | `history` | `Hosi.history` |

## Page an index

For a global timeline, declare `note/at` as a long. For the timeline of selected authors, also declare `note/by` (a typed author key) and derive `note/by+at` as `tuple ["note/by", "note/at"]`. Hosigraph updates the tuple when either part changes. Keep the tuple non-unique to allow notes from the same author at the same time.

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

For EDN requests use `:index-page` with `:source [:attribute :note/at]` or `:source [:keys :note/by+at ["alice" "bob"]]` and a positive `:limit`. The reply contains `:entries` and `:next`; pass a non-nil `:next` as `:after` with the same source. Each entry has `:val` and `:id`, plus `:key` for the keyed source.

Entries are facts, so a many-valued attribute can return an entity more than once. Results are in descending order of value, then ID. A cursor is exclusive, so it resumes within a group of equal timestamps without losing ties. The operation checks one extra fact for a next page: `Nothing` or `nil` means no more facts matched on that read, even if the last page was full. Later pages and separate entity reads can see intervening writes.

<!-- coderabbit-ai-generated:v1 -->

<!-- coderabbit-ai-generated-section:v1:0a7dc079911b02335ee0c7bd66f7d529f6c1e5066e83d0272fbc9e6d599716c3 -->

## Automatic index paths for Datalog

You can also write the first page as a Datalog relation. Hosigraph recognizes these whole vector forms and reads the existing index directly:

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

Use `InColl` in Haskell or `[:coll, keys]` as the one input in Elixir. The time attribute must be a declared long. For the keyed form, both component attributes must be cardinality one and the key must be a typed string, long, or ref. The literal limit is 1–1,024; the keyed form takes at most 1,024 supplied keys. Both forms return `[entity, time]` in Datalog result order, including descending entity IDs at equal timestamps.

The matcher recognizes these vector forms as written, with variable names and whitespace allowed to vary. The global form may spell out `:in $`; the two keyed patterns can appear in either order. Predicates, joins, other projections or directions, offsets (including zero), map queries, comments, and other variations go through Datalevin. A keyed query also falls back if there is no matching tuple. The same choice applies to single queries and batches. Use `indexPage` when you want a reusable continuation cursor.

## How the paths fit together

<!-- /coderabbit-ai-generated:v1 -->

- **Entity lookup** uses the entity ID index to fetch facts. Unique public keys can first be resolved through Datalevin's attribute and value index.
- **Datalog** uses the direct index paths above when eligible and Datalevin's query planner otherwise. Use it for conditions such as visibility, tags or relationships. A limit alone does not promise a short index read.
- **Ordered pages** use the existing `highest` and `highestIn` scans. A single attribute uses a reverse seek; a tuple uses a reverse seek per selected key and merges the heads in order. Both call Datalevin's public index API. The page layer adds one shared entry and cursor shape.
- **History** reads events by entity. It does not need to ask the khana for the previous values.

The direct scans trade flexibility for predictable access. A keyed page does one starting seek per distinct key, even for keys with no matches, and advances only the runs that supply results. Large groups of equal values can require additional work when resuming from a cursor.
