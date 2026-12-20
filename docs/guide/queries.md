# Order, pages, tuples and words

This page shows how to get results in order, page through a timeline, keep a pair unique, and search text.

All of these ask about **now**. They are the khana's work, and none of them is written into the events.
New to Datalog? See [the words you will meet](concepts.md#words-you-will-meet).

[All documents](../README.md)

## Order and cut, tuples, and words

A timeline, a "does this pair exist" check, and a search box need these.

| You want | Use |
|---|---|
| a query's rows in order, or only some of them | [`:order-by`, `:limit`, `:offset`](#order-by-limit-offset) |
| the newest *n* of one attribute, without sorting everything | [`highest`](#highest-the-newest-n-without-sorting-all-of-them) |
| the newest *n* of some people's notes | [`highestIn`](#highestin-the-newest-n-of-some-keys) |
| a pair that can exist only once | [`tuple`](#tuples-tuple) |
| to search text | [`fulltext`](#words-fulltext) |

For ordered pages with a continuation cursor (a bookmark for the next page), see [`indexPage` and the other read paths](../reads.md).

### `:order-by`, `:limit`, `:offset`

```haskell
query h "[:find ?n ?a :where [?e :person/name ?n] [?e :person/age ?a] :order-by [?a :desc ?n] :limit 20 :offset 40]" [] [RAttr "person/name", RAttr "person/age"]
```

These are Datalevin's. They work only for a **relation** find, the kind that returns rows (`:find ?n ?a`).
With `:find ?x .` or `:find [?x ...]`, Datalevin 1.2.10 answers the whole set, in no order, and says nothing. So hosigraph refuses those forms before they are asked (`parse-error` at the C interface). Ask for the rows and take the column you want.

**How to write them**

* Vector form: `:order-by [?a :desc ?n]` is a variable and then `:asc` (the default) or `:desc`.
* Map form: a vector of pairs, `{:order-by [[?a :desc] [?n]]}`. A flat `[?a :desc]` there is refused, because Datalevin would read it as ascending.
* `:limit` is 1 or more. (In Datalevin, 0 is an error and a negative number means no limit at all, so hosigraph refuses both.)
* `:offset` is 0 or more.
* Either may be a scalar of `:in`: `:in $ ?k ... :limit ?k`.
* Rows come back in the order you asked. Without `:order-by`, the order is not promised.

**`:limit` alone does not make a short read.** An ordinary ordered plan still looks at every matching row, even when it keeps only a few. Datalevin can use a shorter ordered index (AVE) scan for some query shapes, such as descending order on a typed attribute with an upper bound. Use [Datalevin's `explain`](https://cljdoc.org/d/datalevin/datalevin/1.2.10/api/datalevin.core#explain) to see what it chose.

Measured on 200,000 notes (JVM, one machine, medians of 20 runs with the input changed each time, since Datalevin keeps answers):

| query | time |
|---|---|
| all rows | 64 ms |
| `:order-by [?ts :desc] :limit 20` | 94 ms (more: it sorts) |
| the same, inside a window of the newest 50,000 | 21 ms |
| for one author's 400 notes | 1.5 ms |

So **narrow first** (a window of ids or time, or one author), and order and cut after.
For "the newest *n*" of a whole attribute there is a call that does not sort: `highest`.

### `highest`: the newest *n*, without sorting all of them

(`highest` and `highestIn` are still **experimental** in 0.3: see [the names](reference.md#the-names).)

```haskell
page1 <- highest h "note/at" Nothing 20                                          -- [Datom id "note/at" value], the largest value first
page2 <- highest h "note/at" (Just (dV (last page1), dE (last page1))) 20        -- the 20 after the last one
notes <- getEntities h (map dE page1)                                            -- what they hold, from the same khana
```

A **datom** is one fact as the khana holds it: id, attribute, value.
`highest` walks one attribute's index from its high end and stops after *n* facts (Datalevin's `rseek-datoms` with a count). So its cost does not grow with the number of facts.

On 200,000 notes (Datalevin in the JVM, medians of 20 runs with the count or the start changed each time):

| what | 200,000 notes | 20,000 notes |
|---|---|---|
| `highest`, the first 20 | 0.05 ms | 0.15 ms |
| `highest`, 20 from the middle | 0.04 ms | 0.11 ms |
| the query `:order-by [?ts :desc ?e :desc] :limit 20` | 92 ms | 9 ms |

Add the trip to the khana: a fraction of a millisecond with the JVM, a process start with the native `dtlv`.

**The order.** The largest value first. Among equal values, the largest id first (an id is made from its creation time, so it grows). This is the order of a query with `:order-by [?v :desc ?e :desc]`; a test holds the two together.

**The cursor** is a place, `(value, id)`. It need not be a fact that exists. You get what comes **after** it in that order, not the place itself. So the value and id of the last fact of a page is the cursor for the next.
(Inside: Datalevin applies the id of a start to every value of the range, not only the first, so hosigraph gives the start as the value alone and drops what the cursor has already passed at that value. A value that many facts share costs as many reads as it has facts. When there are more than the page, it asks again for twice as many, in the same call and the same snapshot.)

**Limits of `highest`**

* **No filter.** You cannot ask for "only these authors" or "this month". For "only these keys" use `highestIn`. For any other filter, ask for more than you need and drop what fails, or use a query over a window.
* **The attribute must be in the schema with a type** (`TLong`, `TString`, ...). Datalevin keeps an attribute with no type in an order of its bytes that is of no use (tried: 200, 5, 40, -3 came out in that order). So `TAny` is refused, and so is an attribute that is not in the schema.
* A tuple is refused (its order was not tried).
* The cursor's value has the attribute's type.
* A refused call is a `BadArgument` (`bad-argument` at the C interface). The count is 1 or more.
* The order is Datalevin's for the type: numbers by size (doubles with their sign, tried), strings by their bytes (a long string was not tried). A many-valued attribute has one place per value.

**From other languages:** it is `highest`: `{:op :highest :args {:attr :note/at :limit 20 :after {:val 1700000000000 :id 5678}}}`. The answer is `[{:val .. :id ..} ...]`; give the last one as `:after` for the next page. In Elixir: `Hosi.highest(db, :"note/at", 20, after: place)`.

### `highestIn`: the newest *n* of some keys

**The question:** "the newest 20 notes of the people I follow". The facts belong to *some keys*, not to the whole attribute, so `highest` cannot do it.
`highestIn` can: it walks a short run for each key and merges them.

```haskell
-- the schema: the notes' author and time, and the pair of them, which the khana keeps
schema = M.fromList [ ("note/by", attr TString), ("note/at", attr TLong)
                    , ("note/by+at", tuple ["note/by", "note/at"]) ]

let keys = map VStr followed
    place d = case dV d of VTuple [_, Just t] -> (t, dE d); _ -> error "a pair"     -- (the order value, the id)
page1 <- highestIn h "note/by+at" keys Nothing 20                  -- [Datom id "note/by+at" (VTuple [Just author, Just time])], newest first
page2 <- highestIn h "note/by+at" keys (Just (place (last page1))) 20   -- the 20 after the last one
```

**What you need**

* The attribute is a **tuple** `(key, order)` of two attributes of one entity, declared in the schema with a type.
* The key may be any type but `TAny` (a string, a number, a reference; an author is an entity, so `ref` works).
* **The order part must be a `TLong`** (a time, a number).
* A pair that is not like this is a `BadArgument`.

**What you get**

* Facts of the pair attribute: `VTuple [Just key, Just order]`. So the author and the time are in it. `getEntities` gives the rest.
* The order and the cursor are those of `highest`: the largest order value first and, among equal values, the largest id first, *whichever key they are under*. The cursor is `Just (order value, id)` of the last fact of the page before; that place is not in the next page.
* Two notes of one author at one time are told apart by the id. Between pages none is lost or doubled (tested with ties, in pages of 1, 2, 7 and 100).
* The keys are a list, in any order. A key with no facts, or a key given twice, is harmless. A key that is not of the key part's type is refused. An empty list gives an empty answer.
* An entity that has the key but not the order (or the order but not the key) has a half-made pair, and is **not** in the answer.

**What it costs**

It costs one seek for each key and one for each fact it returns. So it does not depend on how many notes the keys have.
The other way, walking `highest` and dropping what is not the keys', costs a read for every fact newer than the last one that passes: nothing when the keys are busy, the whole attribute when they are quiet. (A walk of that kind, measured in Datalevin alone on 200,000 notes and 400 keys: 0.7 ms and 900 ms. That run did not go through hosigraph.)

**Measured through hosigraph**: JVM khana, Apple M4, 200,000 made-up notes, the newest 20 of the first *k* keys, medians of 15 calls with the count changed each time (Datalevin keeps answers). "The query" is `Hosi.query` with `:order-by [?ts :desc ?e :desc] :limit 20`, the same question, which gave the same facts every time.

| notes for each key | keys | `highestIn` | the query |
|---|---|---|---|
| about 40 (5,000 keys) | 10 | 5.9 ms | 5.9 ms |
| | 100 | 5.7 ms | 12.6 ms |
| | 400 | 6.4 ms | 28.5 ms |
| | 1,000 | 15 ms | 65 ms |
| 400 (500 keys) | 10 | 2.8 ms | 11 ms |
| | 100 | 2.4 ms | 50 ms |
| | 400 | 3.9 ms | 240 ms |

How to read it:

* The query's time follows the notes the keys have (about 1.5 µs a row, and it sorts them all).
* `highestIn`'s time follows the keys (about 10 µs a key), above **a floor of 2 to 6 ms** for every call.
* So with few keys that wrote little (10 keys, 40 notes each) the query does as well. The more people have written, the more `highestIn` is worth.
* Where the floor comes from was not looked into. The same walk written as compiled Clojure took 0.27 ms in a spike (a quick throwaway trial), so it is probably the script, which the khana reads and runs afresh on each call.
* With `dtlv exec` (removed; every call started a process), both took tens of milliseconds (400 keys, 40 notes each: 29 ms against 55 ms).
* The program that took these numbers is not in the repository (a small one over `openHosiWith`, `write` in batches of 5,000 notes, `highestIn` and `query`).

**Also**

* For a filter that is not "the key is one of these" (hidden, muted, followers only): ask for more than you need, drop what fails, and go on from the last fact you looked at. How this does when the filter drops most of what it sees was not measured.
* What the tuple costs at write time (one more datom and one more index entry for each note) was not measured.
* **From other languages:** it is `highest-in`: `{:op :highest-in :args {:attr :note/by+at :keys ["u1" "u7"] :limit 20 :after {:val 1700000000000 :id 5678}}}`. The answer is `[{:key "u7" :val 1700000000000 :id 5678} ...]`; give the last one's `:val` and `:id` as `:after`. In Elixir: `Hosi.highest_in(db, :"note/by+at", ["u1", "u7"], 20, after: place)`. Only the shape of the Elixir call was tried, on a small world; the times above are from the Haskell call.

### Tuples: `tuple`

A **tuple** attribute is a pair (or more) made of other attributes of the same entity.
Datalevin calls it a *composite tuple*.

```haskell
schema = M.fromList [ ("follow/from", ref), ("follow/to", ref)
                    , ("follow/pair", identity (tuple ["follow/from", "follow/to"])) ]
```

Here `follow/pair` is made of the other two. The khana keeps it up to date as they are written. **You never write it.**

* Writing it is refused: `Create … "follow/pair" (Lit (VTuple …))` is a `BadArgument` before anything is logged. Any other value written to it is a `WriteRejected`, which leaves nothing in the log either.
* **Reading:** `getEntity` shows it as `VTuple [Just (VInt 12), Just (VInt 34)]` (`Nothing` for a part that is not there). You can ask for it in query text, `[?e :follow/pair [12 34]]`, or as an input, `[InScalar (VTuple [Just (VInt 12), Just (VInt 34)])]` with `[?e :follow/pair ?p]`.
* **A pair only once:** with `identity` or `uniqueValue`, a second entity with the same pair is refused (`WriteUniqueViolation`). So "follow" can be written without looking first. The two have the same effect for hosigraph's writes here, because hosigraph picks the numeric entity id before the khana is asked. The guide and tests normally use `identity`; `uniqueValue` is also covered, for hosts that need value uniqueness rather than identity semantics.
* **Write the parts of one entity in one batch.** While a part is missing the tuple is `[a nil]`, and two entities that are alike so far have the same tuple, so the second write is refused.
* A tuple holds plain values, not another tuple, and has one value (not `many`). Datalevin's other tuples (a tuple of one type) are not offered.
* **C interface:** a tuple is a vector with `nil` for a missing part (`[12 34]`). It is read (`get-entities`, the rows of a query), and asked for in an input (`[:scalar [12 34]]`) or in a condition of `write`. It is not written there either.
* The list of parts is in the **schema mark** (a note in the khana of which schema built it). Another list of parts is another schema, and the khana is made again at the next open.
* `erase` and `clean` remove a tuple with its parts. A pull of a tuple attribute was not tried.
* A tuple `(key, order)` is what [`highestIn`](#highestin-the-newest-n-of-some-keys) walks.

### Words: `fulltext`

A `fulltext` attribute lets you search the words in a text.

```haskell
schema = M.fromList [ ("note/body", fulltext (attr TString)) ]
-- [:find ?e ?v :in $ ?q :where [(fulltext $ :note/body ?q) [[?e ?a ?v]]]]      with InScalar (VStr "fox")
```

The part that cuts text into words is called an **analyzer**, or here a **tokenizer** when you supply it.

**Which khana can do it**

| Khana | `fulltext` |
|---|---|
| `KhanaDatalevinJvm` | yes, with hosigraph's own analyzer |
| native `dtlv` (`KhanaDtlvRepl`) | only if you give a tokenizer (below). Without one, the schema is refused at open (`SchemaRefused`, before anything is made) |

Why the native `dtlv` needs your tokenizer: the analyzer is a function that Datalevin keeps in the database, so it must be an `inter-fn`. The JVM can make one; `dtlv` 1.2.11 cannot (tried in its repl: a plain `fn` is refused with "Can only freeze an inter-fn", and `inter-fn` itself stops at "Unable to resolve symbol: datalevin.interpret/compile-inter-fn-source").
Its own default analyzer does work (Latin words are found in any case, and a Hangul word is found whole), but it does not cut Han, kana and hangul into pairs: 東京 does not find 東京都, nor 문장 find 문장입니다. Those would be other words, in files that another backend opens, so hosigraph refuses it rather than making them differ.

**What counts as a word (the JVM analyzer)**

* A run of letters and digits, lower-cased.
* A run of Han, kana or hangul is cut into overlapping pairs of characters, so any two characters in a row find it. (A search for one such character alone does not find it.)
* This one analyzer is fixed. Stems, stop words and languages were not tried. Another analyzer would be another version (`words/1` is in the schema mark), and the khana would be made again under it.

**Searching**

* The query is Datalevin's `fulltext`. With an attribute: `(fulltext $ :note/body ?q)`. Without one, `(fulltext $ ?q)` searches every fulltext attribute.
* `{:top 5}` is an option (a last argument).
* Several words are matched as Datalevin matches them (best first). A phrase search was not tried.
* The index follows the data: a value that is removed or changed leaves the index, and an erased note is no longer found.
* **`clean` always makes the khana again from the events** when the schema has a `fulltext` attribute (`crKhanaRebuilt` is `True`). The quick way, a compacted copy, **keeps the words of an erased value** (tried: an erased word was still in two files of the copy). So `clean` costs what `rebuildKhana` costs.

#### Words of your own: a `Tokenizer` (experimental)

```haskell
cfg = defaultConfig
  { hcKhanaBackend = KhanaDtlvRepl "/usr/local/bin/dtlv"
  , hcTokenizer    = Just myTokenizer }       -- a Tokenizer { tkMark, tkWords, tkClose }
```

With a tokenizer **you** make the words, outside Datalevin. So **any khana can have a `fulltext` attribute**, the native `dtlv` too, and the words can be the ones your language needs. (The JVM analyzer cuts Han, kana and hangul into pairs of characters, which is not Japanese.)
`hcTokenizer` is `Nothing` by default: then the JVM uses its analyzer, and the native khana refuses the schema.
[`example/hosi-mikke`](../../example/hosi-mikke/README.md) makes one for Japanese from [Sudachi](https://github.com/WorksApplications/sudachi.rs). Use it to see what a tokenizer does on real posts.

**A `Tokenizer` is three things**

| Field | What it does |
|---|---|
| `tkWords :: [Text] -> IO [Text]` | the words of each text, joined by one space; one answer for each text, in order (`""` for a text with no words). It is asked for what is written and for what is searched, so both are cut the same way. It may throw: a write is then rejected (`WriteRejected`, nothing is written) and a query fails with it. |
| `tkMark :: Text` | says which words this makes (the rules, the dictionary, the way of cutting). It is in the schema mark, so **a different mark makes the khana again from the events** at the next open. Keep it the same while the words are the same; change it when they are not. |
| `tkClose :: IO ()` | lets go of what it holds (a process). The runtime calls it when it closes: `closeHosi` when the `Hosi` made the runtime (`hcTokenizer`), `closeKhanaRuntime` when you made one with `newKhanaRuntimeWith`. A tokenizer that starts again when used again can be given to the next world. |

**What hosigraph does with it**

* **The events and the text stay as written.** The khana keeps a `fulltext` attribute `note/body` as an ordinary string attribute. Beside it, `note/body.words` holds the words of that text, joined by a space. That second one is the fulltext attribute, with Datalevin's default analyzer (which cuts at the space). A schema that already has an attribute with that name is refused (`BadArgument`). The words follow every write (`Create`, `Delete`, `erase`), and `rebuildKhana` makes them again from the events.
* **A search text is cut the same way**: a string written in the query, or a scalar `:in` input (`[(fulltext $ :note/body "猫") …]`, `:in $ ?q`). Any other form of the text is refused. Both forms of the call (with an attribute, and `(fulltext $ ?q)`) work, with `{:top 5}` too.
* **`clean` makes the khana again**, as it does for the JVM.
* **Several words are AND.** Datalevin searches for the full tokenized text. Each candidate must contain every requested whole word, in any order (so `dog` does not match `dogma`). Without a cutoff, the number of indexed word facts bounds the candidate search. An explicit `:top` or `:limit` cuts the ranked candidates **before** the whole-word checks, so it can return fewer matches than you asked for.
* A word that Datalevin's analyzer drops from a search (an English stop word, `at`) is still asked for, since it is a word of the tokenizer.
* The `fulltext` call must be a clause of the query itself (inside `or`, `not` or any other form it is refused, not searched as if it were one word). Its rows are `[[?e ?a ?v]]` (any of the three may be `_`, and a shorter row is fine). The checks add the variables `?fulltext-v1`, `?fulltext-p1`, ... to the query.
* **What the call gives back:** `?a` is `note/body.words` and `?v` is the words (`"猫 動画"`), not the text. Ask for the text with `[?e :note/body ?t]`. An `:in` input used by a `fulltext` call is the words everywhere in the query, not only there. `note/body.words` also shows in `entity`, `datoms` and the counts.
* **The default analyzer still works on the words:** it seems to drop English stop words (a search for `on` found nothing in a text that had it, `and onward`). The list was not looked at. (With several words, a stop word is still asked for: see above.)
* **Not done:** the C interface has no option for it (only `:khana` and `:schema`, no tokenizer). With `openHosiShared`, the runtime that was lent keeps its own tokenizer, and `hcTokenizer` is not looked at.
* **Tried** with `KhanaDtlvRepl` (`dtlv` 1.2.11), by tests with a tokenizer made for them and by the Sudachi one of the example on 4,602 real notes. The `KhanaDatalevinJvm` tokenizer tests have also run on Linux x86_64 with JDK 21 and Datalevin 1.2.10.
