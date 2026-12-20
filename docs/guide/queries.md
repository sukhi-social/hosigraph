# Order, pages, tuples and words

How to get results in order, page through a timeline, keep a pair unique, and search text.

These all ask about "now". New to Datalog? See [the words you will meet](concepts.md#words-you-will-meet).

[All documents](../README.md)

## Order and cut, tuples, and words

What a timeline, a "does this pair exist" check and a search box need. All three are the khana's: they are about "now", and none of them is written into the events.

For ordered pages with a continuation cursor, see [`indexPage` and the other read paths](../reads.md).

### `:order-by`, `:limit`, `:offset`

```haskell
query h "[:find ?n ?a :where [?e :person/name ?n] [?e :person/age ?a] :order-by [?a :desc ?n] :limit 20 :offset 40]" [] [RAttr "person/name", RAttr "person/age"]
```

They are Datalevin's, and they work for a **relation** find (`:find ?n ?a`) only. With `:find ?x .` or `:find [?x ...]` Datalevin 1.2.10 answers the whole set, in no order, and says nothing;
so hosigraph refuses those forms before they are asked (`parse-error` at the C door). Ask for the rows and take the column you want.

* In the vector form, `:order-by [?a :desc ?n]` is a variable and then `:asc` (the default) or `:desc`. In the map form it is a vector of pairs, `{:order-by [[?a :desc] [?n]]}`; a flat `[?a :desc]` there is refused, because Datalevin would read it as ascending.
* `:limit` is 1 or more (Datalevin: 0 is an error, and a negative number means no limit at all, so both are refused); `:offset` is 0 or more. Either may be a scalar of `:in`: `:in $ ?k ... :limit ?k`.
* Rows come back in the order asked. (Without `:order-by` the order is still not promised.)

**`:limit` alone does not guarantee a short index read.** A conventional ordered plan still examines all matching rows, even when it keeps only a small result window. Datalevin can use a shorter ordered AVE scan for some query shapes, such as descending order on a typed attribute with an upper bound; use [Datalevin's `explain`](https://cljdoc.org/d/datalevin/datalevin/1.2.10/api/datalevin.core#explain) to see what it chose. Measured on 200,000 notes (JVM, one machine, medians of 20 runs with the input changed each time, since Datalevin keeps answers):
all rows 64 ms; `:order-by [?ts :desc] :limit 20` 94 ms (more: it sorts); the same inside a window of the newest 50,000, 21 ms; for one author's 400 notes, 1.5 ms.
So narrow first (a window of ids or time, an author), and order and cut after. For "the newest *n*" of a whole attribute there is a call that does not sort: `highest`, next.

### `highest`: the newest *n*, without sorting all of them

(`highest` and `highestIn` are still **experimental** in 0.3: [the names](reference.md#the-names).)

```haskell
page1 <- highest h "note/at" Nothing 20                                          -- [Datom id "note/at" value], the largest value first
page2 <- highest h "note/at" (Just (dV (last page1), dE (last page1))) 20        -- the 20 after the last one
notes <- getEntities h (map dE page1)                                            -- what they hold, from the same khana
```

It walks one attribute's index from its high end and stops after *n* facts (Datalevin's `rseek-datoms` with a count), so what it costs does not grow with the number of facts there are.
On 200,000 notes (Datalevin in the JVM, medians of 20 runs with the count or the start changed each time): the first 20 took 0.05 ms, 20 from the middle 0.04 ms (at 20,000 notes, 0.15 ms and 0.11 ms);
the query `:order-by [?ts :desc ?e :desc] :limit 20` on the same notes took 92 ms (9 ms at 20,000). Add the trip to the khana: a fraction of a millisecond with the JVM, a process start with the native `dtlv`.

* **The order:** the largest value first and, among equal values, the largest id first (an id is made from its creation time, so it grows). It is the order a query with `:order-by [?v :desc ?e :desc]` gives (a test holds the two together).
* **The cursor is a place, `(value, id)`:** a fact that need not exist. The answer is what comes after it in that order, and not the place itself, so the value and id of the last fact of a page is the cursor of the next.
  (Datalevin applies the id of a start to every value of the range, and not to the first only, so the start is given as the value alone and what the cursor has passed at that value is dropped. A value that many facts share costs as many reads as it has facts;
  when they are more than the page it asks again for twice as many, in the same call and the same snapshot.)
* **No filter.** It cannot be given "only these authors" or "this month". For "only these keys" (the people one follows) there is `highestIn`, next. For any other filter, ask for more than you need and drop what fails, or use a query over a window.
* **The attribute has to be in the schema with a type** (`TLong`, `TString`, ...). Datalevin keeps an attribute with no type in an order of its bytes that is of no use (tried: 200, 5, 40, -3 came out in that order), so `TAny` is refused, and so is an attribute that is not in the schema.
  A tuple is refused (its order was not tried). The cursor's value has the attribute's type. A refused call is a `BadArgument` (`bad-argument` at the C door), and the count is 1 or more.
* The order is Datalevin's for the type: numbers by size (doubles with their sign, tried), strings by their bytes (a long string was not tried). A many-valued attribute has one place per value.
* **Through the C door** it is `highest`: `{:op :highest :args {:attr :note/at :limit 20 :after {:val 1700000000000 :id 5678}}}`, and the answer is `[{:val .. :id ..} ...]`: give the last one as `:after` for the next page. In Elixir, `Hosi.highest(db, :"note/at", 20, after: place)`.

### `highestIn`: the newest *n* of some keys

"The newest 20 notes of the people I follow." The facts are *some keys'*, not the whole attribute, so `highest` does not do it. `highestIn` does: it walks a short run for each key and merges them.

```haskell
-- the schema: the notes' author and time, and the pair of them, which the khana keeps
schema = M.fromList [ ("note/by", attr TString), ("note/at", attr TLong)
                    , ("note/by+at", tuple ["note/by", "note/at"]) ]

let keys = map VStr followed
    place d = case dV d of VTuple [_, Just t] -> (t, dE d); _ -> error "a pair"     -- (the order value, the id)
page1 <- highestIn h "note/by+at" keys Nothing 20                  -- [Datom id "note/by+at" (VTuple [Just author, Just time])], newest first
page2 <- highestIn h "note/by+at" keys (Just (place (last page1))) 20   -- the 20 after the last one
```

* **The attribute is a pair `(key, order)`** of two attributes of one entity, in the schema with a type: the key is of any type but `TAny` (a string, a number, a reference: an author is an entity, so `ref` works), and **the order part has to be a `TLong`** (a time, a number). A pair that is not so is a `BadArgument`.
  The answer is the facts of the pair attribute: `VTuple [Just key, Just order]`, so the author and the time are in it, and `getEntities` gives the rest.
* **The order and the cursor are `highest`'s:** the largest order value first and, among equal values, the largest id first, *whichever key they are under*. The cursor is `Just (order value, id)` of the last fact of the page before (the place, which is not in the next page).
  Two notes of one author at one time are told apart by the id, and are neither lost nor doubled between pages (tested with ties, in pages of 1, 2, 7 and 100).
* **The keys:** a list, in any order. A key that has no facts, and a key given twice, are harmless. A key that is not of the key part's type is refused. An empty list gives an empty answer.
* **What stays out:** an entity that has the key and not the order (or the order and not the key) has a half-made pair, and it is not in the answer.
* **What it costs** is one seek for each key and one for each fact it gives, and so it does not depend on how many notes those keys have. Walking `highest` and dropping what is not the keys' costs a read for every fact newer than the last one that passes:
  nothing when the keys are busy, the whole attribute when they are quiet (a walk of that kind, measured in Datalevin alone on 200,000 notes and 400 keys: 0.7 ms and 900 ms; that run did not go through hosigraph).
  **Through hosigraph**, with the JVM khana (Apple M4; 200,000 made-up notes; the newest 20 of the first *k* keys; medians of 15 calls with the count changed each time, since Datalevin keeps answers; `Hosi.query` with `:order-by [?ts :desc ?e :desc] :limit 20` is the same question asked as a query, and gave the same facts every time):

  | notes for each key | keys | `highestIn` | the query |
  |---|---|---|---|
  | about 40 (5,000 keys) | 10 | 5.9 ms | 5.9 ms |
  | | 100 | 5.7 ms | 12.6 ms |
  | | 400 | 6.4 ms | 28.5 ms |
  | | 1,000 | 15 ms | 65 ms |
  | 400 (500 keys) | 10 | 2.8 ms | 11 ms |
  | | 100 | 2.4 ms | 50 ms |
  | | 400 | 3.9 ms | 240 ms |

  The query's time follows the notes the keys have (about 1.5 µs a row, and it sorts them all); `highestIn`'s follows the keys (about 10 µs a key) over **a floor of 2 to 6 ms** for every call.
  So with few keys that wrote little (10 keys, 40 notes each) the query does as well, and the more the people have written, the more `highestIn` is for.
  Where the floor goes was not looked into. The same walk written as compiled Clojure took 0.27 ms in a spike, so it is probably the script, which the khana reads and runs afresh for each call.
  With `dtlv exec` (removed; every call started a process), both were tens of milliseconds (400 keys, 40 notes each: 29 ms against 55 ms).
  The program that took these numbers is not in the repository (a small one over `openHosiWith`, `write` in batches of 5,000 notes, `highestIn` and `query`).
* **A filter that is not "the key is one of these"** (hidden, muted, followers only): ask for more than you need, drop what fails, and go on from the last fact you looked at. It was not measured how that does when the filter drops most of what it sees.
* **What the tuple costs at write** (one more datom and one more index entry for each note) was not measured.
* **Through the C door** it is `highest-in`: `{:op :highest-in :args {:attr :note/by+at :keys ["u1" "u7"] :limit 20 :after {:val 1700000000000 :id 5678}}}`, and the answer is `[{:key "u7" :val 1700000000000 :id 5678} ...]`; give the last one's `:val` and `:id` as `:after`. In Elixir, `Hosi.highest_in(db, :"note/by+at", ["u1", "u7"], 20, after: place)`.
  Only the shape of the call was tested there, on a small world; the times above are the Haskell call's.

### Tuples: `tuple`

```haskell
schema = M.fromList [ ("follow/from", ref), ("follow/to", ref)
                    , ("follow/pair", identity (tuple ["follow/from", "follow/to"])) ]
```

`follow/pair` is the tuple of the other two (a *composite tuple*, Datalevin's). The khana keeps it up to date as they are written; you do not write it.

* **A tuple is never written.** `Create … "follow/pair" (Lit (VTuple …))` is a `BadArgument` before anything is logged, and any other value written to it is a `WriteRejected`, which leaves nothing in the log either.
* **Reading:** `getEntity` shows it as `VTuple [Just (VInt 12), Just (VInt 34)]` (`Nothing` for a part that is not there). It can be asked for in the query text, `[?e :follow/pair [12 34]]`, or as an input, `[InScalar (VTuple [Just (VInt 12), Just (VInt 34)])]` with `[?e :follow/pair ?p]`.
* **With `identity` or `uniqueValue`, a pair is held once:** a second entity with the same pair is refused (`WriteUniqueViolation`), so "follow" can be written without looking first. The two uniqueness kinds have the same effect for hosigraph's writes here, because hosigraph allocates the numeric entity id before the khana is asked; `identity` is the form the guide and tests use ordinarily, while `uniqueValue` is also covered for hosts that need value uniqueness rather than identity semantics. **Write the parts of one entity in one batch.** While a part is missing the tuple is `[a nil]`, and two entities that are alike so far have the same tuple, so the second write is refused.
* A tuple holds plain values, not a tuple, and has one value (not `many`). Datalevin's other tuples (a tuple of one type) are not exposed.
* **Through the C door** a tuple is a vector with `nil` for a part that is missing (`[12 34]`). It is read (`get-entities`, the rows of a query), and asked for in an input (`[:scalar [12 34]]`) or in a condition of `write`; it is not written there either.
* The parts are in the schema mark: another list of parts is another schema, and the khana is made again at the next open.
* `erase` and `clean` take it with its parts. A pull of a tuple attribute was not tried.
* **A tuple `(key, order)` is what `highestIn` walks:** the newest facts of some keys, merged. See "`highestIn`".

### Words: `fulltext`

```haskell
schema = M.fromList [ ("note/body", fulltext (attr TString)) ]
-- [:find ?e ?v :in $ ?q :where [(fulltext $ :note/body ?q) [[?e ?a ?v]]]]      with InScalar (VStr "fox")
```

* **Without a tokenizer, only with `KhanaDatalevinJvm`.** The words are made by an analyzer of our own, a function that Datalevin keeps in the database, so it has to be an `inter-fn`. The JVM makes one; `dtlv` 1.2.11 cannot (tried in its repl:
  a plain `fn` is refused with "Can only freeze an inter-fn", and `inter-fn` itself stops at "Unable to resolve symbol: datalevin.interpret/compile-inter-fn-source").
  Its own default analyzer does work (Latin words found in any case, a Hangul word found whole), but it does not cut Han, kana and hangul into pairs: 東京 does not find 東京都, nor 문장 find 문장입니다. Those would be other words, in files that another backend opens, so it is refused rather than made different. With the native `dtlv` (`KhanaDtlvRepl`), the schema is refused at open (`SchemaRefused`, before anything is made) unless you give a tokenizer: "Words of your own", below.
* **What a word is:** a run of letters and digits, lower-cased. A run of Han, kana or hangul is cut into overlapping pairs of characters, so that it is found by any two of its characters in a row. (A search for one such character on its own does not find it.)
  This is one analyzer, fixed; nothing about stems, stop words or a language was tried. Another analyzer will be another version (`words/1` is in the schema mark), and the khana is made again under it.
* The query is Datalevin's `fulltext`: with the attribute, `(fulltext $ :note/body ?q)`; without it, `(fulltext $ ?q)` searches every fulltext attribute; `{:top 5}` is an option (a last argument). Several words are matched as Datalevin matches them (best first); a phrase search was not tried.
* It follows the data: a value that is taken out or changed is out of the index, and an erased note is found no more.
* **`clean` always makes the khana again from the events** when the schema has a `fulltext` attribute (`crKhanaRebuilt` is `True`). The quick way, a compacted copy, **keeps the words of an erased value** (tried: an erased word was still in two files of the copy). The cost is the cost of `rebuildKhana`.

#### Words of your own: a `Tokenizer` (experimental)

```haskell
cfg = defaultConfig
  { hcKhanaBackend = KhanaDtlvRepl "/usr/local/bin/dtlv"
  , hcTokenizer    = Just myTokenizer }       -- a Tokenizer { tkMark, tkWords, tkClose }
```

With a tokenizer the words are made by you, outside Datalevin, so **any khana can have a `fulltext` attribute**, the native `dtlv` too, and the words can be the ones your language needs (the analyzer of the JVM cuts Han, kana and hangul into pairs of characters, which is not Japanese). `hcTokenizer` is `Nothing` by default, and then nothing here happens: the JVM has its analyzer, and the native khana refuses the schema.
[`example/hosi-mikke`](../../example/hosi-mikke/README.md) makes one for Japanese from [Sudachi](https://github.com/WorksApplications/sudachi.rs), and is the way to see what it does on real posts.

A `Tokenizer` is three things:

* `tkWords :: [Text] -> IO [Text]`: the words of each text, joined by a single space, one answer for each text in the order given (`""` for a text with no words). It is asked for what is written and for what is searched, so a search is cut the way a text was. It may throw: a write is then rejected (`WriteRejected`, nothing is written) and a query fails with it.
* `tkMark :: Text`: says which words this makes (the rules, the dictionary, the way of cutting). It is in the schema mark, so **another mark makes the khana again from the events** at the next open; keep it the same while the words are the same, and change it when they are not.
* `tkClose :: IO ()`: let go of what it holds (a process). The runtime calls it when it closes: `closeHosi` when the `Hosi` made the runtime (`hcTokenizer`), `closeKhanaRuntime` when you made one with `newKhanaRuntimeWith`. A tokenizer that starts again when it is used again can be given to the next world.

What hosigraph does with it:

* **The events and the text are as written.** A `fulltext` attribute `note/body` is kept by the khana as an ordinary string attribute, and beside it `note/body.words` holds the words of that text, joined by a space; that one is the fulltext attribute, with Datalevin's default analyzer (which cuts at the space). A schema that has an attribute with that name is refused (`BadArgument`). The words follow every write (`Create`, `Delete`, `erase`), and `rebuildKhana` makes them again from the events.
* **A search text is cut the same way**, in the query: a string written in it, or a scalar `:in` input (`[(fulltext $ :note/body "猫") …]`, `:in $ ?q`). Any other form of the text is refused. Both forms of the call (with an attribute, and `(fulltext $ ?q)`) work, with `{:top 5}` too.
* **`clean` makes the khana again**, as it does for the JVM (see above).
* **Several words are AND.** Datalevin searches for the full tokenized text. Each candidate must contain every requested whole word, in any order (so `dog` does not match `dogma`). Without a cutoff, the number of indexed word facts bounds the candidate search. An explicit `:top` or `:limit` cuts ranked candidates before the whole-word checks and can return fewer matches than requested.

  A word that Datalevin's analyzer drops from a search (an English stop word, `at`) is still asked for, since it is a word of the tokenizer. The call must be a clause of the query itself (inside `or`, `not` or any other form it is refused, not searched as if it were one word), and its rows `[[?e ?a ?v]]` (any of the three may be `_`, and a shorter row is fine; the checks add the variables `?fulltext-v1`, `?fulltext-p1`, ... to the query).
* **What the call gives back:** `?a` is `note/body.words` and `?v` is the words (`"猫 動画"`), not the text; ask for the text with `[?e :note/body ?t]`. An `:in` input used by a `fulltext` call is the words in the whole query, not only there. `note/body.words` is also seen in `entity`, `datoms` and the counts.
* **The default analyzer still works on the words:** it seems to drop English stop words (a search for `on` found nothing in a text that had it, `and onward`). The list was not looked at. (With several words, a stop word is still asked for: see above.)
* **Not done:** the C door has no option for it (`:khana` and `:schema` only, no tokenizer); with `openHosiShared` the runtime that was lent keeps its own tokenizer and `hcTokenizer` is not looked at.
* **Tried** with `KhanaDtlvRepl` (`dtlv` 1.2.11), by tests with a tokenizer made for them and by the Sudachi one of the example on 4,602 real notes. The `KhanaDatalevinJvm` tokenizer tests have also run on Linux x86_64 with JDK 21 and Datalevin 1.2.10.
