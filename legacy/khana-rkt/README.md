# khana-rkt

> [!NOTE]
> This is the **earlier** khana inside the process. A plain build of hosigraph now uses the Rust one, [khana-rs](../../khana-rs/README.md).
> khana-rkt is still built and tested (cabal flag `khana-racket`).

A Datalog engine for hosigraph's "now" (the khana). It is written in Racket, and it can be embedded in a process.
It aims at the daily work of an SNS: the questions of fixed shape that ActivityPub and Matrix ask again and again (a timeline, the next page, a lookup by IRI, a thread, the state of a room now), answered in a few milliseconds.
日本語: [README.ja.md](README.ja.md)

Queries are written the Datomic way (`:find` `:in` `:where`, rules, `pull`, aggregates).

khana-rkt was inspired by [Datalevin](https://github.com/datalevin/datalevin). The way queries are written, `fulltext`, and the idea of reading a sorted index by ranges were all learned from Datalevin.
Datalevin is a project we love. Do take a look at it.

## How to use it

Racket 9.3 (CI runs on this version. It also ran on 8.10, but CI no longer tries it).

```racket
(require "khana/main.rkt" "khana/vocab/activitypub.rkt" json)

;; put in what arrives as JSON, as it is
(define db (for/fold ([db (empty-db ap-schema)]) ([activity inbox])   ; inbox: run through string->jsexpr
             (db-with db (ap->tx db activity))))

;; a question of fixed shape is prepared once
(define home
  (prepare "[:find ?n ?at :in $ % ?me
             :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/published ?at]
                    (visible ?n ?me)
             :order-by [?at :desc ?n :desc] :limit 20]"))

(home db ap-rules me)          ; => (#(#uuid "01a2…" 1800000000000) …)  20 rows, newest first
```

The next page uses the last row of the page before, `[?n ?at]`, as its cursor, written as a comparison. The ID goes with it, so that rows with the same time are not lost.

```racket
"[:find ?n ?at :in $ % ?me ?at0 ?n0
  :where … [(<= ?at ?at0)] (not [(= ?at ?at0)] [(>= ?n ?n0)])
  :order-by [?at :desc ?n :desc] :limit 20]"
```

`[(<= ?at ?at0)]` is read as a range of the index (with 100,000 rows, 4 ms, the same as a cursor of the time alone).

## IDs are UUIDv7

A new entity gets a UUIDv7 (RFC 9562). Its first 48 bits are the time in milliseconds, so the order of IDs is the order in which they were made. Nodes do not collide, even without asking each other.

* `(empty-db schema)` gives UUIDv7. For integers as before, `(empty-db schema #:ids 'long)`.
* An ID the host chose (a UUID the event log holds, say) is taken as it is. An ID of the other kind is refused.
* Inside a query there are `uuid-ms` (the millisecond it was made), and `uuidv7-floor` / `uuidv7-ceiling` (the smallest and largest ID of a millisecond). For example, "what was made in this minute" is `[(uuidv7-floor ?since) ?lo] [(>= ?e ?lo)]`.
* A UUID is kept as a 128-bit number, and its hash is computed once, when it is made. Against integer IDs, writes take 1.4 times as long, and reads about the same (the table below).

## On disk

So that "now" need not fit in RAM, the indexes can live in a redb file. How you ask, and what comes back, are the same as in memory.

```racket
(define db (open-db "/var/lib/khana/now.redb" ap-schema))     ; made if missing. The file remembers the schema and the kind of IDs
                                                                 ; if an attribute is made unique when it is opened again, two entities with the same value are refused
(define r (transact db tx #:seq 4211))                          ; one redb transaction. The seq is committed with it
(define db2 (tx-report-db-after r))
(home db2 ap-rules me)   ; the question prepared above
(db-seq db2)       ; => 4211  after opening again, lay the tail log on from here
(db-sync! db2)     ; fsync. Ordinary writes do not fsync (a crash does not break the file, but writes after the last fsync may be lost)
(db-verify db2)    ; read every record and check it
(close-db db2)
(verify-db-file "/var/lib/khana/now.redb")  ; check a closed file, including redb's own check of its structure
```

* **Indexes**: `eav` has the keys `[e][attribute][value]`, and `ave` the keys `[attribute][value][e]`. A value is turned into bytes that sort in the same order as `value-compare` (`khana/codec.rkt`), so a comparison of ranges, and the path that reads in order for `:order-by` and stops, are redb range reads as they are. The count for each attribute (which the planner uses) is kept in the same transaction.
* **The db stays a value**: a db value holds a read snapshot of redb. An old db value does not see what was written later. Only the newest db can be written to (a khana on disk only moves forward).
* **Let old values go**: a snapshot keeps redb from using again the pages freed after it, so the file grows while old db values are held. A finalizer closes them when the collector gets to it, which can be long after. A writer that is done with the value before calls `(db-release! old new)` (the host's door and the hosigraph operations do); `old` is not read after that. `KHANA_CACHE_MB` sets redb's page cache for each file (redb's default is 1 GiB).
* **What is kept in memory**: only the list of attributes, and a small cache of what was read (entities, the entities of each value, counts; dropped past 100,000). `transact` reads in only the entities it touches, changes them, and writes the difference.
* **Reading from other places**: when the place that opened the file hands out `(db-store-address db)`, another place can read the newest commit of the same file with `(db-view n path)`, beside the writes. `(db-view-newest v)` returns a new view if there is a newer commit. A view cannot be written to. `close-db` closes only the view's snapshot. The file is closed by the place that opened it, after every view is closed.
* **If it breaks**: what a read can notice is a record whose contents changed (the checksum), and a key out of order or out of range. That becomes `exn:khana-store` (`'corrupted`). A record that is skipped because of a broken branch page cannot be noticed by a read; the answer is only missing it. What notices that is `db-verify`, which checks the count and the sum of each table. Call it, for example, when you open after a crash. An open db holds a snapshot, so `db-verify` checks only the records. For redb's own check of its structure (`check_integrity`) too, use `verify-db-file` on a closed file. The assumption is that a khana can be made again from the events.

With 100,000 posts (`racket bench-sns.rkt --disk`; with the cache warm, the median of 5 runs):

| | in memory | on disk | on disk, the first call after opening |
|---|---|---|---|
| home, the newest 20 | 3.9 ms | 4.9 ms | 24 ms |
| home, the next page | 3.8 ms | 5.0 ms | 29 ms |
| one person's newest 20 | 0.1 ms | 0.2 ms | 0.3 ms |
| the whole server's newest 20 | 0.1 ms | 0.2 ms | 0.2 ms |
| writing (2,000 people, 200,000 follows, 100,000 posts) | 4.2 s | 11.8 s | |

"After opening" means the khana's cache is empty, while the OS page cache holds the file. How fast it is when it reads from the disk past the size of RAM has not been measured yet.

## ActivityPub and Matrix

`khana/vocab/` has, for each, a schema, rules for the questions asked every time, and a function that turns received JSON into a transaction.

**ActivityPub** (`activitypub.rkt`: `ap-schema` `ap-rules` `ap->tx`)

* The attributes are ActivityStreams names with `:ap/` in front (`:ap/attributedTo` `:ap/inReplyTo` `:ap/to` …). Times are numbers, Unix milliseconds.
* Anything with an IRI is one entity, and is looked up by `:ap/id`. An IRI that only appears by name also gets an entity, so nothing goes wrong when a reference arrives before the thing itself.
* The khana is "now", so an activity changes "now". Create and Update put in, Delete takes out, and Undo takes out what was undone. An Accept of a Follow marks that follow as accepted.
* Rules: `(public ?o)`, `(follows ?a ?b)`, `(follow-requested ?a ?b)`, `(visible ?o ?viewer)` (public, one's own, addressed to one, or followers-only and followed), `(in-thread ?root ?x)`, `(reply-to ?r ?p)`, `(liked ?o ?who)`, `(boosted ?o ?who)`, `(mentions ?o ?actor)`.
* It has `:ap/attributedTo+published`, so reading one person's posts newest first reads only that person's part of the index.

**Matrix** (`matrix.rkt`: `matrix-schema` `matrix-rules` `matrix->tx`)

* An event is looked up by `:m/event-id`, a room by `:m/room-id`, a user by `:m/user-id`.
* It has `:m/room+ts`, so "the newest 50 of this room" only reads that room's index from the end, and a `from` token is the last event's `(ts, entity ID)`, the same shape as the timeline above.
* Rules: `(state ?room ?type ?key ?ev)`, `(member ?room ?user ?membership)`, `(joined ?room ?user)`, `(room-name ?room ?n)`, `(room-topic ?room ?t)`, `(message ?room ?ev)`, `(reaction ?target ?key ?sender)`, `(in-thread ?root ?ev)`, `(reply-to ?ev ?parent)`.
* A redaction takes the redacted content out of "now" (out of the full-text search too).
* **The state now** is "for each (type, state key), the state event with the newest origin_server_ts (if equal, the larger entity ID)". It is the state as one server saw it in order, not Matrix's state resolution across servers (which needs the graph of events).

**Functions**: `iri-host` (the host of an IRI, lower case), `mxid-server` / `mxid-localpart` (the parts of `@alice:example.org`), `starts-with?` `ends-with?` `includes?`, and others ("What it can do", below).
**Aggregates**: `(argmax ?key ?x)` / `(argmin ?key ?x)` are the `?x` of the row whose `?key` is largest (smallest). They are for questions like "the last one updated" or "the oldest member".

## Making questions of fixed shape fast

* **`prepare`**: reads a query once, and returns it as a function. `q` also remembers what it read from the same query.
* **Reading in order and stopping**: with `:order-by [?at :desc …] :limit n`, when `?at` is the value of a pattern `[?n :attr ?at]`, it reads that attribute's sorted index, newest first. It applies the remaining clauses a batch at a time, and stops when `offset + limit` rows are in and the order value has passed them.
  The size of a batch is set from the share of hits so far. If a condition rarely hits and the reading swells, it gives up and goes back to the ordinary evaluation.
  If the schema has a tuple `[:k :attr]` and `:k` is given in `:in` (a room, an author), it reads the tuple's index for each key.
* **Comparisons become ranges**: `<` `>` `<=` `>=` (against a constant or a value from `:in`) and `starts-with?` (the prefix of an IRI, for example `"https://khana.example/"`) become ranges of the sorted index.

2,000 people (each follows 100), 100,000 posts, `racket bench-sns.rkt` (the median of 5 runs; on the right, the same question answered without the path that reads in order):

| | time | ordinary evaluation |
|---|---|---|
| home, the newest 20 | 4.6 ms | 52 ms |
| home, the next page | 6.2 ms | 58 ms |
| one person's newest 20 | 0.2 ms | 0.6 ms |
| the whole server's newest 20 | 0.1 ms | 773 ms |

## Embedding it

`khana/embed.rkt` is the door for a host. It takes UTF-8 EDN as bytes and returns bytes, and an answer is `[:ok value]` or `[:error "…"]` (no exception goes out).

```
khana-open        schema-edn ids        ; in memory. "activitypub" / "matrix" for that vocabulary
khana-open-file   path schema-edn ids readers   ; on disk (redb). An empty schema or ids means what the file remembers
khana-transact    handle tx-edn         ; => [:ok {tempid id …}]
khana-query       handle query-edn args-edn   ; %activitypub / %matrix in args are those rules
khana-query-async handle query-edn args-edn reply tag   ; => [:ok tag]. The answer comes later, to reply
khana-close       handle                ; closes after the readers let go of their views
khana-op          handle request-edn    ; an operation that hosigraph's khana does (below)
khana-op-async    handle request-edn reply tag   ; that read, by a reader. => [:ok tag], the answer later, to reply
```

**As hosigraph's khana.** `khana-op` takes the operations that hosigraph's khana does, one at a time: `{:op :entity :e 7}`, `{:op :page :lo 7 :n 100}`, `{:op :highest :a :at :cur [v e] :n 20}`, `{:op :transact :ops [[:db/add …] …]}`, and so on. The list is at the head of `khana/hosi.rkt`.

* It does here what the Datalevin khana does with Clojure. The answers have the shapes hosigraph reads from there.
* A clash of unique values is refused in the same words as Datalevin. hosigraph reads the attribute and the holder from that sentence.
* A keyword that cannot be written in EDN (an IRI, say) goes in as `#hosi/kw "…"` and comes out as `(hosi/kw "…")`. Rules go in as `#hosi/rules "[…]"`.

hosigraph's `KhanaRacket` uses this from inside the process (`docs/guide/khana.md`, "khana-rkt inside the process").

**Called from any thread.** `embed/khana_host.c` boots Racket on a thread of its own, and hands a call from any other thread to that thread and waits for the answer.

* Calls run one at a time, in the order they come. They are queued, and Racket's thread clears the queued ones one after another (it does not wait for each caller to wake up).
* Waking a sleeping thread costs more than a light call itself (about 20 µs in a small VM). So Racket's thread spins about 50 µs for the next call, and one waiting caller for its answer, before they sleep. Only one caller spins because, if every core spun, there would be nothing left for Racket's thread and the readers.
* While it waits, the thread is deactivated, so the readers' places can collect garbage.
* `make -C embed host-test` is a test that writes and reads from 8 threads at once, each to a file of its own. `make -C embed host-bench` calls from 1, 4 and 8 threads, and measures the calls a second and the waits (median, 99%, 99.9%, the longest).

**Threads.** Racket is called from the one OS thread that booted it. Writes and `khana-query` run there. Writes are one at a time for each handle, and `khana-query` reads the newest db value without waiting for writes.

A khana on disk can also be read by reader places. Each reader has an OS thread of its own.

* The readers are one pool for the process, shared by every khana. A place is about 60 MB and takes 0.1 to 0.2 s to wake, so there is no pool for each khana.
* The last argument of `khana-open-file` is how many readers that khana wants. 0 means no asynchronous reads. The pool grows to the largest number asked for so far.
* The readers are woken when the first asynchronous question comes (not at open).
* Each reader has a view of each khana it read. `khana-close` has every request handed over before it answered, then marks that khana as closed, waits until every reader has let go of its view, and closes the file.
* Racket CS's garbage collection stops every place at once. A major collection walks the heap of every place. Most of that is code and modules that live until the process ends (about 60 MB on the side that opened, about 12 MB for each reader). So when the pool grows and the readers have finished loading, what is alive is moved into Chez Scheme's static generation. A major collection went from about 45 ms to a few ms, and the longest wait when 4 readers read 120,000 times from a C host went from 25–65 ms to 8–19 ms. Anything else alive at that moment is moved too and is never freed, so this is done only when the pool grows (a few times at most in one process).

* `khana-query-async` (a question) and `khana-op-async` (a read of `khana-op`; writes are refused) hand the request to a reader and return at once.
* A reader reads the newest commit at the moment it takes the question, beside the other readers and beside the writes. They share the same redb store by passing its address (`db-view`).
* The answer arrives at the C function `void reply(int64_t tag, const uint8_t *bytes, size_t len)`, on the reader's thread. `reply` is passed as its address (a number). The bytes are valid only while it is being called, so copy them and return at once.
* `reply` may be called by several readers at the same time, each from its own thread. Make it safe to be called from any thread at the same time. Do not call Racket from inside `reply` (it is not the thread that booted Racket).
* A host that uses `khana-query-async` keeps the thread that booted Racket deactivated with `Sdeactivate_thread()` while it is not calling Racket (`Sactivate_thread()` before the next call). If a thread is running but not running Racket, the other places stop at the next garbage collection and wait for it. `embed/embed-demo.c` has that shape.

Asking a khana of 20,000 people on disk 400 questions (counting by an age band and a town) went like this (4 cores, `racket bench-embed.rkt`):

| | 400 questions |
|---|---|
| one at a time (`khana-query`) | 2308 ms |
| 1 reader | 2495 ms |
| 2 readers | 1434 ms |
| 4 readers | 1013 ms |

From C, handing 4 readers a light question 10,000 times took 47 µs a question (`make -C embed run`).

**Racket 9's parallel threads (a trial).** `racket bench-parallel.rkt PEOPLE QUESTIONS range|short` has the same questions answered by reader places and by parallel threads of the same place (`thread #:pool`; they share the heap, so neither the request nor the answer is copied), and compares them (Racket 9.0 or later; each answer is checked). 20,000 people, 4 cores, Racket 9.3:

| | 1 | 2 | 4 | 8 |
|---|---|---|---|---|
| a light question (one person by handle), places | 95–100 µs | 49–51 µs | 35–37 µs | 42–43 µs |
| a light question, parallel threads | 44–56 µs | 28–29 µs | 14–15 µs | 14–16 µs |
| a heavy question (a count, about 4 ms), places | 4.3–4.8 ms | 2.4–2.5 ms | 1.3–1.6 ms | 1.6–1.7 ms |
| a heavy question, parallel threads | 4.5–4.7 ms | 2.5–2.6 ms | 1.4–1.5 ms | 1.4–1.6 ms |

(For each question. Asked one after another, a light question is 53–55 µs.) For light questions, with the copying gone, 4 parallel threads are about 2.4 times faster; for heavy questions they are the same.

Parallel threads guard a mutable hash table with a lock. The table that keeps the parsed form of queries (`parsed-cache` in `engine.rkt`) and the table of table names (`redb.rkt`) were such tables: when 4 parallel threads threw light questions on 4 cores, waiting in line for those locks made a question take 90–300 µs. Both are now immutable hashes in a box (read with no lock, and replaced whole with `box-cas!`). The table of rules (`rules-cache`, used only by questions that pass rules) is still a table with a lock. Replacing the readers with parallel threads has not been done yet (#58).

`embed/` has an example that puts Racket CS (`libracketcs`) into a C program and calls this (`make -C embed run`). On Linux it uses the paths of Ubuntu's `racket`, or with `RACKET_PREFIX=…` those of a Racket built from its source (`scripts/build-pic-racket.sh`). CI uses the latter, with 9.3 (racket-lang.org's Linux builds have no `libracketcs.a`).
One question, called from C, took **56–74 µs** (measured twice). A round trip through the pipe to today's JVM khana is about 100 µs, and `dtlv` is 2–6 ms.
From Haskell, the functions of `embed/khana_host.c` are called through the FFI (hosigraph's `KhanaRacket` does so).
A Racket value held from C moves with garbage collection, so it is pinned with `Slock_object` (`keep` in the example).

**macOS and Windows.** khana-rkt itself (the tests and the 120 questions) runs in CI on Linux, macOS and Windows. The store is loaded by the name cargo gives it (`khana_store.dll` on Windows).
The C host in `embed/` runs on POSIX threads on Linux and macOS, and on Win32 (SRW locks and condition variables) on Windows. On Windows it is built with GCC or Clang (it uses `__atomic`).
On macOS and Windows it links racket-lang.org's Racket CS dynamically. `RACKET_HOME` in `make -C embed host-test RACKET_HOME=…` is the top directory, the one with `collects` in it. Give a path with no spaces (a symbolic link on macOS, the short name from `cygpath -m -s` on Windows).

* macOS: it links by pointing at `lib/Racket.framework/Versions/<version>/Racket` by path (this framework has no `Versions/Current`, so `-framework Racket` does not find it). This library names itself by a relative path, which dyld does not search, so inside the linked program that name is rewritten to `@rpath/…`, and the program is signed again. The boot files are inside the framework too.
* Windows: it links with the import library for `lib/libracketcs_*.dll` that `scripts/racket-link-lib.sh` makes, and copies the DLL beside the program. The boot files are in `lib/`.
* From Haskell (`-f khana-racket`), `scripts/racket-link-lib.sh RACKET_HOME OUT` puts in `OUT` a library that `-lracketcs` finds: on macOS, a copy of the library that names itself `@rpath/libracketcs.dylib`; on Windows, an import library made from the `.def` that Racket ships. The steps are in `docs/guide/khana.md`.
* Install a Racket of the machine's own architecture. An x86_64 Racket on Apple Silicon runs under Rosetta, and cannot read an arm64 store.

**arm64.** CI also runs on Linux arm64 and macOS arm64. On Linux, both x64 and arm64 use Racket 9.3 built from its source. Windows arm64 is not in CI: racket-lang.org's arm64 build (from 8.14) does not start on GitHub's Windows arm64 runner.

**A form you can carry.** Two scripts in `scripts/` put it, Racket and all, into one directory.

* `scripts/build-pic-racket.sh PREFIX`: builds Racket CS (9.3 by default) from its source with `-fPIC`. Its `libracketcs.a` can go into a shared library.
* `scripts/bundle-racket.sh PREFIX DIR`: gathers into `DIR` that Racket's boot files and collects, khana-rkt compiled by the same Racket, and the store (about 22 MB on Linux). Of the collects, it puts in only the compiled modules khana-rkt loads (found by `scripts/collects-used.rkt`), and no source. The boot files are compressed by `build-pic-racket.sh`. There are no absolute paths inside, so it can be moved anywhere.

hosigraph's libhosi uses this with `:khana [:racket DIR]` (`docs/guide/khana.md`, "In libhosi").

## How it works

It is built from how the data is laid out (DOD), decided first.

* **Indexes**: datoms go into immutable hashes `e → a → v` and `a → v → e` ("exactly this value"). And for each attribute, two flat arrays of `[v e]` in the order of the values (a sorted AVE) are made the first time a range or an order is asked. Writes go into a small difference, which is folded in at a read once it passes 1/8 of the array. The old arrays are not changed, so the db stays a value.
* **A relation is columns and rows**: an intermediate result is one list of variables and rows in a flat vector. For a clause, which columns to read is decided once, first, and then the rows are walked. `not`, `or` and a rule call run once for each set of values they join on (no duplicates), and are joined to the original rows by a hash.
* **The planner**: clauses are not run in the order written; each time, the cheapest is chosen (predicates and `not` as soon as they can run; estimates from the indexes; the count of a range is counted exactly). A variable nobody uses any more is dropped from the rows at each clause. `explain-plan` shows the chosen order and the row counts.
* **Rules**: a table is made for each way a rule is called, evaluated from the top, and repeated until the tables stop growing. If a call never meets itself, one round is enough. A rule inside `not` is run to its own fixed point, there, on its own (negation that can be split into layers).

20,000 people (3 friends each), 20,000 notes, a tree of 20,000 nodes, `racket bench.rkt` (UUIDv7, the median of 5 runs; in brackets, `#:ids 'long`):

| | |
|---|---|
| transact of 60,000 entities | 1.4 s (1.0 s) |
| a point lookup, a join of two steps | under 1 ms |
| a filter + a join | 1.9 ms (1.6 ms) |
| a range `[(>= ?a 98)]` | 0.4 ms |
| a range + a join | 1.2 ms (1.0 ms) |
| grouping by age (20,000 rows) | 30 ms (23 ms) |
| a big join (range → friends → range) | 21 ms (17 ms) |
| `not` | 1.7 ms (1.2 ms) |
| the newest 20 (of 20,000) | 0.1 ms |
| the newest 20 of 200 people | 1.3 ms |
| a subtree by a recursive rule (5,460 nodes) | 213 ms (193 ms) |

## What it can do

| | |
|---|---|
| `:find` | variables, `.`, `[?x ...]`, `[?x ?y]`, `:keys` `:syms` `:strs`, `:with` |
| aggregates | `count` `count-distinct` `sum` `avg` `min` `max` `(min n ?x)` `(max n ?x)` `argmin` `argmax` `distinct` `median` `variance` `stddev` `rand` `sample` `(aggregate ?f ?x)`, and functions of your own |
| `pull` | attributes, `*`, `:db/id`, nesting, recursion with `...` and a depth number, reverse `:ns/_attr`, `:limit` `:default` `:as`, a pattern passed from `:in` |
| `:in` | `$` and `$name` (a collection of tuples can be a source too), `%` (rules, as data or as a string), `?x`, `[?x ...]`, `[?a ?b]`, `[[?a ?b]]` |
| `:where` | data patterns (lookup refs too), predicates `[(f ...)]`, functions `[(f ...) binding]`, `not` `not-join` `or` `or-join` (`[[?required] ...]` too) `and`, rules (recursive ones too) |
| functions | comparison and arithmetic, `str` `subs` `get-else` `get-some` `missing?` `ground` `tuple` `untuple` `identity` `re-find` `re-matches` `like` `in` `not-in`, `clojure.string/*` and `starts-with?` `ends-with?` `includes?` `lower-case`, `iri-host` `mxid-server` `mxid-localpart`, `uuid-ms` `uuidv7-floor` `uuidv7-ceiling`. More can be added with `current-query-functions`, and a function may be passed in `:in` |
| `fulltext` | `[(fulltext $ :attr ?q {:top n}) [[?e ?a ?v]]]`, `(fulltext $ ?q)`. Attributes with `:db/fulltext true` (and `:db.fulltext/autoDomain true` to name the attribute). Ranked by BM25 |
| other | `:order-by [?a :desc ?e]` `:limit` `:offset` `:timeout` (milliseconds), queries in map form |

Writes are `transact` and `db-with`: entity maps, `:db/add` `:db/retract` `:db/retractEntity`, tempids (negative numbers, strings), upsert by `:db.unique/identity`, the check of `:db.unique/value`, lookup refs, nested maps, reverse attributes, `:db/isComponent`, and composite tuples (`:db/tupleAttrs`).

## Tests

```sh
raco test tests/              # the engine (transact, ranges, the path that reads in order, UUIDv7 …), and the ActivityPub and Matrix vocabularies
racket conformance/run.rkt    # the meaning of the query language: 120 questions with settled answers
racket conformance/run.rkt --disk   # the same 120 questions, on a db on disk
racket bench.rkt              # the table above
racket bench-sns.rkt          # the timeline tables (--disk for a db on disk)
racket bench-vs-datalevin.rkt PATH/dtlv   # the same data and the same questions, on Datalevin's dtlv repl too
make -C embed run             # embedded in C and called (on disk, with readers, too)
make -C embed host-test       # Racket on a thread of its own, called from 8 threads
make -C embed host-bench      # the same from 1, 4 and 8 threads: calls a second and the waits
racket bench-embed.rkt        # at the embedding door: one at a time, and with 1, 2 and 4 readers
```

The answers in `conformance/expected.edn` were taken from Datalevin (`dtlv` 1.2.11) on 2026-12-01. They were taken so that the khana's Datalog has the same meaning, and they are kept as the khana's standard as they are. When a question is added, its answer is written in by hand, after it is checked.
There is one place where it differs on purpose: `_` in a rule call means "anything", as it does in a pattern (`rule/blank-arg`).

## Not yet

* **Around the link to hosigraph**: it runs as a khana inside the process, as hosigraph's `KhanaRacket` (the 67 tests that every backend runs pass). What is not there yet:
  * `fulltext` is not taken yet.
  * Questions and scans are read by the readers. Writes, and point reads (an entity, a lookup, …), are one at a time on Racket's thread (`docs/guide/khana.md`, "How it runs" and "Speed").
  * It goes into libhosi (the C ABI) with a Racket built with `-fPIC` (`:khana [:racket DIR]`; "A form you can carry", above). Ubuntu's `libracketcs.a` is not position-independent, so it does not go in. Tried on Linux (x86_64) only.
* **On disk**: writing on a branch from an old db value (a "try adding this" like `db-with` in memory) cannot be done. Writes take about 3 times as long as in memory. Sizes past RAM have not been measured.
* **At the embedding door**: there is no way yet to pass a seq and durability to `khana-transact`, nor a door for `db-sync!` and the checks. 4 readers are about 2.3 times as fast, which does not grow with the number of cores. Garbage collection, measured, was about 2% of the time of reads from a C host, and not the main cause. For short reads, it is almost all handing the request over and the answer back (copying between places, and waiting for sleeping threads to wake).
* **Matrix's state resolution**: an approximation by time, as said above.
* **Full-text search**: BM25, with no stop words, no stemming, and no word splitting for Japanese or Korean (it is where hosigraph's tokenizer is to be connected).
* **The planner**: it only picks greedily, one at a time. There is no AEV (an index in entity order) and no merge join.
* **Right recursion on dense graphs with many cycles**: the table for each way of calling grows to "nodes × what each reaches", and memory grows with the square.
* Types (`:db/valueType`) other than `ref` and `tuple` are not looked at. There is no `:db/ident`, no `as-of`, and no `entity` API.

## Inside

| File | |
|---|---|
| `khana/edn.rkt` | reading and writing EDN (`#:ns{…}` too), the total order of values, UUIDs |
| `khana/id.rkt` | making UUIDv7, reading the time |
| `khana/store.rkt` | indexes, the schema, `transact`, full-text search; both in memory and on disk |
| `khana/sorted.rkt` | the sorted AVE (flat arrays and a difference), for the db in memory |
| `khana/disk.rkt` | the db on disk: reading from a snapshot, the cache |
| `khana/codec.rkt` | values into bytes that keep their order |
| `khana/parse.rkt` | reading queries and rules from EDN |
| `khana/engine.rkt` | relations (columns and rows), the planner, ranges, the path that reads in order, the tables of rules, aggregates, `prepare` |
| `khana/builtins.rkt` | the functions a query can call |
| `khana/pull.rkt` | `pull` |
| `khana/vocab/activitypub.rkt` | ActivityPub's schema, rules, and from JSON |
| `khana/vocab/matrix.rkt` | Matrix's schema, rules, and from JSON |
| `khana/embed.rkt` | the door for an embedding host |
| `khana/embed-reader.rkt` | the reader places (one pool for the process): each holds a view of the store of each khana, and answers questions and reads |
| `khana/embed-wire.rkt` | what the door and the readers say the same way (`[:ok …]` / `[:error …]`, how arguments are read) |
| `khana/redb.rkt` | the redb layer, from Racket (writes, snapshots) |
| `store/` | the Rust layer that wraps redb: a checksum at every read, checks of order and range, a summary of each table, catching panics |
| `storage-eval/` | the record of comparing LMDB 1.0, libmdbx, redb, and an mmap of our own (in Japanese) |
| `khana/main.rkt` | what is shown outside |
| `embed/` | an example of embedding in C, `khana_host.c` that runs Racket on a thread of its own, its test (`host-test.c`) and measurement (`host-bench.c`) |
| `khana/hosi.rkt` | the operations that hosigraph's khana does (`khana-op`) |
| `scripts/` | making a `-fPIC` Racket, and putting Racket and khana-rkt into one directory |
