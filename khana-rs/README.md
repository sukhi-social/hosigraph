# khana-rs

hosigraph's khana in Rust, on redb. New, and what a plain build of hosigraph takes (cabal flag `khana-rust`, on).

The **khana** is the database of what is true *now* ([Concepts](../docs/guide/concepts.md)). [redb](https://github.com/cberner/redb) is a small key-value store written in Rust.
In Haskell you choose it with `hcKhanaBackend = khanaRust`.

`librust_khana.a` is linked into the program. It has the same four C functions as khana-rkt's host (`khr_start`,
`khr_call`, `khr_call_reply`, `khr_free`, see `src/ffi.rs`), so `KhanaRacket` talks to it unchanged, with no Racket
in the program; `khanaRust` is that backend, with no paths to give.

```sh
scripts/khana-rs.sh            # cargo build --release, and extra-lib-dirs in cabal.project.local
cabal build all
HOSIGRAPH_TEST_ONLY='[rkt]' cabal test hosigraph:test:spec
```

`KHANA_CACHE_MB` in the environment sets redb's page cache for each file opened, in MiB, as with khana-rkt. Unset, it
is redb's own 1 GiB, so a process grows with its file up to that.

## The query planner in sara (a trial)

With the cargo feature `sara-plan` (after `sara/generate.sh`; needs a C compiler with C23, gcc 13 or newer) the
order of a query's clauses is decided by `sara/hosi/impl/plan.sara`. `RUST_KHANA_PLAN` picks:

| value | order |
|---|---|
| unset, `greedy` | as without the feature: the cheapest clause that can run, each time |
| `best` | every order of up to 8 clauses, by estimated rows (more clauses: greedy) |
| `rank` | IKKBZ: clauses sorted by rank along the tree of shared variables (below) |
| `learn` | tries the planners on a query and mostly uses the one that reads least (below) |
| `uct` | searches the tree of clause orders as the query is asked again (below) |
| `feedback` | `best` (over 8 clauses: `rank`) with what earlier runs let through in place of guesses |
| `rust` | the Rust greedy planner |

`cargo run --release --features sara-plan --example plan_bench` runs the same queries under each. Index entries
read, on 2026-12-20 (made-up data, the last two chosen to show where each planner goes wrong):

| query | greedy | best | rank |
|---|---|---|---|
| four ordinary joins | 41 to 297 | the same, and slower | the same, and slower |
| two tags, one author | 3280 | 3280 | 1680 |
| few members who post a lot, a tag | 40010 | 150 | 150 |
| few members who post once, a tag | 30 | 300 | 300 |

`best` is not better as it stands. Its estimate takes 50 rows for a value bound earlier, whatever the attribute.
So `greedy` stays the default. How many datoms an attribute has is counted once and kept (`src/stats.rs`), not
counted for every query, by every planner, `greedy` too: that made the small queries' planning 3 to 20 times faster
with the same orders, and the queries sukhi's tests ask, its clean-up listings aside, 1.7 times as fast. The
attribute's average rows for a value was tried in place of the 50 and left out: where one author had 3000 posts
and the others 20, `best` went from 3280 reads to 121 680.

`learn` runs a query greedy three times, then tries `best`, `rank`, `feedback` and (with its feature) `leapfrog`,
and from then on picks by UCB1 (Auer, Cesa-Bianchi and Fischer 2002), the rule UCT uses at each node of its tree
(`choose` in plan.sara). The score is the least cost of any planner over this one's, plus half of
`sqrt(log2 runs / times run)`. Any planner but the cheapest so far is given up past 4 times that cost, and the
cheapest runs instead.

### What is learned (`src/learn.rs`, in memory only)

- **Rows each clause let through**, by which of its ends were known. `feedback` plans with these; a new one seen
  makes `learn` try `feedback` again.
- **Cost by the kind of step**: a row of a scan 1, a lookup 3, a seek of `leapfrog` 8, about in proportion to
  their times. Time itself is not used: it varied by a fifth between runs.
- **How heavy the inputs are**: a query is known by its text and, by powers of four, the datoms each scalar input
  has.
- **How often it is asked** (the first three runs are greedy's), **how much has been written** (a fifth of the
  file: all is forgotten) and **whether the ordered read for `:limit` gave up** (it is then left out).

`cargo run --release --features sara-plan,leapfrog --example learn_bench`, a run after the first 60:

| query | greedy | learn |
|---|---|---|
| follow triangles | 240 ms | 240 ms |
| heavy and light inputs | 0.17 ms | 0.070 ms |
| two tags, a heavy author | 0.17 ms | 0.059 ms |
| a few busy users, a tag | 0.065 ms | 0.010 ms |
| nine clauses | 0.36 ms | 0.021 ms |
| `:limit` that finds none | 0.33 ms | 0.007 ms |

Taken away one at a time: without the inputs' weight the second row is 0.21 ms; with every step costing 1 the
triangles are 366 ms; without the three greedy runs the first six runs of the second row take 7.3 ms in place of
0.5. A query that greedy runs very badly pays for those three runs.

`rank` is IKKBZ (Ibaraki and Kameda 1984; Krishnamurthy, Boral and Zaniolo 1986). Running a then b costs
`cost a + rows a * cost b`, so of two neighbours the one with the smaller `(rows - 1) / cost` goes first. The
clauses are laid out as a tree from each root, and each tree is made into one chain in that order. It does not try
orders one by one, so it has no limit of 8 clauses. Its order is the best one only when the query is tree-shaped
and the estimates are right; a query it cannot lay out goes to `greedy`. On the last two rows above it reads
what `best` reads, as the estimates are the trouble there, and it takes about as long, as the time goes into
counting for them.

`uct` is UCT (Kocsis and Szepesvari 2006) over the order itself, as SkinnerDB (Trummer et al. 2019) uses it for
join orders, but one order to a run. A query asked again grows a tree of "after these clauses, that one": each
run walks down it by UCB1 (the same `choose`), adds a node, finishes as greedy would, and writes what it read to
the nodes it passed. A run that costs over 4 times what the best order cost (3000 at least) is given up and the
best order runs instead. A filter runs as soon as it can, and after the first clause one that shares a variable
goes before one that would multiply the rows. Only top-level clauses are searched; the ordered read for `:limit`
keeps greedy.

On a query of nine clauses in the bench, greedy reads 802 500 index entries, `rank` 965, and `uct` 185 after 200
runs. Those 200 runs together read 793 435, about what one greedy run reads alone. Where every order reads about
the same (the triangles) it finds nothing. On the small queries of the table above, 200 runs read 10 to 60% more
than 200 greedy runs: the price of trying. Its first three runs are greedy's too.

The tree is in memory, with the rest that is learned, and grown again when it holds 4096 nodes.

## Leapfrog Triejoin (a trial)

With the cargo feature `leapfrog`, `RUST_KHANA_PLAN=leapfrog` joins a query one variable at a time instead of one
clause at a time (Veldhuizen 2014): each pattern that names the variable gives its values sorted, and they are
intersected by seeking past one another. It takes patterns with a written attribute, comparisons and collection
inputs; `not`, `or-join`, a variable attribute and the ordered read for `:limit` go the ordinary way. It is
written in Rust; the sara planner orders only what falls back and, while learning, decides when it runs.

It needs a third index, `aev` (attribute, entity, value): every write keeps it too, and it is made again from
`ave` each time a file is opened, as a build without the feature does not keep it.

Index entries read and time (the same made-up data; a seek or a lookup counts as one):

| query | greedy | leapfrog |
|---|---|---|
| follow triangles, 40 000 edges | 1 641 230, 252 ms | 948 128, 390 ms |
| few members who post a lot, a tag | 40010, 5 ms | 123, 0.2 ms |
| nine clauses | 802 500, 112 ms | 2091, 2.5 ms |
| two tags, one author | 3280, 0.8 ms | 1841, 1.3 ms |
| late posts of a team | 297, 0.2 ms | 892, 0.6 ms |
| small joins | 30 to 120 | 42 to 262, up to three times the time |

It is much better where greedy starts from the wrong end. On the triangles the nested loops, which ask for an edge
by its one key, take less time though they look at more; on small joins they take less too.

## What it does not do

The in-memory `open`; rules; aggregates other than `count`, `count-distinct`, `sum`, `avg`, `min`, `max`;
`(min n ?x)`; a pull pattern given as a variable; `:keys`; `or` (there is `or-join`); functions other than
comparisons; lookup refs; uuidv7 ids, tempids and `#inst` values; an attribute with a NUL in its name. These answer `not implemented`.

Not checked: the process killed in the middle of writes, concurrency beyond what hosigraph's tests do, speed
and memory against khana-rkt. The on-disk format is its own.

## Comparing with khana-rkt

`compare/compare.rkt` sends one request log to two khanas and compares the answers. `compare/edge.py` writes
the hand-made requests. Each side reads one request a line, tab-separated, arguments and answers in base64:
`open-file h path schema ids readers existed`, `op h request`, `close h` (the door of `khana/embed.rkt`).
Sets, maps and the rows of a query without `:order-by` are compared in any order; two errors are the same
answer, and a unique-constraint refusal must also read the same.

```sh
python3 -I khana-rs/compare/edge.py > /tmp/edge     # its files are under /edge; compare.rkt moves them
K=$PWD/legacy/khana-rkt/khana    # compiled: raco make, and the store built with cargo
racket khana-rs/compare/compare.rkt $K /tmp/edge "racket $PWD/khana-rs/compare/serve-rkt.rkt $K" \
  $PWD/khana-rs/target/release/rust-khana
```
