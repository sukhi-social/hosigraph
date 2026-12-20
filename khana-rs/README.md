# khana-rs

hosigraph's khana in Rust, on redb: a trial beside khana-rkt, **off by default**.

`librust_khana.so` has the same four C functions as khana-rkt's host (`khr_start`, `khr_call`, `khr_call_reply`,
`khr_free`, see `src/ffi.rs`), so `KhanaRacket` talks to it unchanged, with no Racket in the program. The paths
given in `RacketPaths` are not looked at.

```sh
cargo build --release --manifest-path khana-rs/Cargo.toml
cabal build -f khana-rust --extra-lib-dirs=$PWD/khana-rs/target/release hosigraph:test:spec
LD_LIBRARY_PATH=$PWD/khana-rs/target/release HOSIGRAPH_KHANA_RKT=$PWD/khana-rkt HOSIGRAPH_TEST_ONLY='[rkt]' \
  "$(cabal list-bin -f khana-rust --extra-lib-dirs=$PWD/khana-rs/target/release hosigraph:test:spec)"
```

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
counted for every query: that made the small queries' planning 3 to 20 times faster with the same orders. The
attribute's average rows for a value was tried in place of the 50 and left out: where one author had 3000 posts
and the others 20, `best` went from 3280 reads to 121 680.

`learn` runs a query once each under `greedy`, `best`, `rank` and (with its feature) `leapfrog`, and then picks by
UCB1 (Auer, Cesa-Bianchi and Fischer 2002), the rule UCT uses at each node of its tree; here the tree is one node
and the planners are its arms (`choose` in plan.sara). The score is the least reads of any planner over this one's,
plus half of `sqrt(log2 runs / times run)`: the one that reads least is used nearly always, a close one often, a
far one now and then. The orders are remembered, and made again every 64th run. It is kept in memory only, and by
query text: inputs that would want different orders share one. It counts index entries, not time: a seek of
`leapfrog` takes several times as long as a row of a scan.

In the bench, with both features, it ends at or near the smallest of the reads: 128 where greedy reads 40010. Reads
are not time, though: on the triangles it settles on 1 225 368 reads in 340 ms where greedy takes 1 641 230 in
250 ms. The first runs pay for the trying.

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
the nodes it passed. A run that reads over 4 times what the best order read (1000 at least) is given up and the
best order runs instead. A filter runs as soon as it can, and after the first clause one that shares a variable
goes before one that would multiply the rows. Only top-level clauses are searched; the ordered read for `:limit`
keeps greedy.

On a query of nine clauses in the bench, greedy reads 802 500 index entries, `rank` 965, and `uct` 185 after 200
runs. Those 200 runs together read 784 846, about what the first one, greedy's order, reads alone. Where every
order reads about the same (the triangles) it finds nothing. On the small queries of the table above, 200 runs
read 10 to 45% more than 200 greedy runs: the price of trying. The tree is in memory, by query text, and grown again every 4096 runs.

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
K=$PWD/khana-rkt/khana    # compiled: raco make, and the store built with cargo
racket khana-rs/compare/compare.rkt $K /tmp/edge "racket $PWD/khana-rs/compare/serve-rkt.rkt $K" \
  $PWD/khana-rs/target/release/rust-khana
```
