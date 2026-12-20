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
| `learn` | tries both on a query and keeps the one that read less (below) |
| `rust` | the Rust greedy planner |

`cargo run --release --features sara-plan --example plan_bench` runs the same queries under each. Index entries
read, on 2026-12-20 (made-up data, the last two chosen to show where each planner goes wrong):

| query | greedy | best |
|---|---|---|
| five ordinary joins | 41 to 3280 | the same, and slower |
| few members who post a lot, a tag | 20015 | 150 |
| few members who post once, a tag | 21 | 300 |

`best` is not better as it stands. Its estimate takes 50 rows for a value bound earlier, whatever the attribute,
and counting for the estimate costs more time than a small query does (1.5 to 7 ms against 0.3 ms). So `greedy`
stays the default.

`learn` runs a query greedy the first time and `best` the second, then uses whichever looked at fewer index
entries (every 64th run the other one again, as the data may have changed; `choose` in plan.sara). The orders are
remembered, so they are not made again. In the table above it ends at the smaller number every time, after paying
the larger one once. It is kept in memory only, and by query text: inputs that would want different orders share
one.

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
