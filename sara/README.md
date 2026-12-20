# hosigraph in sara (trial)

[sara](https://github.com/sara-panna/sara-lang) is a small language for writing pure rules: functions that read and write no files.
**You do not need it to use or build hosigraph.** Read this if you want to change a rule.

| Directory | What it holds |
|---|---|
| `hosi/` | the rules, their specification, and their tests |
| `gen/` | C and Haskell made from the carry rule; committed, so a build needs no sara compiler |
| `bridge/` | a separate check of calling the rules from Haskell |

A trial of writing the pure parts of hosigraph in [sara](https://github.com/sara-panna/sara-lang).
It follows the Lean model in `spec/Hosigraph`: each Core and Impl file has a sara file next to the same name.
The tests give the same result on stage0 (`isara`) and through `sara2c` + a C compiler.

The library's carry is decided by `hosi/impl/carry.sara` (cabal flag `sara-rules`, on; its C and Haskell are
committed in `gen/`, made again with `generate.sh`, and CI checks they match). Nothing else here is used by the
library; [bridge/](bridge/README.md) is a separate check of the rules called from Haskell.

With the default flags the three are one program: **Haskell does the IO** (the log, chunks, threads),
**sara decides**, **Rust keeps "now"** (`../khana-rs/`). Only the carry is decided in sara; a write is still checked
and folded by the khana. IO, the store on disk, threads and FFI stay where they are.

## Files

| Lean | sara | What it holds |
|---|---|---|
| Core/Summary.lean | hosi/core/summary.sara | Summary (one, mul, of), run, pair, ofStep (a fold as a summary) |
| Core/History.lean | hosi/core/history.sara | grows? (P1: only append at the end), take, skip |
| Core/Store.lean | hosi/core/store.sara | Store (empty, absorb, read), absorbAll, build, direct, chunks (Merge) |
| Core/Kept.lean | hosi/core/kept.sara | Kept (log, st, folded), init, write, writeUncertain, catchUp, caughtUp?, inv? |
| Core/Lattice.lean | hosi/core/lattice.sara | catchUpFrom, idem? |
| (none) | hosi/impl/carry.sara | carryKeep: which events a carry keeps, from khana.sara's Lww and holds? (the flag `sara-rules`) |
| (none) | hosi/impl/cell.sara | The rules for one fact, on Ints only: stamps, joinPart, holdsOne / holdsMany, keepsLeft. khana.sara and registry.sara use them; `sara2c --lib` makes them callable from Haskell |
| (none) | hosi/core/tree3.sara | A balanced (AVL) tree keyed by three Ints: tput, tget?, tpairs, ofSorted, and unionWith (merge two trees, combining equal keys) |
| Spec/Basic.lean | hosi/spec/basic.sara | Card, Schema, Op, idAttr |
| Spec/Khana.lean | hosi/spec/khana.sara | step, fold (the reference for correctness) |
| Impl/Event.lean | hosi/impl/event.sara | Ev (DoOp, Erase), record (seq, Ev), opsOf, stampFrom, seqs? |
| Impl/Khana.lean | hosi/impl/khana.sara | Lww (max of Cell), cellOf, lwwS, holds? (slotMax), khanaS |
| Impl/Erase.lean | hosi/impl/erase.sara | Ids (union), erasedS, visible, query? |
| Impl/Registry.lean | hosi/impl/registry.sara | pick, First, firstOf, regS, registryS |
| Impl/Hosi.lean | hosi/impl/hosi.sara | hosiS, idOnce, Hosi (kept, next), writeH, uncertainH, recover, ready?, answer?, resolve? |
| Impl/Lattice.lean | hosi/impl/lattice.sara | recoverFrom |
| Impl/Merge.lean | hosi/impl/merge.sara | oneValued, worldA, worldB (a conflict example) |

The Lean functions Lww, Ids and First are kept as a tree (core/tree3.sara) of only the entries that differ from the default:
`Tree (Int | Int)` for Lww (key: entity, attribute, value; the cell holds the sequence numbers) and for First (key: public id), and `Tree ()` for Ids (key: entity).
They have no type name of their own, because in stage0 `type Lww := Tree …` would make a new, unrelated type.
Joining two of them (Lww: max, First: pick, Ids: union) is `unionWith`: row by row when one side is much smaller, otherwise a linear merge and one balanced build.
Equality does not depend on the shape of the tree (lwwEq?, idsEq?, firstEq?, and sameSet? in hosi/check.sara).
A lookup or a put is O(log n), so folding n events is O(n log n) (131,072 events: about 1 s).

## Tests

- hosi/tests/core.sara: run_append, pair_run, foldl_eq, Kept's Inv, a negative folded is refused, catchUp, catchUpFrom 0, absorbing again breaks under addition, cover, grows
- hosi/tests/hosi.sara: answers, lww_correct, idOnce refuses / lets the same entity through, writeUncertain then recover, Ready needs next ≥ 1, recover_from_start, rebuild_cover, resolves, snapshot, merge laws, collide

- hosi/tests/tree.sara: tree shape and order (ascending, descending, scrambled), replace, slotMax against a plain scan, join (row by row, linear, and the dispatcher), First (pick's three cases) and Ids (union, visible, equality) against list answers

Every entry is `Up ()` when it holds.

```bash
# Put std (saralib-std/std) and hosi (this folder's hosi) under one SARALIB folder
SARALIB=/path/to/lib isara.exe sara/hosi/tests/hosi.sara
SARALIB=/path/to/lib sara2c.exe sara/hosi/tests/hosi.sara -o hosi.c && cc -std=c2x hosi.c -o hosi && ./hosi
```

Checked on 2026-12-17 with saralib-std main (78e30bb) and cotta main (18e7140).
