# DBSP theory, ported to Lean 4

Upstream: https://github.com/tchajed/database-stream-processing-theory, commit
fb6ff4416108710448ccd87473c5513c1a1179ea (Lean 3, mathlib 3). Licensed under BSD-2-Clause, copyright
VMware (see LICENSE and NOTICE).

This is a manual port to Lean 4.36.0 and Mathlib v4.36.0. Statements follow the Lean 3 source; the
notation changes are listed at the head of each file (`↑↑f` is `lifting f`, `z⁻¹` is `delay`, `Q^Δ` is
`incremental Q`, `∫` is `stream_elim`). File map:

| Lean 3            | Lean 4                          |
|-------------------|---------------------------------|
| stream            | DBSP/Stream.lean                |
| operators         | DBSP/Operators.lean             |
| linear            | DBSP/Linear.lean                |
| incremental       | DBSP/Incremental.lean           |
| circuits          | DBSP/Circuits.lean              |
| zset              | DBSP/ZSet.lean                  |
| relational        | DBSP/Relational.lean            |
| relational_incremental | DBSP/RelationalIncremental.lean |
| aggregation       | DBSP/Aggregation.lean           |
| ordering          | DBSP/Ordering.lean              |
| stream_elim       | DBSP/StreamElim.lean            |
| recursive         | DBSP/Recursive.lean             |
| relational_example | DBSP/RelationalExample.lean    |
| recursive_example | DBSP/RecursiveExample.lean      |

Where the port departs from the Lean 3 proof structure:

- `circuits`: the circuit type is indexed by bundled groups (`Grp`), so `denote` is structural recursion.
- `relational_example`: the optimised query `Vopt` is written out and proved equal on bags, in place of the
  `sig`/`same` device that let tactics discover it.
- `recursive_example`: the loop body is named (`closure_body`); `join_double_incremental1` is folded into the
  proof of `join_double_incremental_ok`.
- `stream_elim`: the `example` sketching that `stream_elim` has no incremental version (two `sorry`s) is left out.

No `sorry` remains; the main theorems use only `propext`, `Classical.choice` and `Quot.sound`.
