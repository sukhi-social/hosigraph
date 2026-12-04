/-
# A recursive view: who reaches whom by follows (DBSP)

A view that is not a fold of one change at a time: the people one reaches by following, following, ... (the
transitive closure of the follow facts, with each person reaching themself).  It is DBSP's recursive query
`closure` over the follow edges of the khana, and DBSP's theorems say how to keep it:

* `reach_seminaive`: semi-naive evaluation (each round joins only the paths found in the round before) gives
  the same as the naive one, which joins all paths every round.
* `reach_incremental`: kept write by write: the change to who-reaches-whom after each write is DBSP's optimised
  incremental closure (`incremental_closure_opt`) of the change to the follow edges, and the follow edges'
  change is the khana's change, filtered and projected (`Views.delta`, linear).  No rebuild from all follows.
-/
import Hosigraph.Views.Incremental
import DBSP.RecursiveExample

namespace Views
open Spec DBSP ZSet

/-- The follow edges in the khana: `(u, w)` for each fact `(u, follows, w)`. -/
def followEdges (follows : Attr) (K : Z[Key]) : Z[Edge Nat] :=
  ZSet.map (fun k : Key => (k.1, k.2.2)) (ofAttr follows K)

theorem followEdges_add (follows : Attr) (x y : Z[Key]) :
    followEdges follows (x + y) = followEdges follows x + followEdges follows y := by
  simp only [followEdges, ofAttr_add, map_linear]

/-- Who reaches whom. -/
noncomputable def reach (follows : Attr) (K : Z[Key]) : Z[Edge Nat] := closure (followEdges follows K)

theorem reach_seminaive (follows : Attr) (K : Z[Key]) :
    closure_seminaive (followEdges follows K) = reach follows K := by
  rw [closure_efficient_ok]; rfl

/-- Kept write by write, from the khana's changes. -/
theorem reach_incremental (follows : Attr) (s : Schema) (ops : List Op) :
    D (lifting (reach follows) (khana s ops)) =
      incremental_closure_opt (lifting (followEdges follows) (deltas s ops)) := by
  have he := maintained (lifting (followEdges follows)) (lifting_lti _ (followEdges_add follows)) s ops
  have : lifting (reach follows) (khana s ops) = lifting closure (lifting (followEdges follows) (khana s ops)) :=
    rfl
  rw [this, he, incremental_closure_opt_ok, incremental_unfold]

end Views
