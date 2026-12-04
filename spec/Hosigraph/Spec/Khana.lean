/-
# The khana: the present, folded from the events

The khana answers "what holds now".  It is a left fold of the events, one `step` each: so it is a cache of
the truth, and any khana that equals the fold is as good as any other (the backends, see Backend.lean).
-/
import Hosigraph.Spec.Basic

namespace Spec

/-- Which facts hold. -/
abbrev Facts := EId → Attr → Val → Bool

def Facts.empty : Facts := fun _ _ _ => false

/-- One event, applied.  A create of a one-valued attribute replaces its value; a delete ends exactly the fact
it names. -/
def step (s : Schema) (f : Facts) : Op → Facts
  | .create e a v => fun e' a' v' =>
      if e' = e ∧ a' = a then (v' == v || (decide (s.card a = .many) && f e' a' v')) else f e' a' v'
  | .delete e a v => fun e' a' v' =>
      if e' = e ∧ a' = a ∧ v' = v then false else f e' a' v'

/-- The khana that a list of events makes. -/
def fold (s : Schema) (ops : List Op) : Facts := ops.foldl (step s) Facts.empty

theorem fold_append (s : Schema) (xs ys : List Op) :
    fold s (xs ++ ys) = ys.foldl (step s) (fold s xs) := by
  simp [fold, List.foldl_append]

theorem fold_snoc (s : Schema) (xs : List Op) (o : Op) :
    fold s (xs ++ [o]) = step s (fold s xs) o := by
  simp [fold_append]

end Spec
