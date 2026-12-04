/-
# Hole 2: a view that is a monoid

Some views do not need the events in one line.  When a view maps each event to an element of a monoid and
multiplies (`Summary`), then

* the events can be cut anywhere and the pieces' views multiplied (`run_flatten`).  This is what sealing is: a
  chunk's index is its piece, computed once when it is sealed, and never again (the chunk filter, the MPHF);
* every summary is a fold (`toFold`), so Hole 1's contracts hold for it too;
* when the monoid is commutative, the order of the events does not matter at all (`run_perm`): fold them newest
  first (Backfill.hs), chunk by chunk in any order, region by region, on two machines and merge.

Filled here: which entities a list of events speaks of (`seen`), what a chunk's filter approximates.  Not filled,
and this is the hole waiting in another world: *is the khana itself a commutative summary?*  Backfill.hs says it
nearly is ("an older event never overrides a newer one": last-writer-wins by seq, a semilattice).  If the khana
is made one, by keeping each fact's seq, it can be rebuilt in parallel, chunk by chunk, region by region, and two
worlds can be merged; nothing above would change.
-/
import Hosigraph.Hole.Fold
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

namespace Spec.Hole
open Spec

structure Summary (E : Type) where
  M : Type
  [mon : Monoid M]
  of : E → M

attribute [instance] Summary.mon

namespace Summary
variable {E : Type}

def run (S : Summary E) (es : List E) : S.M := (es.map S.of).prod

theorem run_append (S : Summary E) (xs ys : List E) : S.run (xs ++ ys) = S.run xs * S.run ys := by
  simp [run]

/-- Sealed chunks: each chunk's summary, made once, multiplied. -/
theorem run_flatten (S : Summary E) (chunks : List (List E)) :
    S.run chunks.flatten = (chunks.map S.run).prod := by
  induction chunks with
  | nil => simp [run]
  | cons c cs ih => simp [run_append, ih]

def toFold (S : Summary E) : Fold E := ⟨S.M, 1, fun m e => m * S.of e⟩

theorem toFold_run (S : Summary E) (es : List E) : S.toFold.run es = S.run es := by
  unfold Fold.run run
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [ih]; rfl

/-- In a commutative monoid, any order of the events. -/
theorem run_perm (S : Summary E) (comm : ∀ a b : S.M, a * b = b * a) {xs ys : List E} (h : xs.Perm ys) :
    S.run xs = S.run ys := by
  let _ : CommMonoid S.M := { (inferInstance : Monoid S.M) with mul_comm := comm }
  exact (h.map S.of).prod_eq

/-- Newest first gives the same (Backfill.hs), for a commutative summary. -/
theorem run_reverse (S : Summary E) (comm : ∀ a b : S.M, a * b = b * a) (xs : List E) :
    S.run xs.reverse = S.run xs :=
  S.run_perm comm (List.reverse_perm xs)

end Summary

/-! A filler: which entities the events speak of. -/

def OpOf.eid {R : Type} : OpOf R → R
  | .create e _ _ | .delete e _ _ => e

/-- A set of entities, under union. -/
def Seen := EId → Bool

instance : CommMonoid Seen where
  mul a b := fun e => a e || b e
  one := fun _ => false
  mul_assoc a b c := funext fun e => Bool.or_assoc (a e) (b e) (c e)
  one_mul a := funext fun e => Bool.false_or (a e)
  mul_one a := funext fun e => Bool.or_false (a e)
  mul_comm a b := funext fun e => Bool.or_comm (a e) (b e)

def seen : Summary Op := ⟨Seen, fun o e => e == OpOf.eid o⟩

theorem seen_any_order {xs ys : List Op} (h : xs.Perm ys) : seen.run xs = seen.run ys :=
  seen.run_perm (fun a b => funext fun e => Bool.or_comm (a e) (b e)) h

end Spec.Hole
