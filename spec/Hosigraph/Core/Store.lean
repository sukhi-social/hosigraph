/-
# A view kept in a store

A store keeps a view.  It may keep anything (indexes, a table, a B-tree); `read` says what that means as an
element of the view's monoid, and is never computed.  One law: absorbing an event multiplies by it.  Then a store
built from events reads their summary (`read_build`), whatever the store is.

A store that can also merge two of itself (`Merge`), for a commutative view, can be built in pieces on as many
threads as there are and the pieces merged, in any grouping and order (`Merge.chunks`).
-/
import Hosigraph.Core.Summary

namespace Core

variable {E : Type}

structure Store (S : Summary E) where
  St : Type
  empty : St
  absorb : St → E → St
  read : St → S.M
  read_empty : read empty = 1
  read_absorb : ∀ st e, read (absorb st e) = read st * S.of e

namespace Store
variable {S : Summary E} (V : Store S)

def absorbAll (st : V.St) (es : List E) : V.St := es.foldl V.absorb st

theorem read_absorbAll (st : V.St) (es : List E) : V.read (V.absorbAll st es) = V.read st * S.run es := by
  induction es generalizing st with
  | nil => simp [absorbAll]
  | cons e es ih =>
    show V.read (V.absorbAll (V.absorb st e) es) = _
    rw [ih, V.read_absorb, S.run_cons, mul_assoc]

theorem absorbAll_append (st : V.St) (xs ys : List E) :
    V.absorbAll st (xs ++ ys) = V.absorbAll (V.absorbAll st xs) ys := by
  simp [absorbAll, List.foldl_append]

def build (es : List E) : V.St := V.absorbAll V.empty es

theorem read_build (es : List E) : V.read (V.build es) = S.run es := by
  rw [build, read_absorbAll, V.read_empty, one_mul]

/-- The store that keeps the monoid element itself. -/
def direct (S : Summary E) : Store S := ⟨S.M, 1, fun m e => m * S.of e, id, rfl, fun _ _ => rfl⟩

/-- A store that can merge two of itself. -/
structure Merge (V : Store S) where
  merge : V.St → V.St → V.St
  read_merge : ∀ a b, V.read (merge a b) = V.read a * V.read b

/-- Chunks built alone, merged: the summary of all the events, in any grouping and order. -/
theorem Merge.chunks {V : Store S} (m : Merge V) (comm : S.Comm) {es : List E} (chunks : List (List E))
    (h : es.Perm chunks.flatten) : V.read ((chunks.map V.build).foldr m.merge V.empty) = S.run es := by
  rw [S.run_perm comm h, S.run_flatten]
  clear h
  induction chunks with
  | nil => exact V.read_empty
  | cons c cs ih => rw [List.map_cons, List.foldr_cons, m.read_merge, ih, V.read_build]; rfl

end Store
end Core
