/-
# Design 3: public ids resolved from the events

Today a public id is resolved through the khana, which forgets an identity once its fact is deleted, so the
history of that entity can no longer be found by its public id.

Here the registry is a second fold of the events: a public id goes to the entity it was first given to, and is
never forgotten (a delete leaves it).  The rule that goes with it: a public id is never given to another entity,
even after a delete.  Then

* the registry finds exactly what the events say (`registry_iff`);
* once found, always found, in every later world (`registry_grows`): history needs no khana;
* the present asks the registry, then the khana whether the identity still holds (`resolveNow`).

The registry is a fold like the khana, so it can live in the khana's store (a table that is only inserted into),
under the same `folded` and the same transaction.
-/
import Hosigraph.Design.Check
import Hosigraph.Spec.PublicId

namespace Spec.Design
open Spec

def Registry := PubId → Option EId

def Registry.empty : Registry := fun _ => none

def Registry.step (r : Registry) : Op → Registry
  | .create e a p => fun q => if a = idAttr ∧ r p = none ∧ q = p then some e else r q
  | .delete _ _ _ => r

def registry (ops : List Op) : Registry := ops.foldl Registry.step Registry.empty

/-- The rule: a public id is given to one entity, ever. -/
def idOnce : List Op → Op → Prop
  | ops, .create e a p => a = idAttr → registry ops p = none ∨ registry ops p = some e
  | _, .delete _ _ _ => True

theorem Registry.step_keeps (r : Registry) (o : Op) {p : PubId} {e : EId} (h : r p = some e) :
    r.step o p = some e := by
  cases o with
  | create e' a q =>
    simp only [Registry.step]
    split
    · next hc => obtain ⟨-, hn, rfl⟩ := hc; simp_all
    · exact h
  | delete => exact h

theorem registry_snoc (ops : List Op) (o : Op) : registry (ops ++ [o]) = (registry ops).step o := by
  simp [registry, List.foldl_append]

theorem foldl_keeps (ops : List Op) (r : Registry) {p : PubId} {e : EId} (h : r p = some e) :
    (ops.foldl Registry.step r) p = some e := by
  induction ops generalizing r with
  | nil => exact h
  | cons o os ih => exact ih _ (r.step_keeps o h)

/-- Once found, found for ever. -/
theorem registry_append (ops more : List Op) {p : PubId} {e : EId} (h : registry ops p = some e) :
    registry (ops ++ more) p = some e := by
  simpa [registry, List.foldl_append] using foldl_keeps more _ h

theorem registry_grows {w w' : World} (hg : Grows w w') {p : PubId} {e : EId}
    (h : registry w.events p = some e) : registry w'.events p = some e := by
  obtain ⟨t, ht⟩ := hg; rw [← ht]; exact registry_append _ _ h

/-- What the registry finds was given by an event. -/
theorem foldl_found (ops : List Op) (r : Registry) {p : PubId} {e : EId}
    (h : (ops.foldl Registry.step r) p = some e) : r p = some e ∨ OpOf.create e idAttr p ∈ ops := by
  induction ops generalizing r with
  | nil => exact .inl h
  | cons o os ih =>
    rcases ih _ h with h1 | h1
    · cases o with
      | create e' a q =>
        simp only [Registry.step] at h1
        split at h1
        · next hc => obtain ⟨rfl, -, rfl⟩ := hc; cases h1; exact .inr (by simp)
        · exact .inl h1
      | delete => exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

/-- In a lawful log, the registry finds exactly the entity the events gave the id to. -/
theorem registry_iff {ops : List Op} (hl : Lawful idOnce ops) (p : PubId) (e : EId) :
    registry ops p = some e ↔ ResolvesHist ops p e := by
  constructor
  · intro h
    rcases foldl_found ops _ h with h1 | h1
    · simp [Registry.empty] at h1
    · exact h1
  · intro hm
    induction hl with
    | nil => simp [ResolvesHist] at hm
    | @snoc ops o _ ho ih =>
      rw [registry_snoc]
      simp only [ResolvesHist, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact Registry.step_keeps _ _ (ih hm)
      · simp only [idOnce, forall_const] at ho
        simp only [Registry.step]
        rcases ho with hn | hs
        · simp [hn]
        · simp [hs]

/-- The present: the registry's entity, if its identity still holds. -/
def resolveNow (r : Registry) (f : Facts) (p : PubId) : Option EId :=
  match r p with
  | some e => if f e idAttr p = true then some e else none
  | none => none

/-- The entity of `Spec.khana_forgets` is still found by its public id. -/
example : registry [.create 0 idAttr 5, .delete 0 idAttr 5] 5 = some 0 := by
  simp [registry, Registry.step, Registry.empty, idAttr, List.foldl]

end Spec.Design
