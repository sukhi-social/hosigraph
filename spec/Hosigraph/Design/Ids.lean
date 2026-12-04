/-
# Design 4: one operation type, over the kind of id

Today the public API and `Hosigraph.Internal.Raw` each have their own operation types.  Here there is one,
`OpOf R`: the public API speaks `OpOf PubId`, the store `OpOf EId` (= `Op`).  Going from one to the other is
`traverse` with the registry; back is `map`.  Every function on operations that does not look at the ids is
written once, for every `R`.
-/
import Hosigraph.Design.Registry

namespace Spec.OpOf
variable {R S T : Type}

theorem map_id (o : OpOf R) : o.map id = o := by cases o <;> rfl

theorem map_map (f : R → S) (g : S → T) (o : OpOf R) : (o.map f).map g = o.map (g ∘ f) := by
  cases o <;> rfl

/-- Change the ids, where each may fail to be found. -/
def traverse (g : R → Option S) : OpOf R → Option (OpOf S)
  | .create e a v => (g e).map (fun e' => .create e' a v)
  | .delete e a v => (g e).map (fun e' => .delete e' a v)

theorem traverse_some (g : R → S) (o : OpOf R) : o.traverse (some ∘ g) = some (o.map g) := by
  cases o <;> rfl

/-- What does not look at ids is the same whatever the ids are. -/
def attr : OpOf R → Attr
  | .create _ a _ | .delete _ a _ => a

theorem attr_map (f : R → S) (o : OpOf R) : (o.map f).attr = o.attr := by cases o <;> rfl

end Spec.OpOf

namespace Spec.Design
open Spec

/-- The public API's operation, made the store's. -/
def resolveOp (r : Registry) : OpOf PubId → Option Op := OpOf.traverse r

/-- And back: with `back` the registry's inverse, the store's operation names the public ids it was given. -/
theorem resolveOp_back (r : Registry) (back : EId → PubId) (hb : ∀ p e, r p = some e → back e = p)
    {o : OpOf PubId} {o' : Op} (h : resolveOp r o = some o') : o'.map back = o := by
  cases o with
  | create p a v =>
    simp only [resolveOp, OpOf.traverse, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h; simp [OpOf.map, hb p e he]
  | delete p a v =>
    simp only [resolveOp, OpOf.traverse, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h; simp [OpOf.map, hb p e he]

end Spec.Design
