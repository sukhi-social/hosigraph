/-
# Public ids: resolved through the khana

The public API names an entity by a public id: the value of its identity attribute.  The store resolves it to
its own id through the khana (a lookup ref).  For the present that is right.  For history it is not: the khana
forgets an identity once its fact is deleted, while the events still hold every event of that entity.  So a
question about the truth (history) depends on the cache (the khana).

Resolving from the events instead is stable: once an id resolves, it does so in every later world that has only
grown.
-/
import Hosigraph.Spec.Reader

namespace Spec

abbrev PubId := Val

/-- The identity attribute. -/
def idAttr : Attr := 0

/-- Through the khana (what the code does). -/
def Resolves (f : Facts) (p : PubId) (e : EId) : Prop := f e idAttr p = true

/-- Through the events. -/
def ResolvesHist (ops : List Op) (p : PubId) (e : EId) : Prop := OpOf.create e idAttr p ∈ ops

theorem resolvesHist_grows {w w' : World} (hg : Grows w w') {p : PubId} {e : EId}
    (h : ResolvesHist w.events p e) : ResolvesHist w'.events p e :=
  hg.subset h

/-- An entity whose identity was deleted: its history is in the events, and the khana no longer finds it. -/
theorem khana_forgets :
    ∃ (s : Schema) (ops : List Op) (p : PubId) (e : EId),
      ResolvesHist ops p e ∧ ¬ Resolves (fold s ops) p e := by
  refine ⟨⟨fun _ => .one⟩, [.create 0 idAttr 5, .delete 0 idAttr 5], 5, 0, by simp [ResolvesHist], ?_⟩
  simp [Resolves, fold, step, idAttr, List.foldl]

end Spec
