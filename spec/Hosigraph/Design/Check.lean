/-
# Design 1: the events decide what may be written; nothing is cut back

Today the log is written first and the khana checks after (unique identities, the schema); a refused batch is cut
back out of the log, which is then not append-only, and the cut moves no generation.

Here a rule is a predicate on *the events so far* and the next event.  A rule that looks only at the present
(the fold) is one, and the khana answers it at once when it is caught up (`Ready.check_iff`).  The write checks
first, on a `Ready`, and only then logs.  So:

* the log only grows (`Write.grows`): there is no cut, and readers may read the tail past their cut too;
* every event in the log was allowed by the ones before it (`Write.lawful`);
* the khana's own transaction cannot refuse (its `step` is total): it can only fail as an operation, and then
  `catchUp` folds the event.  A backend that refuses a lawful event breaks its law (Spec.Backend), a bug, not a
  refusal.
-/
import Hosigraph.Design.Ready
import Hosigraph.Spec.PublicId

namespace Spec.Design
open Spec

/-- A log in which each event was allowed by those before it. -/
inductive Lawful (ok : List Op → Op → Prop) : List Op → Prop
  | nil : Lawful ok []
  | snoc {ops : List Op} {o : Op} : Lawful ok ops → ok ops o → Lawful ok (ops ++ [o])

/-- A rule on the present: the facts folded so far, and the next event. -/
abbrev Check := Facts → Op → Prop

/-- The same rule, on the events. -/
def Check.onEvents (s : Schema) (c : Check) : List Op → Op → Prop := fun ops o => c (fold s ops) o

/-- A caught-up khana answers a rule on the events. -/
theorem Ready.check_iff (h : Ready) (c : Check) (o : Op) :
    c h.1.khana o ↔ c.onEvents h.1.schema h.1.world.events o := by
  simp [Check.onEvents, h.khana_eq]

/-- A write: checked on the khana first; logged only if allowed. -/
inductive Write (c : Check) : Ready → Ready → Prop
  | accept (h : Ready) (o : Op) : c h.1.khana o → Write c h (h.write o)
  | refuse (h : Ready) (o : Op) : ¬ c h.1.khana o → Write c h h

/-- No cut: a write only grows the log. -/
theorem Write.grows {c : Check} {h h' : Ready} (hw : Write c h h') : Grows h.1.world h'.1.world := by
  cases hw with
  | accept o _ => exact ⟨[o], by simp [Ready.write, Hosi.write]⟩
  | refuse => exact List.prefix_refl _

/-- Every event in the log was allowed when it was written. -/
theorem Write.lawful {c : Check} {h h' : Ready} (hw : Write c h h')
    (hl : Lawful (c.onEvents h.1.schema) h.1.world.events) :
    Lawful (c.onEvents h'.1.schema) h'.1.world.events := by
  cases hw with
  | accept o hc =>
    simp only [Ready.write, Hosi.write, World.events_append]
    exact .snoc hl ((h.check_iff c o).1 hc)
  | refuse => exact hl

/-! An example rule: a public id (a value of the identity attribute) held by one entity at a time. -/

def idFree : Check
  | f, .create e a v => a = idAttr → ∀ e', f e' idAttr v = true → e' = e
  | _, .delete _ _ _ => True

end Spec.Design
