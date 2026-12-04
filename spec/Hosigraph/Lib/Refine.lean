/-
# Impl is the truth, up to internal steps (CSLib)

Two labelled transition systems, on CSLib's `LTS`:

* the truth (`truthLTS`): a log and its next seq.  A write that the rule allows (read on the views of the log)
  appends; one it does not is refused.  Nothing else happens.
* the implementation (`implLTS`): a `Hosi` over any `Store`.  A write is checked on the caught-up store, then
  logged and absorbed (`accept`), or logged and not absorbed (`uncertain`: the store failed, or it is not known);
  a refusal changes nothing; and `recover`, an internal step (τ), catches the store up.

`impl_weakBisim`: they are weakly bisimilar (CSLib's `IsWeakBisimulation`), related by "same log, same next seq,
the `Hosi` invariant".  So from outside, a write that ends uncertain and is recovered later is a write; recovery
is invisible; and the implementation can do whatever the truth can, after recovering, and nothing it cannot.
What a reader sees on a caught-up store is the views of the truth's log (`observe`).
-/
import Hosigraph.Impl.Hosi
import Cslib.Foundations.Semantics.LTS.Bisimulation

namespace Impl
open Cslib Spec Core

/-- What is seen from outside: a write, a refusal, or nothing (τ). -/
inductive Act
  | write (ev : Ev)
  | refuse (ev : Ev)
  | τ

instance : HasTau Act := ⟨.τ⟩

/-- The truth: the log, and the next seq. -/
structure Truth where
  log : List Rec
  next : Nat

/-- The truth's steps: an allowed write appends, a refused one changes nothing. -/
def truthLTS (r : Rule) : LTS Truth Act where
  Tr t μ t' := match μ with
    | .write ev => r (hosiS.run t.log) ev ∧ t' = ⟨t.log ++ [(t.next, ev)], t.next + 1⟩
    | .refuse ev => ¬ r (hosiS.run t.log) ev ∧ t' = t
    | .τ => False

variable {V : Store hosiS}

/-- The implementation's steps. -/
inductive ImplTr (r : Rule) : Hosi V → Act → Hosi V → Prop
  | accept (h : Hosi V) (ev : Ev) : h.kept.CaughtUp → r (V.read h.kept.st) ev →
      ImplTr r h (.write ev) ⟨h.kept.write (h.next, ev), h.next + 1⟩
  | uncertain (h : Hosi V) (ev : Ev) : h.kept.CaughtUp → r (V.read h.kept.st) ev →
      ImplTr r h (.write ev) (h.writeUncertain ev)
  | refuse (h : Hosi V) (ev : Ev) : h.kept.CaughtUp → ¬ r (V.read h.kept.st) ev → ImplTr r h (.refuse ev) h
  | recover (h : Hosi V) : ImplTr r h .τ h.recover

def implLTS (V : Store hosiS) (r : Rule) : LTS (Hosi V) Act := ⟨ImplTr r⟩

/-- Related: the same log and next seq, and the implementation keeps its invariant. -/
def Rel (h : Hosi V) (t : Truth) : Prop := h.Inv ∧ h.kept.log = t.log ∧ h.next = t.next

/-- On a caught-up store, a reader sees the views of the truth's log. -/
theorem observe {h : Hosi V} {t : Truth} (hr : Rel h t) (hc : h.kept.CaughtUp) : V.read h.kept.st = hosiS.run t.log := by
  rw [Hosi.read_ready ⟨hr.1, hc⟩, hr.2.1]

theorem rel_recover {h : Hosi V} {t : Truth} (hr : Rel h t) : Rel h.recover t :=
  ⟨(Hosi.recover_ready hr.1).1, hr.2.1, hr.2.2⟩

theorem recover_caughtUp (h : Hosi V) : h.recover.kept.CaughtUp := Kept.catchUp_caughtUp _

/-- One recovery, as a run of internal steps. -/
theorem recover_τ (r : Rule) (h : Hosi V) : (implLTS V r).τSTr h h.recover :=
  Relation.ReflTransGen.single (ImplTr.recover h)

theorem rel_accept {h : Hosi V} {t : Truth} (hr : Rel h t) (hc : h.kept.CaughtUp) (ev : Ev) :
    Rel ⟨h.kept.write (h.next, ev), h.next + 1⟩ ⟨t.log ++ [(t.next, ev)], t.next + 1⟩ := by
  refine ⟨⟨Kept.write_inv hr.1.1 hc _, Hosi.seqs_snoc hr.1 ev, Nat.le_add_left 1 h.next⟩, ?_, ?_⟩
  · show h.kept.log ++ [(h.next, ev)] = _; rw [hr.2.1, hr.2.2]
  · show h.next + 1 = _; rw [hr.2.2]

theorem rel_uncertain {h : Hosi V} {t : Truth} (hr : Rel h t) (ev : Ev) :
    Rel (h.writeUncertain ev) ⟨t.log ++ [(t.next, ev)], t.next + 1⟩ := by
  refine ⟨Hosi.uncertain_inv hr.1 ev, ?_, ?_⟩
  · show h.kept.log ++ [(h.next, ev)] = _; rw [hr.2.1, hr.2.2]
  · show h.next + 1 = _; rw [hr.2.2]

/-- The implementation and the truth are weakly bisimilar. -/
theorem impl_weakBisim (V : Store hosiS) (r : Rule) : LTS.IsWeakBisimulation (implLTS V r) (truthLTS r) Rel := by
  apply LTS.IsSWBisimulation.isWeakBisimulation
  intro h t hr μ
  refine ⟨fun h' hs => ?_, fun t' hs => ?_⟩
  · -- the implementation steps; the truth follows with at most one step
    cases hs with
    | accept ev hc hok =>
      refine ⟨_, .tr .refl (show (truthLTS r).Tr t (.write ev) _ from ⟨?_, rfl⟩) .refl, rel_accept hr hc ev⟩
      rwa [← observe hr hc]
    | uncertain ev hc hok =>
      refine ⟨_, .tr .refl (show (truthLTS r).Tr t (.write ev) _ from ⟨?_, rfl⟩) .refl, rel_uncertain hr ev⟩
      rwa [← observe hr hc]
    | refuse ev hc hno =>
      refine ⟨t, .tr .refl (show (truthLTS r).Tr t (.refuse ev) t from ⟨?_, rfl⟩) .refl, hr⟩
      rwa [← observe hr hc]
    | recover => exact ⟨t, .refl, rel_recover hr⟩
  · -- the truth steps; the implementation recovers, then takes the same step
    have hr' := rel_recover hr
    have hc := recover_caughtUp h
    cases μ with
    | write ev =>
      obtain ⟨hok, rfl⟩ := hs
      rw [← observe hr' hc] at hok
      exact ⟨_, .tr (recover_τ r h) (ImplTr.accept _ ev hc hok) .refl, rel_accept hr' hc ev⟩
    | refuse ev =>
      obtain ⟨hno, rfl⟩ := hs
      rw [← observe hr' hc] at hno
      exact ⟨_, .tr (recover_τ r h) (ImplTr.refuse _ ev hc hno) .refl, hr'⟩
    | τ => exact hs.elim

/-- A fresh hosi is weakly bisimilar to the empty truth. -/
theorem init_weakBisimilar (V : Store hosiS) (r : Rule) :
    LTS.WeakBisimilarity (implLTS V r) (truthLTS r) (Hosi.init V) ⟨[], 1⟩ :=
  ⟨Rel, ⟨Hosi.init_ready.1, rfl, rfl⟩, impl_weakBisim V r⟩

end Impl
