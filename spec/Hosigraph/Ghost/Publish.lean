/-
# The published view, read without a lock (Iris, HeapLang)

khana-rkt-main, "In the writer's process": "at each commit the writer publishes the view in one `IORef`, and a
reader reads it without the lock".  In HeapLang, the published view is one location holding the number of
events it has folded, which only grows: the writer publishes the next with `Counter.incr` (a CAS), a reader reads
with a plain load (`Counter.read`).  With Iris's monotone counter (an authoritative `MaxNat` in an invariant):

* `readTwice_spec`: a reader that reads twice, with writers running beside it, never sees the view go back.
* `publish_spec`: a publish moves every reader's lower bound up by one.
* `view_extends`: and so (P1, Ghost.Prefix) the view a reader folds the second time extends the first:
  `F.run (h.take a)` then `F.run (h'.take b)` with `a ≤ b` and `h <+: h'` are cuts of one history.
-/
import Iris.HeapLang.Lib.Counter
import Hosigraph.Ghost.Prefix

namespace Ghost.Publish
open Iris HeapLang BI ProgramLogic Counter

local stepindex Nat

/-- A reader reads the published view twice. -/
def readTwice : Val := hl_val%
  λ l, let a := &read l; let b := &read l; (a, b)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapLangGS hlc GF] [MCounterG GF] (N : Namespace)
local bi (IProp GF)

/-- Reading twice, the second read is never behind the first, nor behind what the reader knew. -/
theorem readTwice_spec (l : Loc) (j : Nat) :
    {{ mcounter (GF := GF) N l j }} hl(&readTwice #l)
      {{ (a b : Nat), RET hl_val((#a, #b)); ⌜j ≤ a ∧ a ≤ b⌝ }} := by
  iintro %Φ Hc Hφ
  wp_lam
  wp_apply read_mono_spec $$ Hc with %a ⟨%ha, Hc⟩
  wp_pures
  wp_apply read_mono_spec $$ Hc with %b ⟨%hb, -⟩
  wp_pures
  iapply Hφ
  ipureintro
  exact ⟨ha, hb⟩

/-- A publish: every reader's lower bound goes up by one. -/
theorem publish_spec (l : Loc) (n : Nat) :
    {{ mcounter (GF := GF) N l n }} hl(&incr #l) {{ RET hl_val(#()); mcounter N l (n + 1) }} :=
  incr_mono_spec N l n

end

theorem take_take_extends {E : Type} {h h' : List E} (hg : h <+: h') {a b : Nat} (hab : a ≤ b)
    (ha : a ≤ h.length) : (h'.take b).take a = h.take a := by
  obtain ⟨t, rfl⟩ := hg
  rw [List.take_take, Nat.min_eq_left hab, List.take_append_of_le_length ha]

/-- The two views a reader folds are cuts of one history, the second at or after the first. -/
theorem view_extends {E : Type} (F : Spec.Hole.Fold E) {h h' : List E} (hg : h <+: h') {a b : Nat}
    (hab : a ≤ b) (ha : a ≤ h.length) :
    h.take a <+: h'.take b ∧ F.run ((h'.take b).take a) = F.run (h.take a) := by
  rw [take_take_extends hg hab ha]
  exact ⟨take_take_extends hg hab ha ▸ List.take_prefix a (h'.take b), rfl⟩

end Ghost.Publish
