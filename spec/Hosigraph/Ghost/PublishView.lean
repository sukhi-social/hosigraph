/-
# The published view itself, and `writeMany` (Iris, HeapLang)

Ghost.Publish published a number.  Here the location holds the view itself: `view n`, any encoding of the view
of the first `n` events (for hosigraph, `F.run (H.take n)` for the history `H`).  One writer (it owns the counter's
whole fraction, `ccounter γf 1 n`: it knows the published count exactly) publishes with one store; readers load
without a lock.  The invariant: the location holds `view n`, `n` is a commit point, and `n` is in both the
writer's counter and the readers' monotone counter.

* `publish_spec`: `writeMany` of `k` events is one store of `view (n + k)`; the count jumps by `k`.
* `readView_spec`: a reader gets `view n` for a commit point `n` at or after any it knew.  So a reader never sees
  part of a `writeMany` (only commit points are ever stored), and never goes back.
* `batchCommit`, `read_is_batch_cut`: with the commit points the ends of the `writeMany` batches that wrote the
  history, what a reader gets is the view of the history cut at the end of a whole batch.
-/
import Iris.HeapLang.Lib.Counter
import Hosigraph.Hole.Fold

namespace Ghost.PublishView
open Iris HeapLang BI ProgramLogic ORA OFE Auth Counter

local stepindex Nat

variable {hlc : HasLC} {GF : BundledGFunctors} [HeapLangGS hlc GF] [MCounterG GF] [CCounterG GF]
variable (N : Namespace) (view : Nat → Val) (commit : Nat → Prop)
local bi (IProp GF)

/-- The published view: the location holds `view n` for a commit point `n`. -/
abbrev pubInv (γm γf : GName) (l : Loc) : IProp GF := iprop%
  ∃ n : Nat, mcounterAuth γm n ∗ ccounterAuth γf n ∗ l ↦ some (view n) ∗ ⌜commit n⌝

/-- The writer publishes `k` more events with one store. -/
theorem publish_spec (γm γf : GName) (l : Loc) (n k : Nat) (hc : commit (n + k)) :
    {{ inv N (pubInv view commit γm γf l) ∗ ccounter γf 1 n ∗ mcounterFrag γm n }}
      hl(#l ← v(&(view (n + k))))
    {{ RET hl_val(#()); ccounter γf 1 (n + k) ∗ mcounterFrag γm (n + k) }} := by
  iintro %Φ ⟨#Hinv, Hw, Hm⟩ Hφ
  iinv Hinv with ⟨%c, >HAm, >HAf, >Hl, -⟩ Hclose
  icombine HAf Hw gives %Hv
  have hcn : c = n := FracAuth.agree Hv
  subst hcn
  wp_store
  icombine HAm Hm gives %Hvm
  imod iOwn_update_op (a' := op (●F (c + k)) (◯F{1} (c + k))) $$ [$HAf $Hw] with ⟨HAf, Hw⟩
  · exact FracAuth.update (CommMonoidLike.leftCancelAdd_local_update (by grind))
  imod iOwn_update_op
      (a' := (((● MaxNat.ofNat (c + k)) • (◯ MaxNat.ofNat (c + k))) : Auth MaxNat)) $$ [$HAm $Hm] with ⟨HAm, Hm⟩
  · exact auth_update (MaxNat.local_update (by grind [auth_both_valid_discrete.mp Hvm, MaxNat.inc_iff]))
  imod Hclose $$ [HAm HAf Hl] with -
  · inext; iexists (c + k); iframe; ipureintro; exact hc
  imodintro
  iapply Hφ
  iframe

/-- A reader loads the view: a commit point, at or after any it knew. -/
theorem readView_spec (γm γf : GName) (l : Loc) (j : Nat) :
    {{ inv N (pubInv view commit γm γf l) ∗ mcounterFrag γm j }} hl(!#l)
    {{ w, RET w; ∃ n : Nat, ⌜w = view n ∧ j ≤ n ∧ commit n⌝ ∗ mcounterFrag γm n }} := by
  iintro %Φ ⟨#Hinv, Hm⟩ Hφ
  iinv Hinv with ⟨%c, >HAm, >HAf, >Hl, >%hc⟩ Hclose
  wp_load
  icombine HAm Hm gives %Hv
  imod iOwn_update_op
      (a' := (((● MaxNat.ofNat c) • (◯ MaxNat.ofNat c)) : Auth MaxNat)) $$ [$HAm $Hm] with ⟨HAm, Hm⟩
  · exact auth_update (MaxNat.local_update (by simp))
  imod Hclose $$ [HAm HAf Hl] with -
  · inext; iexists c; iframe; ipureintro; exact hc
  imodintro
  iapply Hφ
  iexists c
  iframe Hm
  ipureintro
  exact ⟨rfl, by grind [auth_both_valid_discrete.mp Hv, MaxNat.inc_iff], hc⟩

/-! ## For hosigraph: commit points are the ends of `writeMany` batches -/

/-- The batches written so far have these sizes; a commit point is the end of some number of them. -/
def batchCommit (ks : List Nat) (n : Nat) : Prop := ∃ i ≤ ks.length, n = (ks.take i).sum

theorem batchCommit_zero (ks : List Nat) : batchCommit ks 0 := ⟨0, Nat.zero_le _, by simp⟩

/-- Publishing the next batch whole is publishing at a commit point. -/
theorem batchCommit_next (ks : List Nat) (i : Nat) (hi : i < ks.length) :
    batchCommit ks ((ks.take i).sum + ks[i]) :=
  ⟨i + 1, hi, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
    List.sum_singleton]⟩

/-- The view a reader gets is the view of the history cut at the end of a whole batch: with `H` the history the
batches `ks` wrote (`ks.sum = H.length`), a commit point `n` is the end of the first `i` batches, it lies within
`H`, and `H.take n` holds exactly those batches' `n` events. -/
theorem read_is_batch_cut {E : Type} (F : Spec.Hole.Fold E) (H : List E) (ks : List Nat)
    (hH : ks.sum = H.length) {n : Nat} (hc : batchCommit ks n) :
    ∃ i ≤ ks.length, n = (ks.take i).sum ∧ n ≤ H.length ∧ (H.take n).length = n ∧
      F.run (H.take n) = F.run (H.take (ks.take i).sum) := by
  obtain ⟨i, hi, rfl⟩ := hc
  have hle : (ks.take i).sum ≤ H.length := by
    rw [← hH, ← List.take_append_drop i ks, List.sum_append]; simp
  exact ⟨i, hi, rfl, hle, by simp [hle], rfl⟩

end Ghost.PublishView
