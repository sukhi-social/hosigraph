module

/-
  The search reads a compiled spec only through its shape: mark and option counts, the option layout, the letter-level
  options and the restriction. `checkSplit` compiles its spec over a placeholder system, since the system it explores is
  known only at the end. The proofs compare it with the spec compiled over the final table's snapshot, which differs
  only in edge readings the search never consults.

  Defines:
  - `SameShape`: two compiled specs agree on every field the search reads

  Proves:
  - `sameShape_of`: specs compiled from the same conjuncts and marks have the same shape
  - `SameShape.streettPopF`, `.streettOpsP`, `.regionOf`, `.letterBits`, `.atBits`: what the search uses agrees on specs
    of the same shape
  - `SameShape.expandWithOptsOfStep`, `.keptExpandWithOptsOfStep`: so do the shipped expansions
-/
public import Lasso.ModelCheck
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP
import all Lasso.Fairness.StreettOptsProduct

public section

namespace Lasso.InternNat

open Lasso

variable {State : Type u} {L : Type w}

/-- Two compiled specs that agree on every field the search reads. -/
structure SameShape (cs₁ cs₂ : CompiledSpec State L) : Prop where
  numMarks : cs₁.numMarks = cs₂.numMarks
  letterOptions : cs₁.letterOptions = cs₂.letterOptions
  optMarkBase : cs₁.optMarkBase = cs₂.optMarkBase
  optMarkMask : cs₁.optMarkMask = cs₂.optMarkMask
  conjunctStart : cs₁.conjunctStart = cs₂.conjunctStart
  numOptions : cs₁.numOptions = cs₂.numOptions
  numOptMarks : cs₁.numOptMarks = cs₂.numOptMarks
  restrict : cs₁.restrict = cs₂.restrict

namespace SameShape

variable {cs₁ cs₂ : CompiledSpec State L}

private theorem optionLive (h : SameShape cs₁ cs₂) : Lasso.optionLive cs₁ = Lasso.optionLive cs₂ := by
  funext ms o
  simp only [Lasso.optionLive, h.optMarkMask]

private theorem optionAvailable (h : SameShape cs₁ cs₂) :
    Lasso.optionAvailable cs₁ = Lasso.optionAvailable cs₂ := by
  funext ra ms o
  simp only [Lasso.optionAvailable, h.optionLive]

private theorem selectOne (h : SameShape cs₁ cs₂) (ra ms hi : Nat) :
    ∀ o, Lasso.selectOne cs₁ ra ms o hi = Lasso.selectOne cs₂ ra ms o hi := by
  intro o
  induction o using Lasso.selectOne.induct cs₁ ra ms hi with
  | case1 o ho hav =>
    rw [Lasso.selectOne.eq_def cs₁, Lasso.selectOne.eq_def cs₂, ← h.optionAvailable]
    simp [ho, hav]
  | case2 o ho hav ih =>
    rw [Lasso.selectOne.eq_def cs₁, Lasso.selectOne.eq_def cs₂, ← h.optionAvailable]
    simp [ho, hav, ih]
  | case3 o ho =>
    rw [Lasso.selectOne.eq_def cs₁, Lasso.selectOne.eq_def cs₂]
    simp [ho]

private theorem liveOptionsIn (h : SameShape cs₁ cs₂) (ms hi : Nat) :
    ∀ o acc, Lasso.liveOptionsIn cs₁ ms o hi acc = Lasso.liveOptionsIn cs₂ ms o hi acc := by
  intro o acc
  induction o, acc using Lasso.liveOptionsIn.induct cs₁ ms hi with
  | case1 o acc ho ih =>
    rw [Lasso.liveOptionsIn.eq_def cs₁, Lasso.liveOptionsIn.eq_def cs₂, ← h.optionLive]
    simp only [ho, ite_true]
    exact ih
  | case2 o acc ho =>
    rw [Lasso.liveOptionsIn.eq_def cs₁, Lasso.liveOptionsIn.eq_def cs₂]
    simp [ho]

private theorem selectCommitted (h : SameShape cs₁ cs₂) (bits ra ms hi : Nat) :
    ∀ o, Lasso.selectCommitted cs₁ bits ra ms o hi = Lasso.selectCommitted cs₂ bits ra ms o hi := by
  intro o
  induction o using Lasso.selectCommitted.induct cs₁ bits ra ms hi with
  | case1 o ho hav =>
    rw [Lasso.selectCommitted.eq_def cs₁, Lasso.selectCommitted.eq_def cs₂, ← h.optionAvailable]
    simp [ho, hav]
  | case2 o ho hav ih =>
    rw [Lasso.selectCommitted.eq_def cs₁, Lasso.selectCommitted.eq_def cs₂, ← h.optionAvailable]
    simp only [ho, hav, ite_true, ite_false, Bool.false_eq_true]
    exact ih
  | case3 o ho =>
    rw [Lasso.selectCommitted.eq_def cs₁, Lasso.selectCommitted.eq_def cs₂]
    simp [ho]

private theorem selectPref (h : SameShape cs₁ cs₂) :
    Lasso.selectPref cs₁ = Lasso.selectPref cs₂ := by
  funext bits ra ms o hi
  simp only [Lasso.selectPref, h.selectCommitted, h.selectOne]

private theorem selectFrom (h : SameShape cs₁ cs₂) (bits ra ms : Nat) :
    ∀ i sel, Lasso.selectFrom cs₁ bits ra ms i sel = Lasso.selectFrom cs₂ bits ra ms i sel := by
  intro i sel
  induction i, sel using Lasso.selectFrom.induct cs₁ bits ra ms with
  | case1 i sel hi ih =>
    rw [Lasso.selectFrom.eq_def cs₁, Lasso.selectFrom.eq_def cs₂, ← h.selectPref, ← h.conjunctStart]
    simp only [hi, ite_true]
    exact ih
  | case2 i sel hi =>
    rw [Lasso.selectFrom.eq_def cs₁, Lasso.selectFrom.eq_def cs₂, ← h.conjunctStart]
    simp [hi]

private theorem firstUnsatFrom (h : SameShape cs₁ cs₂) (bits ra ms : Nat) :
    ∀ i, Lasso.firstUnsatFrom cs₁ bits ra ms i = Lasso.firstUnsatFrom cs₂ bits ra ms i := by
  intro i
  induction i using Lasso.firstUnsatFrom.induct cs₁ bits ra ms with
  | case1 i hi hsel ih =>
    rw [Lasso.firstUnsatFrom.eq_def cs₁, Lasso.firstUnsatFrom.eq_def cs₂, ← h.conjunctStart,
      ← h.selectOne]
    simp only [hi, hsel, ite_true]
    exact ih
  | case2 i hi hsel hany =>
    rw [Lasso.firstUnsatFrom.eq_def cs₁, Lasso.firstUnsatFrom.eq_def cs₂, ← h.conjunctStart,
      ← h.selectOne]
    simp [hi, hsel, hany]
  | case3 i hi hsel hany =>
    rw [Lasso.firstUnsatFrom.eq_def cs₁, Lasso.firstUnsatFrom.eq_def cs₂, ← h.conjunctStart,
      ← h.selectOne, ← h.liveOptionsIn]
    simp [hi, hsel, hany]
  | case4 i hi =>
    rw [Lasso.firstUnsatFrom.eq_def cs₁, Lasso.firstUnsatFrom.eq_def cs₂, ← h.conjunctStart]
    simp [hi]

private theorem scanLiveF [BEq State] [Hashable State] (h : SameShape cs₁ cs₂)
    (li : Std.HashMap State Nat) (ls : Array (Array State)) (lopts : Array (Array Nat)) (lo fm : Nat) :
    ∀ i ra ms, Lasso.scanLiveF cs₁ li ls lopts lo fm i ra ms = Lasso.scanLiveF cs₂ li ls lopts lo fm i ra ms := by
  intro i ra ms
  induction i, ra, ms using Lasso.scanLiveF.induct cs₁ li ls lopts lo fm with
  | case1 i ra ms hi hc =>
    rw [Lasso.scanLiveF.eq_def cs₁, Lasso.scanLiveF.eq_def cs₂]
    simp [hi, hc]
  | case2 i ra ms hi hc ra' ms' heq ih =>
    rw [Lasso.scanLiveF.eq_def cs₁, Lasso.scanLiveF.eq_def cs₂, ← h.numOptions]
    simp only [hi, hc, dite_true, Bool.false_eq_true, ite_false, heq]
    exact ih
  | case3 i ra ms hi =>
    rw [Lasso.scanLiveF.eq_def cs₁, Lasso.scanLiveF.eq_def cs₂]
    simp [hi]

theorem scanFrameF [BEq State] [Hashable State] (h : SameShape cs₁ cs₂) :
    Lasso.scanFrameF cs₁ = Lasso.scanFrameF cs₂ := by
  funext li ls lopts lo
  simp only [Lasso.scanFrameF, h.scanLiveF, h.numOptMarks, h.numOptions]

theorem firstUnsatisfied (h : SameShape cs₁ cs₂) :
    Lasso.firstUnsatisfied cs₁ = Lasso.firstUnsatisfied cs₂ := by
  funext bits ra ms
  exact h.firstUnsatFrom bits ra ms 0

theorem selectedOptions (h : SameShape cs₁ cs₂) :
    Lasso.selectedOptions cs₁ = Lasso.selectedOptions cs₂ := by
  funext bits ra ms
  exact h.selectFrom bits ra ms 0 #[]

/-- POP reads only the shape of its spec. -/
theorem streettPopF [Inhabited State] [BEq State] [Hashable State] (h : SameShape cs₁ cs₂) (cr : Nat) :
    Lasso.streettPopF cs₁ cr = Lasso.streettPopF cs₂ cr := by
  funext aux step
  unfold Lasso.streettPopF
  rw [h.scanFrameF, h.firstUnsatisfied, h.selectedOptions, h.numMarks]

/-- So the positional Streett operations are the same structure. -/
theorem streettOpsP [Inhabited State] [BEq State] [Hashable State] [LawfulBEq State]
    [LawfulHashable State] (h : SameShape cs₁ cs₂) (cr : Nat) :
    Lasso.streettOpsP cs₁ cr = Lasso.streettOpsP cs₂ cr := by
  unfold Lasso.streettOpsP
  rw [h.streettPopF cr, h.numMarks]

private theorem regionFrom (h : SameShape cs₁ cs₂) (bits : Nat) (l : L) :
    ∀ o, Lasso.regionFrom cs₁ bits l o = Lasso.regionFrom cs₂ bits l o := by
  intro o
  induction o using Lasso.regionFrom.induct cs₁ with
  | case1 o ho ih =>
    rw [Lasso.regionFrom.eq_def cs₁, Lasso.regionFrom.eq_def cs₂, ← h.numOptions, ← h.letterOptions]
    simp only [ho, dite_true, ih]
  | case2 o ho =>
    rw [Lasso.regionFrom.eq_def cs₁, Lasso.regionFrom.eq_def cs₂, ← h.numOptions]
    simp [ho]

theorem regionOf (h : SameShape cs₁ cs₂) : Lasso.regionOf cs₁ = Lasso.regionOf cs₂ := by
  funext bits l
  exact h.regionFrom bits l 0

private theorem letterBitsFrom (h : SameShape cs₁ cs₂) (l : L) :
    ∀ o acc, Lasso.letterBitsFrom cs₁ l o acc = Lasso.letterBitsFrom cs₂ l o acc := by
  intro o acc
  induction o, acc using Lasso.letterBitsFrom.induct cs₁ l with
  | case1 o acc ho opt acc' ih =>
    rw [Lasso.letterBitsFrom.eq_def cs₁, Lasso.letterBitsFrom.eq_def cs₂]
    simp only [← h.letterOptions, ← h.numOptions, ← h.optMarkBase, ho, dite_true]
    exact ih
  | case2 o acc ho =>
    rw [Lasso.letterBitsFrom.eq_def cs₁, Lasso.letterBitsFrom.eq_def cs₂, ← h.letterOptions]
    simp [ho]

theorem letterBits (h : SameShape cs₁ cs₂) :
    CompiledSpec.letterBits cs₁ = CompiledSpec.letterBits cs₂ := by
  funext l
  simp only [CompiledSpec.letterBits, h.restrict, h.letterBitsFrom]

theorem atBits [BEq State] (h : SameShape cs₁ cs₂) (b : Nat) : SameShape (cs₁.atBits b) (cs₂.atBits b) :=
  ⟨h.numMarks, h.letterOptions, h.optMarkBase, h.optMarkMask, h.conjunctStart, h.numOptions,
    h.numOptMarks, by show Lasso.regionOf cs₁ b = Lasso.regionOf cs₂ b; rw [h.regionOf]⟩

end SameShape

private theorem onEdgesIn_marks_size [BEq State] (spec : RStreettSpec State L) (r : L → Bool)
    (opt : StreettOption L) : (opt.onEdgesIn spec r).marks.size = opt.marks.size := by
  simp [StreettOption.onEdgesIn]

/-- Compiling two specs with the same conjuncts and marks gives the same shape, whatever their graphs. -/
theorem sameShape_of [BEq State] [Hashable State] (spec₁ spec₂ : RStreettSpec State L) (h₁ : spec₁.numMarks = spec₂.numMarks)
    (h₂ : spec₁.conjuncts = spec₂.conjuncts) :
    SameShape (CompiledSpec.of spec₁) (CompiledSpec.of spec₂) := by
  refine ⟨h₁, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp only [CompiledSpec.of, CompiledSpec.ofAt, onEdgesIn_marks_size, h₂]


/-- The shipped expansions read a compiled spec only through `numOptions` and `letterBits`. -/
theorem SameShape.expandWithOptsOfStep {α : Type u} {SysState : Type v} [BEq α] [Hashable α]
    [BEq SysState] [Hashable SysState] {cs₁ cs₂ : CompiledSpec (SysState × Nat) (Std.HashSet α)}
    (h : SameShape cs₁ cs₂) (tgba : TGBA α) (sysStep : LSys.StepFn α SysState) :
    TGBAProduct.expandWithOptsOfStep tgba sysStep cs₁ = TGBAProduct.expandWithOptsOfStep tgba sysStep cs₂ := by
  funext p
  simp only [TGBAProduct.expandWithOptsOfStep, TGBAProduct.optBitsFor, TGBAProduct.fusedExpandWithOpts,
    h.numOptions, h.letterBits]

theorem SameShape.keptExpandWithOptsOfStep {α : Type u} {SysState : Type v} [BEq α] [Hashable α]
    [BEq SysState] [Hashable SysState] {cs₁ cs₂ : CompiledSpec (SysState × Nat) (Std.HashSet α)}
    (h : SameShape cs₁ cs₂) (tgba : TGBA α) (sysStep : LSys.StepFn α SysState) :
    TGBAProduct.keptExpandWithOptsOfStep tgba sysStep cs₁ =
      TGBAProduct.keptExpandWithOptsOfStep tgba sysStep cs₂ := by
  funext keep p
  simp only [TGBAProduct.keptExpandWithOptsOfStep, TGBAProduct.optBitsFor,
    TGBAProduct.fusedExpandWithOpts, h.numOptions, h.letterBits]

end Lasso.InternNat
