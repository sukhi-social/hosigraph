module

/-
  The core's search runs in lockstep with the shipped one over a snapshot. For any table `F` the run's tables grow into,
  each expansion the core makes is the shipped expansion over `snap sysStep F`, so the core's drivers take the same
  steps on the same `StreettAuxF` as the shipped `…P` drivers over that snapshot.

  Defines:
  - `ExpandOK`: what the lockstep needs of an expansion
  - `Inv`: the invariant the core carries through a search

  Proves:
  - `expandWithOptsOfStep_congr`, `keptExpandWithOptsOfStep_congr`: the shipped expansions read the step function only
    at the source
  - `expand_spec`, `keptExpand_spec`: one expansion of the core is the shipped expansion over any later snapshot
  - `dfsGoM_lockstep`, `dfsFromRootM_lockstep`, `genericDFSGoM_lockstep`, `streettRunM_lockstep`,
    `candidateRunM_lockstep`, `pruneLoopM_lockstep`: each driver returns what its `…P` counterpart returns over the
    snapshot
  - `checkSplit_empty`: a branch that reports `.empty n` is the shipped branch reporting `.empty n` over the snapshot of
    the table it ends with
  - `checkSplit_found`: a branch that reports a lasso is the shipped branch reporting the same lasso over the snapshot
    of the table it ends with

  Sections:
  - The shipped expansions read the step function only at the source
  - One expansion of the core is the shipped expansion over any later snapshot
  - The drivers in lockstep
  - One branch: the core's verdict is the shipped route's over the final snapshot
-/

public import Lasso.InternNat.Table
public import Lasso.InternNat.AuxAll
public import Lasso.InternNat.Shape
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Lasso.SCC.StreettPruneFastP

public section

namespace Lasso.InternNat

variable {α : Type u} [BEq α] [Hashable α]

/-! ## The shipped expansions read the step function only at the source -/

theorem expandWithOptsOfStep_congr {SysState : Type v} [BEq SysState] [Hashable SysState] (tgba : TGBA α)
    {f g : LSys.StepFn α SysState} (cs : CompiledSpec (SysState × Nat) (Std.HashSet α)) (p : SysState × Nat)
    (h : f p.1 = g p.1) :
    TGBAProduct.expandWithOptsOfStep tgba f cs p = TGBAProduct.expandWithOptsOfStep tgba g cs p := by
  unfold TGBAProduct.expandWithOptsOfStep
  rw [h]

theorem keptExpandWithOptsOfStep_congr {SysState : Type v} [BEq SysState] [Hashable SysState] (tgba : TGBA α)
    {f g : LSys.StepFn α SysState} (cs : CompiledSpec (SysState × Nat) (Std.HashSet α))
    (keep : Std.HashSet α → Bool) (p : SysState × Nat) (h : f p.1 = g p.1) :
    TGBAProduct.keptExpandWithOptsOfStep tgba f cs keep p
      = TGBAProduct.keptExpandWithOptsOfStep tgba g cs keep p := by
  unfold TGBAProduct.keptExpandWithOptsOfStep
  rw [h]

/-- A successor of the shipped expansion is a step's target, paired with an automaton target. -/
theorem mem_expandWithOptsOfStep {SysState : Type v} [BEq SysState] [Hashable SysState] [LawfulBEq SysState] (tgba : TGBA α)
    (f : LSys.StepFn α SysState) (cs : CompiledSpec (SysState × Nat) (Std.HashSet α)) (p v : SysState × Nat)
    (hv : v ∈ (TGBAProduct.expandWithOptsOfStep tgba f cs p).1) :
    ∃ st ∈ LSys.totalize (fun s => (f s).1) p.1, st.2 = v.1 := by
  have hf : f = fun s => ((f s).1, (f s).2) := rfl
  have hc := congrArg Prod.fst
    (TGBAProduct.expandWithOpts_coherent tgba (fun s => (f s).1) (fun s => (f s).2) cs p)
  rw [hf, TGBAProduct.expandWithOptsOfStep_eq] at hv
  simp only at hc
  rw [hc, TGBAProduct.getSuccessors_mem_iff] at hv
  obtain ⟨st, hst, -, -, -, h1, -⟩ := hv
  exact ⟨st, hst, h1⟩

/-- Likewise for the restricted expansion. -/
theorem mem_keptExpandWithOptsOfStep {SysState : Type v} [BEq SysState] [Hashable SysState] [LawfulBEq SysState] (tgba : TGBA α)
    (f : LSys.StepFn α SysState) (cs : CompiledSpec (SysState × Nat) (Std.HashSet α))
    (keep : Std.HashSet α → Bool) (p v : SysState × Nat)
    (hv : v ∈ (TGBAProduct.keptExpandWithOptsOfStep tgba f cs keep p).1) :
    ∃ st ∈ LSys.totalize (fun s => (f s).1) p.1, st.2 = v.1 := by
  have hf : f = fun s => ((f s).1, (f s).2) := rfl
  have hc := congrArg Prod.fst
    (TGBAProduct.keptExpandWithOpts_coherent tgba (fun s => (f s).1) (fun s => (f s).2) cs keep p)
  rw [hf, TGBAProduct.keptExpandWithOptsOfStep_eq] at hv
  simp only at hc
  rw [hc, TGBAProduct.keptSuccs_eq, TGBAProduct.keptSteps, ← TGBAProduct.keptSuccsFrom,
    TGBAProduct.keptSuccsFrom] at hv
  rw [TGBAProduct.succsFrom_mem_iff] at hv
  obtain ⟨st, hst, -, -, -, h1, -⟩ := hv
  exact ⟨st, (Array.mem_filter.mp hst).1, h1⟩

/-! ## One expansion of the core is the shipped expansion over any later snapshot -/

section Spec

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

/-- An expanded state's steps on the snapshot, totalized, lead to ids of the table. -/
theorem peek_targets_lt (sysStep : LSys.StepFn α σ) {t : IdTable σ} (ht : t.Indexed) {i : Nat}
    (he : t.Expanded sysStep i) :
    ∀ st ∈ LSys.totalize (fun j => (snap sysStep t j).1) i, st.2 < t.states.size := by
  obtain ⟨s, hs, hst⟩ := he
  have hi := Array.getElem?_eq_some_iff.mp hs
  intro st hmem
  rw [LSys.mem_totalize] at hmem
  split at hmem
  · rw [hmem]; exact hi.1
  · simp only [snap, internSys, hi.1, dite_true, hi.2] at hmem
    obtain ⟨st', hst', rfl⟩ := Array.mem_map.mp hmem
    obtain ⟨j, hj⟩ := hst st' hst'
    simp [Std.HashMap.getD_eq_getD_getElem?, hj, IdTable.Indexed.lt ht hj]

/-- One expansion at a valid id: the table stays a bijection and grows, the id is expanded, every successor is a
valid id, and on any later table the expansion is the shipped one over that table's snapshot. -/
theorem expand_spec (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α))
    (st : St (IdTable σ)) (hst : st.table.Indexed) (d : Vertex) (hd : d.1 < st.table.states.size) :
    (expand (internSys sysStep) tgba cs st d).2.table.Indexed ∧
    st.table.Extends (expand (internSys sysStep) tgba cs st d).2.table ∧
    (expand (internSys sysStep) tgba cs st d).2.table.Expanded sysStep d.1 ∧
    (∀ v ∈ (expand (internSys sysStep) tgba cs st d).1.1.1,
      v.1 < (expand (internSys sysStep) tgba cs st d).2.table.states.size) ∧
    ∀ F : IdTable σ, F.Indexed → (expand (internSys sysStep) tgba cs st d).2.table.Extends F →
      (expand (internSys sysStep) tgba cs st d).1.1
        = TGBAProduct.expandWithOptsOfStep tgba (snap sysStep F) cs d := by
  rcases st with ⟨table, calls⟩
  obtain ⟨hI, hE, hX, hP⟩ := step_spec sysStep table hst d.1 hd
  rcases hR : (internSys sysStep).step table d.1 with ⟨r, t'⟩
  rw [hR] at hI hE hX hP
  simp only at hI hE hX hP
  simp only [expand, St.load, hR]
  refine ⟨hI, hE, hX, ?_, ?_⟩
  · intro v hv
    obtain ⟨st', hst', hv1⟩ := mem_expandWithOptsOfStep tgba (fun _ => r) cs d v hv
    rw [← hv1]
    have htot : LSys.totalize (fun _ => r.1) d.1 = LSys.totalize (fun j => (snap sysStep t' j).1) d.1 := by
      simp [LSys.totalize, hP, snap]
    rw [htot] at hst'
    exact peek_targets_lt sysStep hI hX st' hst'
  · intro F hF hF'
    apply expandWithOptsOfStep_congr
    show r = (internSys sysStep).peek F d.1
    rw [hP]
    exact peek_stable sysStep hI hF hF' hX

/-- The same for the restricted expansion the prune uses. -/
theorem keptExpand_spec (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α))
    (st : St (IdTable σ)) (hst : st.table.Indexed) (keep : Std.HashSet α → Bool) (d : Vertex)
    (hd : d.1 < st.table.states.size) :
    (keptExpand (internSys sysStep) tgba cs st keep d).2.table.Indexed ∧
    st.table.Extends (keptExpand (internSys sysStep) tgba cs st keep d).2.table ∧
    (keptExpand (internSys sysStep) tgba cs st keep d).2.table.Expanded sysStep d.1 ∧
    (∀ v ∈ (keptExpand (internSys sysStep) tgba cs st keep d).1.1,
      v.1 < (keptExpand (internSys sysStep) tgba cs st keep d).2.table.states.size) ∧
    ∀ F : IdTable σ, F.Indexed → (keptExpand (internSys sysStep) tgba cs st keep d).2.table.Extends F →
      (keptExpand (internSys sysStep) tgba cs st keep d).1
        = TGBAProduct.keptExpandWithOptsOfStep tgba (snap sysStep F) cs keep d := by
  rcases st with ⟨table, calls⟩
  obtain ⟨hI, hE, hX, hP⟩ := step_spec sysStep table hst d.1 hd
  rcases hR : (internSys sysStep).step table d.1 with ⟨r, t'⟩
  rw [hR] at hI hE hX hP
  simp only at hI hE hX hP
  simp only [keptExpand, St.load, hR]
  refine ⟨hI, hE, hX, ?_, ?_⟩
  · intro v hv
    obtain ⟨st', hst', hv1⟩ := mem_keptExpandWithOptsOfStep tgba (fun _ => r) cs keep d v hv
    rw [← hv1]
    have htot : LSys.totalize (fun _ => r.1) d.1 = LSys.totalize (fun j => (snap sysStep t' j).1) d.1 := by
      simp [LSys.totalize, hP, snap]
    rw [htot] at hst'
    exact peek_targets_lt sysStep hI hX st' hst'
  · intro F hF hF'
    apply keptExpandWithOptsOfStep_congr
    show r = (internSys sysStep).peek F d.1
    rw [hP]
    exact peek_stable sysStep hI hF hF' hX

/-- What the lockstep needs of an expansion: at a valid id it keeps the table a bijection, grows it, expands the id,
yields valid successors, and on any later table agrees with `shipped` over that table. -/
def ExpandOK (sysStep : LSys.StepFn α σ) (myExpand : St (IdTable σ) → Vertex → Expansion Vertex × St (IdTable σ))
    (shipped : IdTable σ → Vertex → Array Vertex × Array (Std.HashSet Nat) × Array Nat) : Prop :=
  ∀ (st : St (IdTable σ)) (d : Vertex), st.table.Indexed → d.1 < st.table.states.size →
    (myExpand st d).2.table.Indexed ∧ st.table.Extends (myExpand st d).2.table ∧
    (myExpand st d).2.table.Expanded sysStep d.1 ∧
    (∀ v ∈ (myExpand st d).1.1.1, v.1 < (myExpand st d).2.table.states.size) ∧
    ∀ F : IdTable σ, F.Indexed → (myExpand st d).2.table.Extends F → (myExpand st d).1.1 = shipped F d

theorem expand_ok (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α)) :
    ExpandOK sysStep (expand (internSys sysStep) tgba cs)
      (fun F => TGBAProduct.expandWithOptsOfStep tgba (snap sysStep F) cs) :=
  fun st d hst hd => expand_spec sysStep tgba cs st hst d hd

end Spec

/-! ## The drivers in lockstep -/

section Drive

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

/-- The invariant the core carries through a search: the table is a bijection, every retained vertex is expanded,
and every successor still to visit is a valid id. -/
def Inv (sysStep : LSys.StepFn α σ) (m : St (IdTable σ)) (aux : StreettAuxF Vertex)
    (stk : List (Frame Vertex Nat)) : Prop :=
  m.table.Indexed ∧ AuxAll (fun v => m.table.Expanded sysStep v.1) aux ∧
    ∀ f ∈ stk, ∀ v ∈ f.1.succ, v.1 < m.table.states.size

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- **The DFS in lockstep.** If the core's DFS returns, the table has grown into the result's, the bookkeeping is still
all expanded, and over the snapshot of any table the result's grows into, the shipped DFS returns the same. -/
theorem dfsGoM_lockstep (sysStep : LSys.StepFn α σ) {L : Type w} (cs : CompiledSpec Vertex L) (cr : Nat)
    (succs : Vertex → Array Vertex) (edgeMarks : Vertex → Vertex → Std.HashSet Nat)
    {myExpand : St (IdTable σ) → Vertex → Expansion Vertex × St (IdTable σ)}
    {shipped : IdTable σ → Vertex → Array Vertex × Array (Std.HashSet Nat) × Array Nat}
    (hexp : ExpandOK sysStep myExpand shipped) :
    ∀ (m : St (IdTable σ)) (aux : StreettAuxF Vertex) (stk : List (Frame Vertex Nat))
      (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St (IdTable σ)),
      dfsGoM (streettOpsP cs cr) succs edgeMarks myExpand m aux stk = some r →
      Inv sysStep m aux stk →
      r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
      AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
      ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
        dfsGoP (streettOpsP cs cr) succs edgeMarks (shipped F) aux (stk.map (·.1)) = some (r.1, r.2.1) := by
  refine dfsGoM.partial_correctness (streettOpsP cs cr) succs edgeMarks myExpand
    (fun m aux stk r => Inv sysStep m aux stk →
      r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
      AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
      ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
        dfsGoP (streettOpsP cs cr) succs edgeMarks (shipped F) aux (stk.map (·.1)) = some (r.1, r.2.1)) ?_
  intro dfsGo' ih m aux stk r hr hinv
  obtain ⟨hI, hA, hS⟩ := hinv
  cases stk with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨hI, IdTable.Extends.refl _, hA, fun F _ _ => by rw [dfsGoP.eq_def]; rfl⟩
  | cons fr rest =>
    obtain ⟨step, hs⟩ := fr
    have hS₁ : ∀ v ∈ step.succ, v.1 < m.table.states.size := hS ⟨step, hs⟩ (List.mem_cons_self ..)
    have hSr : ∀ f ∈ rest, ∀ v ∈ f.1.succ, v.1 < m.table.states.size :=
      fun f hf => hS f (List.mem_cons_of_mem _ hf)
    by_cases h : step.idx < step.succ.size
    · simp only [h, dite_true] at hr
      have hd : step.succ[step.idx].1 < m.table.states.size := hS₁ _ (Array.getElem_mem h)
      have hmk : step.succMarks[step.idx]! = step.succMarks[step.idx]'(by omega) :=
        getElem!_pos _ _ (by omega)
      have hS' : ∀ f ∈ (⟨{ step with idx := step.idx + 1 }, hs⟩ :: rest : List (Frame Vertex Nat)),
          ∀ v ∈ f.1.succ, v.1 < m.table.states.size := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hS₁
        · exact hSr f hf
      cases hgs : (streettOpsP cs cr).getStatus aux step.succ[step.idx] with
      | dead =>
        simp only [hgs] at hr
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ hr ⟨hI, hA, hS'⟩
        refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
        rw [dfsGoP.eq_def]
        simp only [List.map_cons, h, dite_true, hgs]
        exact h4 F hF hF'
      | live dpos =>
        simp only [hgs] at hr
        rcases hu : (streettOpsP cs cr).update aux (step.succMarks[step.idx]'(by omega)) dpos with
          ⟨aux', found⟩
        simp only [hu] at hr
        have hA' : AuxAll (fun v => m.table.Expanded sysStep v.1) aux' := by
          have := AuxAll.update hA cs.numMarks (step.succMarks[step.idx]'(by omega)) dpos
          have hu' : streettUpdateP cs.numMarks aux (step.succMarks[step.idx]'(by omega)) dpos = (aux', found) := hu
          rw [hu'] at this
          exact this
        cases found with
        | true =>
          simp only [ite_true, Option.some.injEq] at hr
          subst hr
          refine ⟨hI, IdTable.Extends.refl _, hA', fun F _ _ => ?_⟩
          rw [dfsGoP.eq_def]
          simp only [List.map_cons, h, dite_true, hgs, hmk, hu, ite_true, List.map_map]
          rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hr
          obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ hr ⟨hI, hA', hS'⟩
          refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
          rw [dfsGoP.eq_def]
          simp only [List.map_cons, h, dite_true, hgs, hmk, hu, Bool.false_eq_true, ite_false]
          exact h4 F hF hF'
      | unknown =>
        simp only [hgs] at hr
        rcases hp : (streettOpsP cs cr).push aux step.succ[step.idx] (step.succMarks[step.idx]'(by omega)) with
          ⟨aux', pos'⟩
        obtain ⟨e1, e2, e3, e4, e5⟩ := hexp m step.succ[step.idx] hI hd
        rcases hx : myExpand m step.succ[step.idx] with ⟨⟨e, he⟩, m₁⟩
        rw [hx] at e1 e2 e3 e4 e5
        simp only at e1 e2 e3 e4 e5
        simp only [hp, hx] at hr
        have hA₁ : AuxAll (fun v => m₁.table.Expanded sysStep v.1) aux' := by
          have hpush := AuxAll.push (hA.mono fun v hv => IdTable.Expanded.extend hI e1 e2 hv)
            step.succ[step.idx] e3 (step.succMarks[step.idx]'(by omega))
          have hp' : streettPushF aux step.succ[step.idx] (step.succMarks[step.idx]'(by omega)) = (aux', pos') := hp
          rw [hp'] at hpush
          exact hpush
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ hr ⟨e1, hA₁, by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact e4
          · exact fun v hv => Nat.lt_of_lt_of_le (hS' f hf v hv) (IdTable.Extends.size_le e2)⟩
        refine ⟨h1, e2.trans h2, h3, fun F hF hF' => ?_⟩
        rw [dfsGoP.eq_def]
        simp only [List.map_cons, h, dite_true, hgs, hmk, hp]
        rw [← e5 F hF (h2.trans hF')]
        exact h4 F hF hF'
    · simp only [h, dite_false] at hr
      rcases hpop : (streettOpsP cs cr).pop succs edgeMarks aux step with ⟨aux', found⟩
      simp only [hpop] at hr
      have hA' : AuxAll (fun v => m.table.Expanded sysStep v.1) aux' := by
        have := AuxAll.pop hA cs cr step
        have hpop' : streettPopF cs cr aux step = (aux', found) := hpop
        rw [hpop'] at this
        exact this
      cases found with
      | true =>
        simp only [Option.some.injEq] at hr
        subst hr
        refine ⟨hI, IdTable.Extends.refl _, hA', fun F _ _ => ?_⟩
        rw [dfsGoP.eq_def]
        simp only [List.map_cons, h, dite_false, hpop, List.map_map]
        rfl
      | false =>
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ hr ⟨hI, hA', hSr⟩
        refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
        rw [dfsGoP.eq_def]
        simp only [List.map_cons, h, dite_false, hpop]
        exact h4 F hF hF'

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- A DFS from one root in lockstep, the root a valid id. -/
theorem dfsFromRootM_lockstep (sysStep : LSys.StepFn α σ) {L : Type w} (cs : CompiledSpec Vertex L) (cr : Nat)
    (succs : Vertex → Array Vertex) (edgeMarks : Vertex → Vertex → Std.HashSet Nat)
    {myExpand : St (IdTable σ) → Vertex → Expansion Vertex × St (IdTable σ)}
    {shipped : IdTable σ → Vertex → Array Vertex × Array (Std.HashSet Nat) × Array Nat}
    (hexp : ExpandOK sysStep myExpand shipped) (m : St (IdTable σ)) (aux : StreettAuxF Vertex) (q : Vertex)
    (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St (IdTable σ))
    (h : dfsFromRootM (streettOpsP cs cr) succs edgeMarks myExpand m aux q = some r)
    (hI : m.table.Indexed) (hA : AuxAll (fun v => m.table.Expanded sysStep v.1) aux)
    (hq : q.1 < m.table.states.size) :
    r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
    AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
    ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
      dfsFromRootP (streettOpsP cs cr) succs edgeMarks (shipped F) aux q = (r.1, r.2.1) := by
  unfold dfsFromRootM at h
  rcases hp : (streettOpsP cs cr).push aux q (Std.HashSet.emptyWithCapacity 0) with ⟨aux', pos'⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hexp m q hI hq
  rcases hx : myExpand m q with ⟨⟨e, he⟩, m₁⟩
  rw [hx] at e1 e2 e3 e4 e5
  simp only at e1 e2 e3 e4 e5
  simp only [hp, hx] at h
  have hA₁ : AuxAll (fun v => m₁.table.Expanded sysStep v.1) aux' := by
    have hpush := AuxAll.push (hA.mono fun v hv => IdTable.Expanded.extend hI e1 e2 hv) q e3
      (Std.HashSet.emptyWithCapacity 0)
    have hp' : streettPushF aux q (Std.HashSet.emptyWithCapacity 0) = (aux', pos') := hp
    rw [hp'] at hpush
    exact hpush
  obtain ⟨h1, h2, h3, h4⟩ := dfsGoM_lockstep sysStep cs cr succs edgeMarks hexp _ _ _ r h ⟨e1, hA₁, by
    intro f hf
    rcases List.mem_singleton.mp hf with rfl
    exact e4⟩
  refine ⟨h1, e2.trans h2, h3, fun F hF hF' => ?_⟩
  unfold dfsFromRootP
  simp only [hp]
  rw [← e5 F hF (h2.trans hF')]
  have h4' := h4 F hF hF'
  simp only [List.map_cons, List.map_nil] at h4'
  rw [h4']
  rfl

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- A search over a list of valid roots in lockstep. -/
theorem genericDFSGoM_lockstep (sysStep : LSys.StepFn α σ) {L : Type w} (cs : CompiledSpec Vertex L) (cr : Nat)
    (succs : Vertex → Array Vertex) (edgeMarks : Vertex → Vertex → Std.HashSet Nat)
    {myExpand : St (IdTable σ) → Vertex → Expansion Vertex × St (IdTable σ)}
    {shipped : IdTable σ → Vertex → Array Vertex × Array (Std.HashSet Nat) × Array Nat}
    (hexp : ExpandOK sysStep myExpand shipped) :
    ∀ (qs : List Vertex) (m : St (IdTable σ)) (aux : StreettAuxF Vertex)
      (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St (IdTable σ)),
      genericDFSGoM (streettOpsP cs cr) succs edgeMarks myExpand qs m aux = some r →
      m.table.Indexed → AuxAll (fun v => m.table.Expanded sysStep v.1) aux →
      (∀ q ∈ qs, q.1 < m.table.states.size) →
      r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
      AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
      ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
        genericDFSGoP (streettOpsP cs cr) succs edgeMarks (shipped F) qs aux = some (r.1, r.2.1) := by
  intro qs
  induction qs with
  | nil =>
    intro m aux r h hI hA _
    rw [genericDFSGoM] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hI, IdTable.Extends.refl _, hA, fun F _ _ => by rw [genericDFSGoP.eq_def]⟩
  | cons q rest ih =>
    intro m aux r h hI hA hqs
    rw [genericDFSGoM] at h
    have hq := hqs q (List.mem_cons_self ..)
    have hrest : ∀ q' ∈ rest, q'.1 < m.table.states.size := fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')
    cases hgs : (streettOpsP cs cr).getStatus aux q with
    | unknown =>
      simp only [hgs] at h
      cases hd : dfsFromRootM (streettOpsP cs cr) succs edgeMarks myExpand m aux q with
      | none => simp [hd] at h
      | some d =>
        obtain ⟨found?, aux', m'⟩ := d
        obtain ⟨d1, d2, d3, d4⟩ :=
          dfsFromRootM_lockstep sysStep cs cr succs edgeMarks hexp m aux q _ hd hI hA hq
        simp only at d1 d2 d3 d4
        cases found? with
        | none =>
          simp only [hd] at h
          obtain ⟨h1, h2, h3, h4⟩ := ih m' aux' r h d1 d3
            (fun q' hq' => Nat.lt_of_lt_of_le (hrest q' hq') (IdTable.Extends.size_le d2))
          refine ⟨h1, d2.trans h2, h3, fun F hF hF' => ?_⟩
          rw [genericDFSGoP.eq_def]
          simp only [hgs, d4 F hF (h2.trans hF')]
          exact h4 F hF hF'
        | some hit =>
          simp only [hd, Option.some.injEq] at h
          subst h
          refine ⟨d1, d2, d3, fun F hF hF' => ?_⟩
          rw [genericDFSGoP.eq_def]
          simp only [hgs, d4 F hF hF']
    | dead =>
      simp only [hgs] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih m aux r h hI hA hrest
      refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
      rw [genericDFSGoP.eq_def]
      simp only [hgs]
      exact h4 F hF hF'
    | live pos =>
      simp only [hgs] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih m aux r h hI hA hrest
      refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
      rw [genericDFSGoP.eq_def]
      simp only [hgs]
      exact h4 F hF hF'

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- A first search (or a candidate's re-search) in lockstep, its roots valid ids. -/
theorem streettRunM_lockstep (sysStep : LSys.StepFn α σ) {L : Type w} (cs : CompiledSpec Vertex L) (cr : Nat)
    {myExpand : St (IdTable σ) → Vertex → Expansion Vertex × St (IdTable σ)}
    {shipped : IdTable σ → Vertex → Array Vertex × Array (Std.HashSet Nat) × Array Nat}
    (hexp : ExpandOK sysStep myExpand shipped) (init : List Vertex) (m : St (IdTable σ))
    (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St (IdTable σ))
    (h : streettRunM cs cr myExpand init m = some r) (hI : m.table.Indexed)
    (hinit : ∀ q ∈ init, q.1 < m.table.states.size) :
    r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
    AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
    ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F → streettRunP cs cr (shipped F) init = (r.1, r.2.1) := by
  unfold streettRunM at h
  obtain ⟨h1, h2, h3, h4⟩ := genericDFSGoM_lockstep sysStep cs cr _ _ hexp init m _ r h hI
    (AuxAll.init _) hinit
  refine ⟨h1, h2, h3, fun F hF hF' => ?_⟩
  unfold streettRunP genericDFSP
  rw [h4 F hF hF']
  rfl

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- `filterExpand` keeps a subset of the successors. -/
theorem mem_filterExpand_fst {State : Type w} (e : Array State × Array (Std.HashSet Nat) × Array Nat)
    (p : State → Bool) {v : State} (hv : v ∈ (filterExpand e p).1) : v ∈ e.1 := by
  simp only [filterExpand, Array.mem_map, Array.mem_filter] at hv
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hv
  exact (Array.of_mem_zip hx).1

/-- The expansion a candidate's re-search runs: the restricted expansion, filtered to the candidate's states. -/
theorem candidateExpand_ok (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α))
    (keep : Std.HashSet α → Bool) (states : Std.HashSet Vertex) :
    ExpandOK sysStep
      (fun m s =>
        let (e, m) := keptExpand (internSys sysStep) tgba cs m keep s
        (⟨filterExpand e states.contains, filterExpand_aligned _ _⟩, m))
      (fun F s => filterExpand (TGBAProduct.keptExpandWithOptsOfStep tgba (snap sysStep F) cs keep s)
        states.contains) := by
  intro st d hst hd
  obtain ⟨k1, k2, k3, k4, k5⟩ := keptExpand_spec sysStep tgba cs st hst keep d hd
  refine ⟨k1, k2, k3, fun v hv => k4 v (mem_filterExpand_fst _ _ hv), fun F hF hF' => ?_⟩
  simp only
  rw [k5 F hF hF']

/-- A candidate's re-search in lockstep, its states expanded. -/
theorem candidateRunM_lockstep (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α))
    (c : Candidate Vertex) (m : St (IdTable σ)) (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St (IdTable σ))
    (h : candidateRunM cs (fun st keep p => keptExpand (internSys sysStep) tgba cs st keep p) c m = some r)
    (hI : m.table.Indexed) (hc : ∀ v ∈ c.states, m.table.Expanded sysStep v.1) :
    r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
    AuxAll (fun v => r.2.2.table.Expanded sysStep v.1) r.2.1 ∧
    ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
      candidateRunP cs (TGBAProduct.keptExpandWithOptsOfStep tgba (snap sysStep F) cs) c = (r.1, r.2.1) := by
  unfold candidateRunM at h
  obtain ⟨h1, h2, h3, h4⟩ := streettRunM_lockstep sysStep (cs.atBits c.regions) c.regions
    (candidateExpand_ok sysStep tgba cs (c.region cs) c.states) c.states.toList m r h hI
    (fun q hq => IdTable.Expanded.lt (hc q (Std.HashSet.mem_toList.mp hq)))
  exact ⟨h1, h2, h3, fun F hF hF' => h4 F hF hF'⟩

/-- **The prune loop in lockstep**, its candidates' states expanded. -/
theorem pruneLoopM_lockstep (sysStep : LSys.StepFn α σ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α)) :
    ∀ (explored : Nat) (cands : List (Candidate Vertex)) (m : St (IdTable σ))
      (r : Option (Vertex × Array Vertex × Array (Array Vertex) × Array Nat × Candidate Vertex) × Nat ×
        St (IdTable σ)),
      pruneLoopM cs (fun st keep p => keptExpand (internSys sysStep) tgba cs st keep p) explored cands m = some r →
      m.table.Indexed → (∀ c ∈ cands, ∀ v ∈ c.states, m.table.Expanded sysStep v.1) →
      r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
      ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
        pruneLoopP cs (TGBAProduct.keptExpandWithOptsOfStep tgba (snap sysStep F) cs) explored cands
          = some (r.1, r.2.1) := by
  refine pruneLoopM.partial_correctness cs (fun st keep p => keptExpand (internSys sysStep) tgba cs st keep p)
    (fun explored cands m r => m.table.Indexed → (∀ c ∈ cands, ∀ v ∈ c.states, m.table.Expanded sysStep v.1) →
      r.2.2.table.Indexed ∧ m.table.Extends r.2.2.table ∧
      ∀ F : IdTable σ, F.Indexed → r.2.2.table.Extends F →
        pruneLoopP cs (TGBAProduct.keptExpandWithOptsOfStep tgba (snap sysStep F) cs) explored cands
          = some (r.1, r.2.1)) ?_
  intro loop ih explored cands m r hr hI hc
  cases cands with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨hI, IdTable.Extends.refl _, fun F _ _ => by rw [pruneLoopP.eq_def]⟩
  | cons c rest =>
    simp only at hr
    cases hcr : candidateRunM cs (fun st keep p => keptExpand (internSys sysStep) tgba cs st keep p) c m with
    | none => simp [hcr] at hr
    | some x =>
      obtain ⟨found?, aux, m₁⟩ := x
      obtain ⟨c1, c2, c3, c4⟩ := candidateRunM_lockstep sysStep tgba cs c m _ hcr hI
        (hc c (List.mem_cons_self ..))
      simp only at c1 c2 c3 c4
      simp only [hcr] at hr
      cases found? with
      | some hit =>
        obtain ⟨anchor, stem⟩ := hit
        simp only [Option.some.injEq] at hr
        subst hr
        refine ⟨c1, c2, fun F hF hF' => ?_⟩
        rw [pruneLoopP.eq_def]
        simp only [c4 F hF hF']
      | none =>
        simp only at hr
        obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ hr c1 (by
          intro c' hc' v hv
          rcases List.mem_append.mp hc' with hc' | hc'
          · exact c3.pending c' (Array.mem_toList_iff.mp hc') v hv
          · exact IdTable.Expanded.extend hI c1 c2 (hc c' (List.mem_cons_of_mem _ hc') v hv))
        refine ⟨h1, c2.trans h2, fun F hF hF' => ?_⟩
        rw [pruneLoopP.eq_def]
        simp only [c4 F hF (h2.trans hF')]
        exact h3 F hF hF'

end Drive


/-! ## One branch: the core's verdict is the shipped route's over the final snapshot -/

section Split

variable {State : Type w} [BEq State] [Hashable State] [Inhabited State] [LawfulBEq State] [LawfulHashable State]

theorem SameShape.streettRunP {L : Type x} {cs₁ cs₂ : CompiledSpec State L} (h : SameShape cs₁ cs₂) (cr : Nat)
    (e : State → Array State × Array (Std.HashSet Nat) × Array Nat) (init : List State) :
    Lasso.streettRunP cs₁ cr e init = Lasso.streettRunP cs₂ cr e init := by
  unfold Lasso.streettRunP Lasso.streettOpsP
  rw [h.streettPopF cr, h.numMarks]

theorem SameShape.candidateRunP {L : Type x} {cs₁ cs₂ : CompiledSpec State L} (h : SameShape cs₁ cs₂)
    (re : (L → Bool) → State → Array State × Array (Std.HashSet Nat) × Array Nat) (c : Candidate State) :
    Lasso.candidateRunP cs₁ re c = Lasso.candidateRunP cs₂ re c := by
  unfold Lasso.candidateRunP Candidate.region
  rw [(h.atBits c.regions).streettRunP, h.regionOf]

/-- The shipped prune loop reads its spec only through its shape. -/
theorem pruneLoopP_sameShape {L : Type x} {cs₁ cs₂ : CompiledSpec State L} (h : SameShape cs₁ cs₂)
    (re : (L → Bool) → State → Array State × Array (Std.HashSet Nat) × Array Nat) :
    ∀ explored cands r, pruneLoopP cs₁ re explored cands = some r → pruneLoopP cs₂ re explored cands = some r := by
  refine pruneLoopP.partial_correctness cs₁ re
    (fun explored cands r => pruneLoopP cs₂ re explored cands = some r) ?_
  intro loop ih explored cands r hr
  rw [pruneLoopP.eq_def]
  cases cands with
  | nil => exact hr
  | cons c rest =>
    simp only at hr ⊢
    rw [← h.candidateRunP re c]
    rcases hc : Lasso.candidateRunP cs₁ re c with ⟨found?, aux⟩
    simp only [hc] at hr ⊢
    cases found? with
    | some x => exact hr
    | none => exact ih _ _ _ hr

end Split

section SplitResult

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

/-- **One branch.** When the core's branch reports `.empty n`, the table it ends with is a bijection extending the one
it started from, and over that table's snapshot the shipped branch reports `.empty n` too, its first search reporting
nothing and leaving only expanded vertices behind. -/
theorem checkSplit_empty [LawfulBEq α] (sysStep : LSys.StepFn α σ) (kept : Formula α) (dss : List (List (NNF.FairDisjunct α)))
    (initial : List Nat) (st : St (IdTable σ)) (hst : st.table.Indexed)
    (hinit : ∀ i ∈ initial, i < st.table.states.size) {n : Nat} {st' : St (IdTable σ)}
    (h : checkSplit (internSys sysStep) kept dss initial st = (.empty n, st')) :
    st'.table.Indexed ∧ st.table.Extends st'.table ∧
    ∃ tgba aux, ltl3ba (kept.toNNF false) = some tgba ∧
      Lasso.streettRunP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st'.table) dss)) 0
        (TGBAProduct.expandWithOptsOfStep tgba (snap sysStep st'.table)
          (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st'.table) dss)))
        (TGBAProduct.initialStates tgba initial) = (none, aux) ∧
      AuxAll (fun v => st'.table.Expanded sysStep v.1) aux ∧
      modelCheckPruneSplitOfStep kept dss initial (snap sysStep st'.table) = .empty n := by
  obtain ⟨tgba, htg⟩ := Option.isSome_iff_exists.mp (ltl3ba_isSome (kept.toNNF false))
  unfold checkSplit at h
  rw [htg] at h
  simp only at h
  generalize hcsP : CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => ((#[] : Array (LStep α Nat)),
    (∅ : Std.HashSet α))) dss) = csP at h
  have hinitV : ∀ q ∈ TGBAProduct.initialStates tgba initial, q.1 < st.table.states.size := by
    intro q hq
    simp only [TGBAProduct.initialStates, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨i, hi, q', -, rfl⟩ := hq
    exact hinit i hi
  cases hrun : streettRunM csP 0 (expand (internSys sysStep) tgba csP) (TGBAProduct.initialStates tgba initial) st with
  | none => simp [hrun] at h
  | some x =>
    obtain ⟨res, aux, st₁⟩ := x
    simp only [hrun] at h
    cases res with
    | some hit =>
      obtain ⟨anchor, stem⟩ := hit
      simp only at h
      split at h <;> simp at h
    | none =>
      simp only at h
      cases hpr : pruneLoopM csP (fun st keep p => keptExpand (internSys sysStep) tgba csP st keep p)
          (aux.live.size + aux.dead.size) aux.pending.toList st₁ with
      | none => simp [hpr] at h
      | some y =>
        obtain ⟨res₂, n', st₂⟩ := y
        simp only [hpr] at h
        cases res₂ with
        | some hit =>
          obtain ⟨anchor, wit, ws, wopts, C⟩ := hit
          simp only at h
          split at h <;> simp at h
        | none =>
          simp only [Prod.mk.injEq, Outcome.empty.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨r1, r2, r3, r4⟩ := streettRunM_lockstep sysStep csP 0 (expand_ok sysStep tgba csP)
            (TGBAProduct.initialStates tgba initial) st _ hrun hst hinitV
          simp only at r1 r2 r3 r4
          obtain ⟨p1, p2, p3⟩ := pruneLoopM_lockstep sysStep tgba csP _ _ st₁ _ hpr r1
            (fun c hc v hv => r3.pending c (Array.mem_toList_iff.mp hc) v hv)
          simp only at p1 p2 p3
          have hshape : SameShape csP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₂.table) dss)) := by
            rw [← hcsP]
            exact sameShape_of _ _ rfl rfl
          have hrunG : Lasso.streettRunP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₂.table) dss)) 0
              (TGBAProduct.expandWithOptsOfStep tgba (snap sysStep st₂.table)
                (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₂.table) dss)))
              (TGBAProduct.initialStates tgba initial) = (none, aux) := by
            rw [← hshape.streettRunP, ← hshape.expandWithOptsOfStep]
            exact r4 st₂.table p1 p2
          refine ⟨p1, r2.trans p2, tgba, aux, htg, hrunG,
            r3.mono fun v hv => IdTable.Expanded.extend r1 p1 p2 hv, ?_⟩
          unfold modelCheckPruneSplitOfStep streettCheckP
          simp only [htg, hrunG]
          rw [← hshape.keptExpandWithOptsOfStep, pruneLoopP_sameShape hshape _ _ _ _
            (p3 st₂.table p1 (IdTable.Extends.refl _))]

/-- When a branch of the core reports a lasso, the table it ends with is a bijection extending the one it started from,
and over that table's snapshot the shipped branch reports the same lasso. -/
theorem checkSplit_found [LawfulBEq α] (sysStep : LSys.StepFn α σ) (kept : Formula α)
    (dss : List (List (NNF.FairDisjunct α))) (initial : List Nat) (st : St (IdTable σ)) (hst : st.table.Indexed)
    (hinit : ∀ i ∈ initial, i < st.table.states.size) {stem loop : List Vertex} {st' : St (IdTable σ)}
    (h : checkSplit (internSys sysStep) kept dss initial st = (.found stem loop, st')) :
    st'.table.Indexed ∧ st.table.Extends st'.table ∧
      modelCheckPruneSplitOfStep kept dss initial (snap sysStep st'.table) = .nonEmpty stem loop := by
  obtain ⟨tgba, htg⟩ := Option.isSome_iff_exists.mp (ltl3ba_isSome (kept.toNNF false))
  unfold checkSplit at h
  rw [htg] at h
  simp only at h
  generalize hcsP : CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => ((#[] : Array (LStep α Nat)),
    (∅ : Std.HashSet α))) dss) = csP at h
  have hinitV : ∀ q ∈ TGBAProduct.initialStates tgba initial, q.1 < st.table.states.size := by
    intro q hq
    simp only [TGBAProduct.initialStates, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨i, hi, q', -, rfl⟩ := hq
    exact hinit i hi
  have hshape : ∀ F : IdTable σ, SameShape csP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep F) dss)) := by
    intro F
    rw [← hcsP]
    exact sameShape_of _ _ rfl rfl
  cases hrun : streettRunM csP 0 (expand (internSys sysStep) tgba csP) (TGBAProduct.initialStates tgba initial) st with
  | none => simp [hrun] at h
  | some x =>
    obtain ⟨res, aux, st₁⟩ := x
    simp only [hrun] at h
    obtain ⟨r1, r2, r3, r4⟩ := streettRunM_lockstep sysStep csP 0 (expand_ok sysStep tgba csP)
      (TGBAProduct.initialStates tgba initial) st _ hrun hst hinitV
    simp only at r1 r2 r3 r4
    cases res with
    | some hit =>
      -- found by the first search
      obtain ⟨anchor, stem₀⟩ := hit
      simp only at h
      split at h
      · next stem₁ loop₁ hbr =>
        simp only [Prod.mk.injEq, Outcome.found.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have hrunG : Lasso.streettRunP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₁.table) dss)) 0
            (TGBAProduct.expandWithOptsOfStep tgba (snap sysStep st₁.table)
              (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₁.table) dss)))
            (TGBAProduct.initialStates tgba initial) = (some (anchor, stem₀), aux) := by
          rw [← (hshape st₁.table).streettRunP, ← (hshape st₁.table).expandWithOptsOfStep]
          exact r4 st₁.table r1 (IdTable.Extends.refl _)
        refine ⟨r1, r2, ?_⟩
        unfold modelCheckPruneSplitOfStep streettCheckP
        simp only [htg, hrunG]
        exact hbr
      · simp at h
    | none =>
      -- found by the prune
      simp only at h
      cases hpr : pruneLoopM csP (fun st keep p => keptExpand (internSys sysStep) tgba csP st keep p)
          (aux.live.size + aux.dead.size) aux.pending.toList st₁ with
      | none => simp [hpr] at h
      | some y =>
        obtain ⟨res₂, n', st₂⟩ := y
        simp only [hpr] at h
        cases res₂ with
        | none => simp at h
        | some hit =>
          obtain ⟨anchor, wit, ws, wopts, C⟩ := hit
          simp only at h
          split at h
          · next stem₁ loop₁ hbr =>
            simp only [Prod.mk.injEq, Outcome.found.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            obtain ⟨p1, p2, p3⟩ := pruneLoopM_lockstep sysStep tgba csP _ _ st₁ _ hpr r1
              (fun c hc v hv => r3.pending c (Array.mem_toList_iff.mp hc) v hv)
            simp only at p1 p2 p3
            have hrunG : Lasso.streettRunP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₂.table) dss))
                0 (TGBAProduct.expandWithOptsOfStep tgba (snap sysStep st₂.table)
                  (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep st₂.table) dss)))
                (TGBAProduct.initialStates tgba initial) = (none, aux) := by
              rw [← (hshape st₂.table).streettRunP, ← (hshape st₂.table).expandWithOptsOfStep]
              exact r4 st₂.table p1 p2
            refine ⟨p1, r2.trans p2, ?_⟩
            unfold modelCheckPruneSplitOfStep streettCheckP
            simp only [htg, hrunG]
            rw [← (hshape st₂.table).keptExpandWithOptsOfStep, pruneLoopP_sameShape (hshape st₂.table) _ _ _ _
              (p3 st₂.table p1 (IdTable.Extends.refl _))]
            exact hbr
          · simp at h

end SplitResult

end Lasso.InternNat
