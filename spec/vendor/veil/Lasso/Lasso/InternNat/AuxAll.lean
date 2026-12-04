module

/-
  A property of everything the Streett bookkeeping retains. Ported from the interned experiment
  (`InternedFairSearch.lean`).

  Defines:
  - `AuxAll P aux`: `P` holds of every live, dead and witness vertex, and of the states of every pending candidate

  Proves:
  - `AuxAll.init`, `AuxAll.push`, `AuxAll.update`, `AuxAll.pop`: the initial bookkeeping has it and the Streett
    operations keep it, so a property every pushed vertex has holds of everything a search leaves behind
  - `AuxAll.mono`: it carries over to a weaker property
-/

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP

public section

namespace Lasso.InternNat

structure AuxAll (P : Vertex → Prop) (aux : StreettAuxF Vertex) : Prop where
  live : ∀ p ∈ aux.live, P p
  dead : ∀ p ∈ aux.dead, P p
  witness : ∀ p ∈ aux.witness, P p
  pending : ∀ candidate ∈ aux.pending, ∀ p ∈ candidate.states, P p

theorem AuxAll.mono {P Q : Vertex → Prop} {aux : StreettAuxF Vertex}
    (h : AuxAll P aux) (hpq : ∀ p, P p → Q p) : AuxAll Q aux :=
  ⟨fun p hp => hpq p (h.live p hp), fun p hp => hpq p (h.dead p hp),
    fun p hp => hpq p (h.witness p hp), fun c hc p hp => hpq p (h.pending c hc p hp)⟩

theorem AuxAll.init (P : Vertex → Prop) : AuxAll P streettInitAuxF := by
  constructor <;> simp [streettInitAuxF]

theorem AuxAll.push {P : Vertex → Prop} {aux : StreettAuxF Vertex} (h : AuxAll P aux)
    (p : Vertex) (hp : P p) (marks : Std.HashSet Nat) : AuxAll P (streettPushF aux p marks).1 := by
  refine ⟨?_, h.dead, h.witness, h.pending⟩
  intro q hq
  simp only [streettPushF, Array.mem_push] at hq
  rcases hq with hq | rfl
  · exact h.live q hq
  · exact hp

theorem AuxAll.update {P : Vertex → Prop} {aux : StreettAuxF Vertex} (h : AuxAll P aux)
    (numMarks : Nat) (marks : Std.HashSet Nat) (pos : Nat) :
    AuxAll P (streettUpdateP numMarks aux marks pos).1 := by
  rcases aux with ⟨live, index, dead, stack, wit, opts, pending, ls, lo, ws⟩
  simp only [streettUpdateP]
  split <;> exact ⟨h.live, h.dead, h.witness, h.pending⟩

private theorem all_flush (P : Vertex → Prop) (live : Array Vertex) (index : Std.HashMap Vertex Nat)
    (dead : Std.HashSet Vertex) (pos : Nat) (hl : ∀ p ∈ live, P p) (hd : ∀ p ∈ dead, P p) :
    (∀ p ∈ (liveFlush live index dead pos).1, P p) ∧
      (∀ p ∈ (liveFlush live index dead pos).2.2, P p) := by
  constructor
  · intro p hp
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hp
    have hie := hi
    rw [liveFlush_fst_size] at hie
    have hil : i < live.size := Nat.lt_of_lt_of_le hie (Nat.min_le_left _ _)
    have he' : live[i]! = p := by
      rw [← liveFlush_fst_getElem! pos live index dead i hi, getElem!_pos (liveFlush live index dead pos).1 i hi]
      exact he
    exact hl p (by rw [← he', getElem!_pos live i hil]; exact Array.getElem_mem hil)
  · intro p hp
    rcases liveFlush_dead_or_old pos live index dead p hp with hp | ⟨i, _, hi, he⟩
    · exact hd p hp
    · exact hl p (by rw [← he, getElem!_pos live i hi]; exact Array.getElem_mem hi)

private theorem all_extract (P : Vertex → Prop) (live : Array Vertex) (i j : Nat)
    (hl : ∀ p ∈ live, P p) : ∀ p ∈ live.extract i j, P p := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.mp hp
  exact hl _ (Array.getElem_mem _)

private theorem all_sccSet (P : Vertex → Prop) (live : Array Vertex) (pos : Nat)
    (hl : ∀ p ∈ live, P p) : ∀ p ∈ sccSetOf live pos, P p := by
  intro p hp
  rw [sccSetOf, mem_sccSet] at hp
  exact hl p (by simpa using List.mem_of_mem_drop hp)

theorem AuxAll.pop {P : Vertex → Prop} {aux : StreettAuxF Vertex} (h : AuxAll P aux)
    {L : Type w} (cs : CompiledSpec Vertex L) (regions : Nat) (step : DFSStep Vertex Nat) :
    AuxAll P (streettPopF cs regions aux step).1 := by
  have hf := all_flush P aux.live aux.liveIndex aux.dead step.pos h.live h.dead
  have hx := all_extract P aux.live step.pos aux.live.size h.live
  have hb : ∀ (os : Array Nat), ∀ candidate ∈ os.foldl (init := aux.pending)
      (fun ps o =>
        let C : Candidate Vertex := ⟨sccSetOf aux.live step.pos, regions ||| (1 <<< o)⟩
        if C.states.isEmpty || regions.testBit o then ps else ps.push C),
      ∀ p ∈ candidate.states, P p := by
    intro os
    rw [← Array.foldl_toList]
    refine List.foldlRecOn (motive := fun ps : Array (Candidate Vertex) =>
      ∀ candidate ∈ ps, ∀ p ∈ candidate.states, P p) _ _ h.pending ?_
    intro ps hps o _
    dsimp only
    split
    · exact hps
    · intro candidate hc p hp
      rcases Array.mem_push.mp hc with hc | rfl
      · exact hps candidate hc p hp
      · exact all_sccSet P aux.live step.pos h.live p hp
  rcases aux with ⟨live, index, dead, stack, wit, opts, pending, ls, lo, ws⟩
  simp only [streettPopF]
  rcases hfl : liveFlush live index dead step.pos with ⟨live', index', dead'⟩
  simp only [hfl] at hf
  split
  · exact ⟨h.live, h.dead, h.witness, h.pending⟩
  · split
    · split
      · exact ⟨hf.1, hf.2, h.witness, h.pending⟩
      · simp only
        split
        · exact ⟨hf.1, hf.2, hx, h.pending⟩
        · exact ⟨hf.1, hf.2, h.witness, hb _⟩
    · split <;> exact ⟨h.live, h.dead, h.witness, h.pending⟩


end Lasso.InternNat
