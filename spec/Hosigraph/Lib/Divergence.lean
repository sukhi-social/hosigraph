/-
# A long read under a busy writer: without a pin it may never finish; with one it does (CSLib)

khana-rkt-main, "Chunks that go away": a reader that finds the manifest's generation moved takes a new view and
tries again (`historyTraceAfter`).  For a long read (`eventsAfter` for a backfill, a backup, a verify) that is not
enough: it "may never finish under a busy writer".  So long reads pin a generation.  Both halves, on CSLib's
`LTS` and its infinite executions (`OmegaExecution`):

* `unpinned_may_starve`: without a pin there is an infinite execution in which the reader takes a step infinitely
  often (it is not starved of steps) and never finishes: every write moves the generation, and the reader starts
  again.
* `pinned_finishes`: with a pin, the reader reads its generation to the end whatever the writer does (that the
  pinned files stay is Protocol/Pin, checked in Veil); in any infinite execution in which the reader takes `K + 1`
  steps, it has finished.  The pin is held from the start: the steps that take it (write G, look at the manifest
  again, perhaps write the new one) are Protocol/Pin's, and are not counted or bounded here.

A read is `K` chunk reads; the state is the manifest's generation, the generation the reader reads, and how many
chunks it has read.
-/
import Cslib.Foundations.Semantics.LTS.OmegaExecution

namespace Lib.Divergence
open Cslib

structure St where
  gen : Nat     -- the manifest's generation
  rg : Nat      -- the generation the reader reads
  done : Nat    -- chunks read

inductive Lbl
  | write       -- the writer moves the generation (a rewrite, an erase)
  | read        -- the reader reads a chunk (or, unpinned, finds the generation moved and starts again)
  | finish      -- the reader is done
  deriving DecidableEq

variable (K : Nat)

/-- Without a pin: a reader that finds the generation moved starts again. -/
def unpinned : LTS St Lbl where
  Tr s μ t := match μ with
    | .write => t = { s with gen := s.gen + 1 }
    | .read => s.done < K ∧ t = (if s.gen = s.rg then { s with done := s.done + 1 } else ⟨s.gen, s.gen, 0⟩)
    | .finish => s.done = K ∧ t = ⟨s.gen, s.gen, 0⟩

/-- With a pin: the files of the pinned generation stay, and the reader reads on. -/
def pinned : LTS St Lbl where
  Tr s μ t := match μ with
    | .write => t = { s with gen := s.gen + 1 }
    | .read => s.done < K ∧ t = { s with done := s.done + 1 }
    | .finish => s.done = K ∧ t = ⟨s.gen, s.gen, 0⟩

/-- The busy writer: write, read, write, read, ... -/
def starveSt : ωSequence St := ⟨fun i => if i % 2 = 0 then ⟨i / 2, i / 2, 0⟩ else ⟨i / 2 + 1, i / 2, 0⟩⟩
def starveLbl : ωSequence Lbl := ⟨fun i => if i % 2 = 0 then .write else .read⟩

/-- Without a pin, the reader may never finish, though it takes a step infinitely often. -/
theorem unpinned_may_starve (hK : 0 < K) :
    (unpinned K).OmegaExecution starveSt starveLbl ∧
      (∀ i, ∃ j, i ≤ j ∧ starveLbl j = .read) ∧ ∀ i, starveLbl i ≠ .finish := by
  refine ⟨fun i => ?_, fun i => ⟨2 * i + 1, by omega, ?_⟩, fun i => ?_⟩
  · show (unpinned K).Tr (starveSt.get i) (starveLbl.get i) (starveSt.get (i + 1))
    simp only [starveSt, starveLbl]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 : (i + 1) % 2 = 1 := by omega
      simp only [h, h1, ite_true, show ¬ (1 = 0) from by omega, ite_false, unpinned]
      congr 1 <;> omega
    · have h1 : (i + 1) % 2 = 0 := by omega
      simp only [h, h1, ite_true, show ¬ (1 = 0) from by omega, ite_false, unpinned]
      refine ⟨hK, ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ _ from by omega))]
      congr 1 <;> omega
  · show (if (2 * i + 1) % 2 = 0 then Lbl.write else .read) = .read
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ _ from by omega))]
  · show (if i % 2 = 0 then Lbl.write else .read) ≠ .finish
    split <;> simp

/-- How many of the first `n` steps are the reader's. -/
def readerSteps (μs : ωSequence Lbl) (n : Nat) : Nat := ((List.range n).filter (fun j => μs j ≠ .write)).length

theorem readerSteps_succ (μs : ωSequence Lbl) (n : Nat) :
    readerSteps μs (n + 1) = readerSteps μs n + (if μs n ≠ .write then 1 else 0) := by
  simp only [readerSteps, List.range_succ, List.filter_append, List.length_append]
  split <;> simp_all

/-- With a pin, until it finishes, the reader's chunk count goes up by one at each of its steps. -/
theorem pinned_done {ss : ωSequence St} {μs : ωSequence Lbl} (he : (pinned K).OmegaExecution ss μs)
    (hnf : ∀ i, μs i ≠ .finish) (n : Nat) : (ss n).done = (ss 0).done + readerSteps μs n ∧ (ss n).done ≤ K ∨
      (ss 0).done > K := by
  induction n with
  | zero => by_cases h : (ss 0).done ≤ K
            · exact .inl ⟨by simp [readerSteps], h⟩
            · exact .inr (by omega)
  | succ n ih =>
    rcases ih with ⟨hd, hk⟩ | h
    · have ht := he n
      rw [readerSteps_succ]
      cases hμ : μs n with
      | write =>
        rw [hμ] at ht; change ss (n + 1) = _ at ht
        left; rw [ht]; simp only [hd]; exact ⟨by simp, hd ▸ hk⟩
      | read =>
        rw [hμ] at ht; obtain ⟨hlt, ht⟩ := ht; change ss (n + 1) = _ at ht
        left; rw [ht]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]; constructor <;> omega
      | finish => exact absurd hμ (hnf n)
    · exact .inr h

/-- With a pin, in any infinite execution from a start (no chunk read yet), once the reader has taken `K + 1`
steps it has finished, whatever the writer did. -/
theorem pinned_finishes {ss : ωSequence St} {μs : ωSequence Lbl} (he : (pinned K).OmegaExecution ss μs)
    (h0 : (ss 0).done = 0) {n : Nat} (hn : K + 1 ≤ readerSteps μs n) : ∃ i, μs i = .finish := by
  by_contra hno
  rcases pinned_done K he (fun i h => hno ⟨i, h⟩) n with ⟨hd, hk⟩ | h
  · omega
  · omega

end Lib.Divergence
