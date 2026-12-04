-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (tchajed/database-stream-processing-theory, src/stream.lean) to Lean 4.
import Mathlib.Order.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Streams

A stream over a type `a` is a `ℕ → a`.  `agree_upto n s s'`, written `s ==n== s'`, says that `s` and `s'`
agree on all indices in `0..n` (inclusive).
-/

universe u v

namespace DBSP

/-- A stream is an infinite sequence of elements from `a`; the index is (discrete) time. -/
def Stream (a : Type u) : Type u := ℕ → a

variable {a : Type u}

instance : CoeFun (Stream a) (fun _ => ℕ → a) := ⟨id⟩

/-- `s₁ ==n== s₂`: the streams are equal up to and including time `n`. -/
def agree_upto (n : ℕ) (s₁ s₂ : Stream a) : Prop := ∀ t ≤ n, s₁ t = s₂ t

notation:35 s:36 " ==" n:max "== " s':36 => agree_upto n s s'

instance stream_po [PartialOrder a] : PartialOrder (Stream a) :=
  inferInstanceAs (PartialOrder (ℕ → a))

theorem stream_le_ext [PartialOrder a] (s1 s2 : Stream a) : (s1 ≤ s2) = (∀ t, s1 t ≤ s2 t) := rfl

instance stream_zero [Zero a] : Zero (Stream a) := ⟨fun _ => 0⟩

@[simp] theorem stream_zero_apply [Zero a] (t : ℕ) : (0 : Stream a) t = 0 := rfl

@[refl] theorem agree_refl (n : ℕ) (s : Stream a) : s ==n== s := fun _ _ => rfl

@[symm] theorem agree_symm (n : ℕ) (s1 s2 : Stream a) : (s1 ==n== s2) → (s2 ==n== s1) :=
  fun h i hle => (h i hle).symm

@[trans] theorem agree_trans {n : ℕ} (s1 s2 s3 : Stream a) :
    (s1 ==n== s2) → (s2 ==n== s3) → (s1 ==n== s3) :=
  fun h12 h23 i hle => (h12 i hle).trans (h23 i hle)

theorem agree_everywhere_eq (s s' : Stream a) : s = s' ↔ ∀ n, s ==n== s' := by
  constructor
  · rintro rfl n; exact agree_refl n s
  · intro h; funext n; exact h n n le_rfl

theorem agree_upto_weaken {s s' : Stream a} (n n' : ℕ) : (s ==n== s') → n' ≤ n → (s ==n'== s') :=
  fun heq hle i hi => heq i (by omega)

theorem agree_upto_weaken1 {s s' : Stream a} (n : ℕ) : (s ==n.succ== s') → (s ==n== s') :=
  fun heq => agree_upto_weaken n.succ n heq (by omega)

theorem agree_upto_0 (s s' : Stream a) : (s ==0== s') ↔ s 0 = s' 0 := by
  constructor
  · intro h; exact h 0 le_rfl
  · intro h0 t hle
    obtain rfl : t = 0 := by omega
    exact h0

theorem agree_upto_extend (n : ℕ) (s s' : Stream a) :
    (s ==n== s') → s n.succ = s' n.succ → (s ==n.succ== s') := by
  intro hagree heq i hle
  rcases Nat.lt_or_ge n i with h | h
  · obtain rfl : i = n.succ := by omega
    exact heq
  · exact hagree i h

namespace cutting

variable [Zero a]

/-- A stream that matches `s` before time `t` and is 0 afterward. -/
def cut (s : Stream a) (t : ℕ) : Stream a := fun i => if i < t then s i else 0

theorem cut_at_0 (s : Stream a) : cut s 0 = 0 := by
  funext n; simp [cut]

theorem cut_0 (t : ℕ) : cut (0 : Stream a) t = 0 := by
  funext n; unfold cut; split_ifs <;> rfl

theorem cut_cut (s : Stream a) (t1 t2 : ℕ) : cut (cut s t1) t2 = cut s (min t1 t2) := by
  funext i; simp only [cut]
  split_ifs <;> first | rfl | omega

theorem cut_comm (s : Stream a) (t1 t2 : ℕ) : cut (cut s t1) t2 = cut (cut s t2) t1 := by
  rw [cut_cut, cut_cut, min_comm]

theorem cut_idem (s : Stream a) (t : ℕ) : cut (cut s t) t = cut s t := by
  rw [cut_cut, min_self]

/-- `agree_upto` is equality of the cuts. -/
theorem agree_upto_cut (s1 s2 : Stream a) (n : ℕ) : (s1 ==n== s2) ↔ cut s1 n.succ = cut s2 n.succ := by
  constructor
  · intro heq; funext t; simp only [cut]
    split_ifs with h
    · exact heq t (by omega)
    · rfl
  · intro heq t hle
    have h := congrFun heq t
    simp only [cut, show t < n.succ by omega, ite_true] at h
    exact h

theorem cut_agree_succ (s1 s2 : Stream a) (t : ℕ) :
    cut s1 t = cut s2 t → s1 t = s2 t → cut s1 t.succ = cut s2 t.succ := by
  cases t with
  | zero =>
    intro _ heq; funext n; simp only [cut]
    split_ifs with h
    · obtain rfl : n = 0 := by omega
      exact heq
    · rfl
  | succ t =>
    rw [← agree_upto_cut, ← agree_upto_cut]
    exact agree_upto_extend t s1 s2

theorem agree_with_cut (s : Stream a) (n : ℕ) : s ==n== cut s n.succ := by
  rw [agree_upto_cut, cut_idem]

end cutting
end DBSP
