-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/linear.lean) to Lean 4.
import DBSP.Operators
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Linearity, differentiation, and integration

Differentiation `D` and integration `I`, based on linearity, for streams over Abelian groups.
-/

namespace DBSP

variable {a : Type} [AddCommGroup a]
variable {b : Type} [AddCommGroup b]
variable {c : Type} [AddCommGroup c]

instance stream_group : AddCommGroup (Stream a) := inferInstanceAs (AddCommGroup (ℕ → a))

@[simp] theorem stream_add_apply (s1 s2 : Stream a) (t : ℕ) : (s1 + s2) t = s1 t + s2 t := rfl
@[simp] theorem stream_sub_apply (s1 s2 : Stream a) (t : ℕ) : (s1 - s2) t = s1 t - s2 t := rfl
@[simp] theorem stream_neg_apply (s : Stream a) (t : ℕ) : (-s) t = -s t := rfl

/-- `S` is linear if `S (x + y) = S x + S y`. -/
def linear (S : operator a b) : Prop := ∀ x y, S (x + y) = S x + S y

theorem linear_add {S : operator a b} (h : linear S) : ∀ s1 s2, S (s1 + s2) = S s1 + S s2 := h

theorem linear_zero {S : operator a b} (h : linear S) : S 0 = 0 := by
  have h0 := h 0 0
  simp only [add_zero] at h0
  exact left_eq_add.mp h0

theorem linear_neg {S : operator a b} (h : linear S) : ∀ s, S (-s) = -S s := by
  intro s
  have h0 := h (-s) s
  rw [neg_add_cancel, linear_zero h] at h0
  exact eq_neg_of_add_eq_zero_left h0.symm

theorem linear_sub {S : operator a b} (h : linear S) : ∀ s1 s2, S (s1 - s2) = S s1 - S s2 := by
  intro s1 s2
  rw [sub_eq_add_neg, h, linear_neg h, ← sub_eq_add_neg]

theorem lifted_linear (f : a → b) : (∀ x y, f (x + y) = f x + f y) → linear (lifting f) := by
  intro hlin s1 s2; funext t; simp [hlin]

/-- Linear and time invariant. -/
def lti (S : operator a b) : Prop := linear S ∧ time_invariant S

theorem lti_operator_zpp (S : operator a b) : lti S → S 0 0 = 0 := fun h => time_invariant_0_0 S h.2

/-- Linear in each argument separately. -/
def bilinear (f : a → b → c) : Prop :=
  (∀ x1 x2 y, f (x1 + x2) y = f x1 y + f x2 y) ∧ (∀ x y1 y2, f x (y1 + y2) = f x y1 + f x y2)

theorem bilinear_sub_1 {f : operator2 a b c} (hblin : bilinear f) :
    ∀ x1 x2 y, f (x1 - x2) y = f x1 y - f x2 y := by
  intro x1 x2 y
  have h : linear (fun x => f x y) := fun x1 x2 => hblin.1 x1 x2 y
  exact linear_sub h x1 x2

theorem bilinear_sub_2 {f : operator2 a b c} (hblin : bilinear f) :
    ∀ x y1 y2, f x (y1 - y2) = f x y1 - f x y2 := fun x y1 y2 => linear_sub (hblin.2 x) y1 y2

theorem lifting_bilinear (f : a → b → c) : bilinear f → bilinear (lifting2 f) := by
  intro hf
  refine ⟨fun x1 x2 z => ?_, fun x1 x2 z => ?_⟩
  · funext t; simp [hf.1]
  · funext t; simp [hf.2]

theorem mul_Z_bilinear : bilinear (lifting2 (fun (z1 z2 : ℤ) => z1 * z2)) := by
  apply lifting_bilinear
  constructor <;> intros <;> ring

theorem mul_ring_bilinear {a : Type} [Ring a] : bilinear (@lifting2 a a a (fun z1 z2 => z1 * z2)) := by
  apply lifting_bilinear
  exact ⟨fun _ _ _ => right_distrib _ _ _, fun _ _ _ => left_distrib _ _ _⟩

/-- The feedback circuit: `α = S (s + z⁻¹ α)`. -/
def feedback (S : operator a a) : operator a a := fun s => fix (fun α => S (s + delay α))

theorem feedback_strict {S : operator a a} (hcausal : causal S) (s : Stream a) :
    strict (fun (α : Stream a) => S (s + delay α)) := by
  apply feedback_ckt_body_strict _ delay_strict (fun s t => S (s + t))
  rw [causal2]
  intro s1 s1' s2 s2' n h1 h2
  apply hcausal
  intro i hle; simp [h1 i hle, h2 i hle]

theorem feedback_unfold (S : operator a a) : causal S → ∀ s, feedback S s = S (s + delay (feedback S s)) :=
  fun hcausal s => fix_eq _ (feedback_strict hcausal s)

theorem delay_linear : linear (@delay a _) := by
  intro x y; funext t
  simp only [delay, stream_add_apply]
  split_ifs <;> simp

theorem add_linear : linear (uncurry_op ((· + ·) : Stream a → Stream a → Stream a)) := by
  intro x y; funext t
  simp only [uncurry_op, lifting, stream_add_apply]
  show (x t).1 + (y t).1 + ((x t).2 + (y t).2) = (x t).1 + (x t).2 + ((y t).1 + (y t).2)
  abel

theorem agree_upto_respects_add (s1 s2 s1' s2' : Stream a) (n : ℕ) :
    (s1 ==n== s1') → (s2 ==n== s2') → ((s1 + s2) ==n== (s1' + s2')) :=
  fun h1 h2 t hle => by simp [h1 t hle, h2 t hle]

theorem agree_upto_respects_sub (s1 s2 s1' s2' : Stream a) (n : ℕ) :
    (s1 ==n== s1') → (s2 ==n== s2') → ((s1 - s2) ==n== (s1' - s2')) :=
  fun h1 h2 t hle => by simp [h1 t hle, h2 t hle]

theorem feedback_time_invariant (S : operator a a) :
    causal S → time_invariant S → time_invariant (feedback S) := by
  intro hcausal hti s
  rw [agree_everywhere_eq]
  intro n
  induction n with
  | zero =>
    rw [agree_upto_0, feedback_unfold _ hcausal (delay s), ← delay_linear, time_invariant_t hti]
    rfl
  | succ n ih =>
    rw [feedback_unfold _ hcausal, ← delay_linear, hti]
    apply delay_succ_upto
    have h : (s + feedback S (delay s)) ==n== (s + delay (feedback S s)) :=
      agree_upto_respects_add _ _ _ _ n (agree_refl n s) ih
    have heq := causal_respects_agree_upto _ hcausal _ _ _ h
    rw [← feedback_unfold _ hcausal s] at heq
    exact heq

theorem feedback_causal (S : operator a a) : causal S → causal (feedback S) := by
  intro hcausal
  have h := hcausal
  rw [causal_to_agree] at h ⊢
  intro s1 s2 n heq
  induction n with
  | zero =>
    rw [feedback_unfold _ hcausal s1, feedback_unfold _ hcausal s2]
    apply h
    rw [agree_upto_0] at heq ⊢
    simp [heq]
  | succ n ih =>
    rw [feedback_unfold _ hcausal s1, feedback_unfold _ hcausal s2]
    apply h
    exact agree_upto_respects_add _ _ _ _ _ heq (delay_succ_upto _ _ n (ih (agree_upto_weaken1 n heq)))

theorem feedback_linear (S : operator a a) : causal S → lti S → linear (feedback S) := by
  intro hcausal ⟨hlin, _⟩ s1 s2
  symm
  apply fix_unique _ (feedback_strict hcausal (s1 + s2))
  conv_lhs => rw [feedback_unfold _ hcausal s1, feedback_unfold _ hcausal s2]
  rw [← hlin, delay_linear]
  congr 1
  abel

theorem feedback_lti (S : operator a a) : causal S → lti S → lti (feedback S) :=
  fun hcausal hlti => ⟨feedback_linear S hcausal hlti, feedback_time_invariant S hcausal hlti.2⟩

/-- The derivative: `(D s)(t) = s(t) - s(t - 1)`, and `(D s)(0) = s(0)`. -/
def D : operator a a := fun s => s - delay s

@[simp] theorem derivative_causal : causal (@D a _) := by
  rw [causal_to_agree]
  intro s s' t hagree
  exact agree_upto_respects_sub _ _ _ _ _ hagree (agree_upto_weaken1 _ (delay_succ_upto _ _ t hagree))

theorem derivative_time_invariant : time_invariant (@D a _) := by
  intro s
  simp only [D]
  rw [linear_sub delay_linear]

theorem derivative_linear : linear (@D a _) := by
  intro s1 s2
  simp only [D]
  rw [delay_linear]
  abel

theorem derivative_lti : lti (@D a _) := ⟨derivative_linear, derivative_time_invariant⟩

/-- The integral: the sum of the changes so far, `I = feedback id`. -/
def I : operator a a := feedback id

protected theorem id_causal : causal (@id (Stream a)) := fun _ _ t heq => heq t le_rfl

protected theorem id_time_invariant : time_invariant (@id (Stream a)) := fun _ => rfl

protected theorem id_lti : lti (@id (Stream a)) := ⟨fun _ _ => rfl, DBSP.id_time_invariant⟩

@[simp] theorem integral_causal : causal (@I a _) := feedback_causal _ DBSP.id_causal

theorem integral_lti : lti (@I a _) := feedback_lti _ DBSP.id_causal DBSP.id_lti

theorem integral_time_invariant : time_invariant (@I a _) := integral_lti.2

theorem integral_linear : linear (@I a _) := integral_lti.1

theorem integral_unfold : ∀ (s : Stream a), I s = s + delay (I s) :=
  fun s => feedback_unfold _ DBSP.id_causal s

/-- The sum of `s[0] .. s[n-1]`: a closed form of the integral, offset by 1 (`integral_sum_vals`). -/
def sum_vals (s : Stream a) : ℕ → a
  | 0 => 0
  | n + 1 => s n + sum_vals s n

@[simp] theorem sum_vals_0 (s : Stream a) : sum_vals s 0 = 0 := rfl

@[simp] theorem sum_vals_succ (s : Stream a) (n : ℕ) : sum_vals s (n + 1) = s n + sum_vals s n := rfl

theorem sum_vals_1 (s : Stream a) : sum_vals s 1 = s 0 := by simp

theorem sum_vals_zero (s : Stream a) : (∀ n, s n = 0) → ∀ (n : ℕ), sum_vals s n = 0 := by
  intro hz n
  induction n with
  | zero => rfl
  | succ n ih => simp [hz, ih]

@[simp] theorem integral_0 (s : Stream a) : I s 0 = s 0 := by
  rw [integral_unfold]; simp

theorem integral_sum_vals (s : Stream a) (n : ℕ) : I s n = sum_vals s n.succ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_unfold, stream_add_apply, delay_succ, ih]; rfl

@[simp] theorem integral_zpp : I (0 : Stream a) = 0 := by
  funext t
  rw [integral_sum_vals]; exact sum_vals_zero _ (fun _ => rfl) _

@[simp] theorem derivative_0 (s : Stream a) : D s 0 = s 0 := by
  simp [D]

theorem derivative_difference_t (s : Stream a) (t : ℕ) : 0 < t → D s t = s t - s (t - 1) := by
  intro hnz
  simp [D, delay, show t ≠ 0 by omega]

@[simp] theorem derivative_zpp : D (0 : Stream a) = 0 := by
  funext t; simp [D]

theorem add_causal : causal (uncurry_op ((· + ·) : operator2 a a a)) := by
  intro s s' t heq
  simp [uncurry_op, lifting, heq t le_rfl]

theorem sum_causal (f g : operator a b) : causal f → causal g → causal (fun x => f x + g x) := by
  intro hf hg s s' t heq
  simp [hf s s' t heq, hg s s' t heq]

theorem sum_causal_nested (f g : operator (Stream a) (Stream b)) :
    causal_nested f → causal_nested g → causal_nested (fun x => f x + g x) := by
  intro hf hg s s' n t heq
  simp [hf s s' n t heq, hg s s' n t heq]

theorem sum_vals_succ_n (s : Stream a) (t : ℕ) : sum_vals (D s) t.succ = s t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_vals_succ, ih, derivative_difference_t _ _ (by omega)]
    simp

@[simp] theorem derivative_integral (s : Stream a) : I (D s) = s := by
  funext t; rw [integral_sum_vals, sum_vals_succ_n]

@[simp] theorem integral_derivative (s : Stream a) : D (I s) = s := by
  simp only [D]
  conv_lhs => arg 1; rw [integral_unfold]
  abel

theorem derivative_integral_inverse (α s : Stream a) : α = I s ↔ D α = s := by
  constructor
  · rintro rfl; exact integral_derivative s
  · rintro rfl; exact (derivative_integral α).symm

theorem i_d_comp : I ∘ D = @id (Stream a) := by funext s; simp

theorem d_i_comp : D ∘ I = @id (Stream a) := by funext s; simp

theorem lifting_linear (f : a → b) : (∀ x y, f (x + y) = f x + f y) → linear (lifting f) :=
  lifted_linear f

theorem lifting_lti (f : a → b) : (∀ x y, f (x + y) = f x + f y) → lti (lifting f) := by
  intro hlin
  refine ⟨lifting_linear f hlin, lifting_time_invariant f ?_⟩
  have h0 := hlin 0 0
  simp only [add_zero] at h0
  exact left_eq_add.mp h0

theorem derivative_sprod (s1 : Stream a) (s2 : Stream b) : D (sprod (s1, s2)) = sprod (D s1, D s2) := by
  funext t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · simp [derivative_difference_t _ _ ht]

theorem sum_vals_sprod (s1 : Stream a) (s2 : Stream b) (n : ℕ) :
    sum_vals (sprod (s1, s2)) n = (sum_vals s1 n, sum_vals s2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem integral_sprod (s1 : Stream a) (s2 : Stream b) : I (sprod (s1, s2)) = sprod (I s1, I s2) := by
  funext t
  simp [integral_sum_vals, sum_vals_sprod]

theorem sum_vals_lift (f : a → b) (s : Stream a) (hlin : ∀ x y, f (x + y) = f x + f y) (h0 : f 0 = 0)
    (n : ℕ) : sum_vals (lifting f s) n = f (sum_vals s n) := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => simp [ih, hlin]

theorem integral_lift_comm (f : a → b) (s : Stream a) :
    (∀ x y, f (x + y) = f x + f y) → I (lifting f s) = lifting f (I s) := by
  intro hlin
  have h0 : f 0 = 0 := by
    have := hlin 0 0
    simp only [add_zero] at this
    exact left_eq_add.mp this
  funext t
  simp only [lifting_eq, integral_sum_vals]
  exact sum_vals_lift f s hlin h0 _

theorem integral_fst_comm (s : Stream (a × b)) : I (lifting Prod.fst s) = lifting Prod.fst (I s) :=
  integral_lift_comm _ _ (fun _ _ => rfl)

theorem integral_snd_comm (s : Stream (a × b)) : I (lifting Prod.snd s) = lifting Prod.snd (I s) :=
  integral_lift_comm _ _ (fun _ _ => rfl)

end DBSP
