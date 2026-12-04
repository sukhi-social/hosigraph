-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/incremental.lean) to Lean 4.  `Q^Δ` is written `incremental Q`, `T^Δ2` is
-- `incremental2 T`.  Of the three proofs of `bilinear_incremental`, the forward one is kept.
import DBSP.Linear

/-!
# Incremental version of an operator

For any `Q : operator a b`, its incremental version is `Q^Δ := D ∘ Q ∘ I`: it takes a stream of changes and
outputs a stream of changes.
-/

namespace DBSP

section groups

variable {a : Type} [AddCommGroup a]
variable {b : Type} [AddCommGroup b]
variable {c : Type} [AddCommGroup c]

/-- `Q^Δ`: integrate the input, apply `Q`, differentiate the output. -/
def incremental (Q : operator a b) : operator a b := fun s => D (Q (I s))

theorem incremental_unfold (Q : operator a b) (s : Stream a) : incremental Q s = D (Q (I s)) := rfl

/-- `T^Δ2`, for curried operators. -/
def incremental2 (T : operator2 a b c) : operator2 a b c := fun s1 s2 => D (T (I s1) (I s2))

theorem incremental2_unfold (Q : operator2 a b c) (s1 : Stream a) (s2 : Stream b) :
    incremental2 Q s1 s2 = D (Q (I s1) (I s2)) := rfl

private def incremental_inv (Q : operator a b) : operator a b := I ∘ Q ∘ D

theorem incremental_inversion_l : Function.LeftInverse (@incremental a _ b _) incremental_inv := by
  intro Q; funext s; simp [incremental, incremental_inv]

theorem incremental_inversion_r : Function.RightInverse (@incremental a _ b _) incremental_inv := by
  intro Q; funext s; simp [incremental, incremental_inv]

theorem incremental_bijection : Function.Bijective (@incremental a _ b _) :=
  ⟨incremental_inversion_r.injective, incremental_inversion_l.surjective⟩

theorem delay_invariance : incremental (@delay a _) = delay := by
  funext s; rw [incremental_unfold, derivative_time_invariant, integral_derivative]

theorem integral_invariance : incremental (@I a _) = I := by funext s; simp [incremental]

theorem derivative_invariance : incremental (@D a _) = D := by funext s; simp [incremental]

theorem integrate_push (Q : operator a b) : Q ∘ I = I ∘ incremental Q := by funext s; simp [incremental]

theorem derivative_push (Q : operator a b) : D ∘ Q = incremental Q ∘ D := by funext s; simp [incremental]

theorem I_push (Q : operator a b) (s : Stream a) : Q (I s) = I (incremental Q s) := by simp [incremental]

theorem D_push (Q : operator a b) (s : Stream a) : D (Q s) = incremental Q (D s) := by simp [incremental]

theorem D_push2 (Q : operator2 a b c) (s1 : Stream a) (s2 : Stream b) :
    D (Q s1 s2) = incremental2 Q (D s1) (D s2) := by simp [incremental2]

theorem chain_incremental (Q1 : operator b c) (Q2 : operator a b) :
    incremental (Q1 ∘ Q2) = incremental Q1 ∘ incremental Q2 := by funext s; simp [incremental]

theorem incremental_comp (Q1 : operator b c) (Q2 : operator a b) (s : Stream a) :
    incremental (fun s => Q1 (Q2 s)) s = incremental Q1 (incremental Q2 s) := by simp [incremental]

theorem add_incremental (Q1 Q2 : operator a b) : incremental (Q1 + Q2) = incremental Q1 + incremental Q2 := by
  funext s; exact derivative_linear (Q1 (I s)) (Q2 (I s))

theorem cycle_body_strict (T : operator2 a b b) (hcausal : causal (uncurry_op T)) :
    ∀ s, strict (fun (α : Stream b) => T s (delay α)) :=
  fun s => causal_strict_strict delay delay_strict _ (causal_uncurry_op_fixed T hcausal s)

theorem cycle_body_integral_strict (T : operator2 a b b) (hcausal : causal (uncurry_op T)) :
    ∀ s, strict (fun (α : Stream b) => T (I s) (delay α)) :=
  fun s => causal_strict_strict delay delay_strict _ (causal_uncurry_op_fixed T hcausal (I s))

theorem cycle_body_incremental_strict (T : operator2 a b b) (hcausal : causal (uncurry_op T)) (s : Stream a) :
    strict (fun α => incremental2 T s (delay α)) :=
  causal_strict_strict delay delay_strict (fun α => D (T (I s) (I α)))
    (causal_comp_causal _ (causal_comp_causal _ integral_causal _ (causal_uncurry_op_fixed T hcausal (I s)))
      _ derivative_causal)

theorem cycle_incremental (T : operator2 a b b) (hcausal : causal (uncurry_op T)) :
    incremental (fun (s : Stream a) => fix (fun α => T s (delay α))) =
      fun s => fix (fun α => incremental2 T s (delay α)) := by
  funext s
  apply fix_unique _ (cycle_body_incremental_strict T hcausal s)
  show D (fix (fun α => T (I s) (delay α))) = D (T (I s) (I (delay (D (fix (fun α => T (I s) (delay α)))))))
  rw [integral_time_invariant, derivative_integral]
  congr 1
  exact fix_eq _ (cycle_body_integral_strict T hcausal s)

theorem incremental_sprod (f : operator (a × b) c) (s1 : Stream a) (s2 : Stream b) :
    incremental f (sprod (s1, s2)) = incremental2 (fun s1 s2 => f (sprod (s1, s2))) s1 s2 := by
  rw [incremental_unfold, integral_sprod]; rfl

theorem lifting_cycle_body_strict2 (T : operator2 a b b) (hcausal : causal (uncurry_op T)) :
    ∀ s, strict2 (fun (α : Stream (Stream b)) => lifting2 T s (lifting delay α)) := by
  rw [causal2] at hcausal
  intro s s1 s2 n t heq
  apply hcausal _ _ _ _ _ (agree_refl _ _)
  intro t' hle
  simp only [lifting_eq, delay]
  split_ifs
  · rfl
  · exact heq n le_rfl _ (by omega)

theorem sum_vals_nested (s : Stream (Stream a)) (n t : ℕ) : sum_vals s n t = sum_vals (fun n => s n t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_vals_succ, stream_add_apply, ih]; rfl

theorem integral_lift_time_invariant (s : Stream (Stream a)) : I (lifting delay s) = lifting delay (I s) :=
  integral_lift_comm _ _ delay_linear

theorem lift_integral_lift_time_invariant (s : Stream (Stream a)) :
    lifting I (lifting delay s) = lifting delay (lifting I s) := by
  funext n; exact integral_time_invariant (s n)

theorem lifting_delay_linear : linear (lifting (@delay a _)) := (lifting_lti _ delay_linear).1

theorem sum_vals_congr (s s' : Stream a) (m : ℕ) (h : ∀ i < m, s i = s' i) : sum_vals s m = sum_vals s' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_vals_succ, sum_vals_succ, h m (by omega), ih (fun i hi => h i (by omega))]

theorem integral_causal_nested' (s1 s2 : Stream (Stream a)) (n t : ℕ) (heq : ∀ n' ≤ n, s1 n' t = s2 n' t) :
    I s1 n t = I s2 n t := by
  rw [integral_sum_vals, integral_sum_vals, sum_vals_nested, sum_vals_nested]
  exact sum_vals_congr _ _ _ (fun i hi => heq i (by omega))

@[simp] theorem integral_causal_nested : causal_nested (@I (Stream a) _) :=
  fun s1 s2 n t heq => integral_causal_nested' s1 s2 n t (fun n' hn => heq n' hn t le_rfl)

@[simp] theorem derivative_causal_nested : causal_nested (@D (Stream a) _) := by
  intro s1 s2 n t heq
  simp only [D, stream_sub_apply, delay]
  split_ifs
  · simp [heq n le_rfl t le_rfl]
  · simp [heq n le_rfl t le_rfl, heq (n - 1) (by omega) t le_rfl]

theorem cycle_body_strict2 (T : operator2 a (Stream b) (Stream b)) (s : Stream a) :
    causal_nested (T s) → strict2 (fun α => T s (lifting delay α)) :=
  fun hcausal s1 s2 n t hseq =>
    hcausal _ _ n t (fun n' hn t' ht =>
      lifting_delay_strict2 s1 s2 n' t' (fun n'' hn'' t'' ht'' => hseq n'' (by omega) t'' (by omega)))

theorem cycle_body_incremental_strict2 (T : operator2 a (Stream b) (Stream b)) (s : Stream a) :
    causal_nested (T (I s)) → strict2 (fun α => incremental2 T s (lifting delay α)) :=
  fun hcausal s1 s2 n t hseq =>
    derivative_causal_nested _ _ n t (fun n' hn t' ht =>
      hcausal _ _ n' t' (fun n'' hn'' t'' ht'' =>
        integral_causal_nested _ _ n'' t'' (fun n3 h3 t3 ht3 =>
          lifting_delay_strict2 s1 s2 n3 t3 (fun n4 h4 t4 ht4 => hseq n4 (by omega) t4 (by omega)))))

theorem lifting_cycle (T : operator2 a b b) (hcausal : causal (uncurry_op T)) :
    lifting (fun s => fix (fun α => T s (delay α))) = fun s => fix2 (fun α => lifting2 T s (lifting delay α)) := by
  funext s
  apply fix2_unique _ (lifting_cycle_body_strict2 T hcausal s)
  funext n
  exact fix_eq _ (cycle_body_strict T hcausal (s n))

theorem cycle2_incremental (T : operator2 a (Stream b) (Stream b)) (hcausal : ∀ s, causal_nested (T s)) :
    incremental (fun (s : Stream a) => fix2 (fun α => T s (lifting delay α))) =
      fun s => fix2 (fun α => incremental2 T s (lifting delay α)) := by
  funext s
  apply fix2_unique _ (cycle_body_incremental_strict2 T s (hcausal (I s)))
  show D (fix2 (fun α => T (I s) (lifting delay α))) =
    D (T (I s) (I (lifting delay (D (fix2 (fun α => T (I s) (lifting delay α)))))))
  rw [integral_lift_time_invariant, derivative_integral]
  congr 1
  exact fix2_eq _ (cycle_body_strict2 T (I s) (hcausal (I s)))

theorem lti_incremental (Q : operator a b) (h : lti Q) : incremental Q = Q := by
  funext s
  show Q (I s) - delay (Q (I s)) = Q s
  rw [← h.2, ← linear_sub h.1]
  show Q (D (I s)) = Q s
  rw [integral_derivative]

@[simp] theorem I_incremental : incremental I = @I a _ := lti_incremental _ integral_lti

@[simp] theorem D_incremental : incremental D = @D a _ := lti_incremental _ derivative_lti

theorem delay_lti : lti (@delay a _) := ⟨delay_linear, delay_time_invariant⟩

@[simp] theorem delay_incremental : incremental delay = @delay a _ := lti_incremental _ delay_lti

theorem sprod_time_invariant (s1 : Stream a) (s2 : Stream b) :
    sprod (delay s1, delay s2) = delay (sprod (s1, s2)) := by
  funext t; simp only [sprod_apply, delay]; split_ifs <;> rfl

theorem time_invariant_map_fst (s : Stream (a × b)) (n : ℕ) :
    (delay s n).fst = delay (fun (n : ℕ) => (s n).fst) n := by
  simp only [delay]; split_ifs <;> rfl

theorem time_invariant_map_snd (s : Stream (a × b)) (n : ℕ) :
    (delay s n).snd = delay (fun (n : ℕ) => (s n).snd) n := by
  simp only [delay]; split_ifs <;> rfl

theorem time_invariant2 (T : operator2 a b c) :
    time_invariant (uncurry_op T) ↔ ∀ s1 s2, T (delay s1) (delay s2) = delay (T s1 s2) := by
  constructor
  · intro hti s1 s2
    rw [uncurry_op_intro T (delay s1), uncurry_op_intro T s1, sprod_time_invariant, hti]
  · intro h s
    have h1 : lifting Prod.fst (delay s) = delay (lifting Prod.fst s) := by
      funext t; exact time_invariant_map_fst s t
    have h2 : lifting Prod.snd (delay s) = delay (lifting Prod.snd s) := by
      funext t; exact time_invariant_map_snd s t
    show T (lifting Prod.fst (delay s)) (lifting Prod.snd (delay s)) =
      delay (T (lifting Prod.fst s) (lifting Prod.snd s))
    rw [h1, h2, h]

@[simp] theorem causal_incremental (Q : operator a b) : causal Q → causal (incremental Q) :=
  fun h => causal_comp_causal (fun s => Q (I s)) (causal_comp_causal I integral_causal Q h) D derivative_causal

theorem causal_incremental2 (Q : operator2 a b c) :
    causal (uncurry_op Q) → causal (fun s => incremental2 Q (lifting Prod.fst s) (lifting Prod.snd s)) := by
  intro h
  refine causal_comp_causal (fun s => Q (I (lifting Prod.fst s)) (I (lifting Prod.snd s))) ?_ D derivative_causal
  rw [causal2] at h
  intro s1 s2 n heq
  apply h
  · exact causal_respects_agree_upto _ integral_causal _ _ n
      (causal_respects_agree_upto _ (lifting_causal _) _ _ n heq)
  · exact causal_respects_agree_upto _ integral_causal _ _ n
      (causal_respects_agree_upto _ (lifting_causal _) _ _ n heq)

@[simp] theorem causal_nested_incremental (Q : operator (Stream a) (Stream b)) :
    causal_nested Q → causal_nested (incremental Q) :=
  fun h => causal_nested_comp D (fun s => Q (I s)) derivative_causal_nested
    (causal_nested_comp Q I h integral_causal_nested)

@[simp] theorem causal_nested_lifting2 {d : Type} [AddCommGroup d] (f : Stream b → Stream c → Stream d)
    (g : operator (Stream a) (Stream b)) (h : operator (Stream a) (Stream c)) :
    causal (uncurry_op f) → causal_nested g → causal_nested h → causal_nested (fun s => lifting2 f (g s) (h s)) := by
  intro hf hg hh s1 s2 n t heq
  rw [causal2] at hf
  apply hf
  · intro t' hle; exact hg _ _ n t' (fun n'' h'' t'' ht'' => heq n'' h'' t'' (by omega))
  · intro t' hle; exact hh _ _ n t' (fun n'' h'' t'' ht'' => heq n'' h'' t'' (by omega))

@[simp] theorem causal_nested_lifting2_incremental {d : Type} [AddCommGroup d]
    (f : Stream b → Stream c → Stream d) (g : operator (Stream a) (Stream b)) (h : operator (Stream a) (Stream c)) :
    causal (uncurry_op f) → causal_nested g → causal_nested h →
      causal_nested (fun s => incremental2 (lifting2 f) (g s) (h s)) :=
  fun hf hg hh => causal_nested_comp D _ derivative_causal_nested
    (causal_nested_lifting2 f (fun s => I (g s)) (fun s => I (h s)) hf
      (causal_nested_comp I g integral_causal_nested hg) (causal_nested_comp I h integral_causal_nested hh))

@[simp] theorem causal_lifting2 {d : Type} [AddCommGroup d] (f : b → c → d) (g : operator a b) (h : operator a c) :
    causal g → causal h → causal (fun s => lifting2 f (g s) (h s)) := by
  intro hg hh s1 s2 n heq
  simp [hg s1 s2 n heq, hh s1 s2 n heq]

@[simp] theorem causal_lifting2_incremental {d : Type} [AddCommGroup d] (f : b → c → d) (g : operator a b)
    (h : operator a c) : causal g → causal h → causal (fun s => incremental2 (lifting2 f) (g s) (h s)) :=
  fun hg hh => causal_comp_causal _
    (causal_lifting2 f (fun s => I (g s)) (fun s => I (h s)) (causal_comp_causal g hg I integral_causal)
      (causal_comp_causal h hh I integral_causal)) D derivative_causal

theorem lifting2_sum (f g : a → b → c) : lifting2 (fun x y => f x y + g x y) = lifting2 f + lifting2 g := rfl

theorem lifting2_incremental_sum (f g : a → b → c) :
    incremental2 (lifting2 (fun x y => f x y + g x y)) = incremental2 (lifting2 f) + incremental2 (lifting2 g) := by
  funext s1 s2
  exact derivative_linear (lifting2 f (I s1) (I s2)) (lifting2 g (I s1) (I s2))

theorem lifting2_incremental_comp {d e : Type} [AddCommGroup d] [AddCommGroup e] (f : b → c → d) (g : a → b)
    (h : e → c) : incremental2 (lifting2 (fun x y => f (g x) (h y))) =
      fun s1 s2 => incremental2 (lifting2 f) (incremental (lifting g) s1) (incremental (lifting h) s2) := by
  funext s1 s2
  show D (lifting2 f (lifting g (I s1)) (lifting h (I s2))) =
    D (lifting2 f (I (D (lifting g (I s1)))) (I (D (lifting h (I s2)))))
  simp only [derivative_integral]

@[simp] theorem incremental_id : incremental (fun (x : Stream a) => x) = id := by
  funext s; exact integral_derivative s

@[simp] theorem incremental_id' : incremental (@id (Stream a)) = id := by
  funext s; exact integral_derivative s

theorem lifting2_incremental_comp_1 {d : Type} [AddCommGroup d] (f : b → c → d) (g : a → b) :
    incremental2 (lifting2 (fun x y => f (g x) y)) =
      fun s1 s2 => incremental2 (lifting2 f) (incremental (lifting g) s1) s2 := by
  funext s1 s2
  show D (lifting2 f (lifting g (I s1)) (I s2)) = D (lifting2 f (I (D (lifting g (I s1)))) (I s2))
  simp only [derivative_integral]

theorem lifting2_incremental_comp_2 {d e : Type} [AddCommGroup d] [AddCommGroup e] (f : b → c → d)
    (h : e → c) : incremental2 (lifting2 (fun x y => f x (h y))) =
      fun s1 s2 => incremental2 (lifting2 f) s1 (incremental (lifting h) s2) := by
  funext s1 s2
  show D (lifting2 f (I s1) (lifting h (I s2))) = D (lifting2 f (I s1) (I (D (lifting h (I s2)))))
  simp only [derivative_integral]

end groups

section bilinear

variable {α : Type} [AddCommGroup α]
variable {β : Type} [AddCommGroup β]
variable {γ : Type} [AddCommGroup γ]

variable (times : operator2 α β γ)

/-- The incremental form of a bilinear operator: `a × b + I(z⁻¹ a) × b + a × I(z⁻¹ b)`. -/
def times_incremental : Stream α → Stream β → Stream γ :=
  fun a b => times a b + times (I (delay a)) b + times a (I (delay b))

theorem bilinear_incremental_forward_proof :
    time_invariant (uncurry_op times) → bilinear times →
      ∀ a b, incremental2 times a b = times a b + times (I (delay a)) b + times a (I (delay b)) := by
  intro hti hbil a b
  show times (I a) (I b) - delay (times (I a) (I b)) = _
  conv_lhs => arg 1; rw [integral_unfold a, integral_unfold b]
  rw [← (time_invariant2 _).mp hti, ← integral_time_invariant, ← integral_time_invariant,
    hbil.1, hbil.2, hbil.2]
  abel

theorem bilinear_incremental : time_invariant (uncurry_op times) → bilinear times →
    incremental2 times = times_incremental times := by
  intro hti hbil
  funext a b
  exact bilinear_incremental_forward_proof times hti hbil a b

end bilinear

attribute [irreducible] incremental incremental2

end DBSP
