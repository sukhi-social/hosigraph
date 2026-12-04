-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/operators.lean) to Lean 4.  Notation changes: `↑↑f` is `lifting f`, `↑²f` is
-- `lifting2 f`, `z⁻¹` is `delay`, and the coercion of a pair of streams is `sprod`.
import DBSP.Stream
import Mathlib.Algebra.Group.Prod

/-!
# DBSP operators

The DBSP core constructs (lifting, delay, and fixpoints) and the properties of causality, time invariance,
and strict causality.  Only a `0 : a` is assumed, with no further properties.
-/

namespace DBSP

/-- An operator is a function between streams. -/
abbrev operator (a b : Type) : Type := Stream a → Stream b

/-- A function on two streams. -/
abbrev operator2 (a b c : Type) : Type := Stream a → Stream b → Stream c

/-- Pointwise lifting of a function to an operator (the paper's `↑f`). -/
def lifting {a b : Type} (f : a → b) : operator a b := fun s n => f (s n)

@[simp] theorem lifting_eq {a b : Type} (f : a → b) (s : Stream a) (n : ℕ) : lifting f s n = f (s n) := rfl

/-- Lift a curried function. -/
def lifting2 {a b c : Type} (f : a → b → c) : operator2 a b c := fun s1 s2 n => f (s1 n) (s2 n)

@[simp] theorem lifting2_apply {a b c : Type} (f : a → b → c) (s1 : Stream a) (s2 : Stream b) (n : ℕ) :
    lifting2 f s1 s2 n = f (s1 n) (s2 n) := rfl

@[simp] theorem lifting_id {a : Type} : lifting (fun (x : a) => x) = id := rfl

variable {a : Type} [Zero a]
variable {b : Type} [Zero b]
variable {c : Type} [Zero c]

/-- Two streams as one stream of pairs. -/
def sprod {a b : Type} : Stream a × Stream b → Stream (a × b) := fun s n => (s.1 n, s.2 n)

@[simp] theorem sprod_apply (s : Stream a × Stream b) (n : ℕ) : sprod s n = (s.1 n, s.2 n) := rfl

/-- A curried `operator2` as an ordinary operator over a tuple. -/
def uncurry_op (T : operator2 a b c) : operator (a × b) c :=
  fun s => T (lifting Prod.fst s) (lifting Prod.snd s)

theorem uncurry_op_intro (T : operator2 a b c) (s1 : Stream a) (s2 : Stream b) :
    T s1 s2 = uncurry_op T (sprod (s1, s2)) := rfl

theorem lifting_distributivity {a b c : Type} (f : a → b) (g : b → c) :
    lifting (g ∘ f) = lifting g ∘ lifting f := rfl

theorem lifting_comp {a b c : Type} (f : a → b) (g : b → c) (s : Stream a) :
    lifting (fun x => g (f x)) s = lifting g (lifting f s) := rfl

theorem lifting2_comp {a b c d e : Type} (f : a → c) (g : b → d) (T : c → d → e) (s1 : Stream a) (s2 : Stream b) :
    lifting2 (fun x y => T (f x) (g y)) s1 s2 = lifting2 T (lifting f s1) (lifting g s2) := rfl

theorem lifting2_comp' {a b c d e : Type} (f : a → c) (g : b → d) (T : c → d → e) :
    lifting2 (fun x y => T (f x) (g y)) = fun s1 s2 => lifting2 T (lifting f s1) (lifting g s2) := rfl

/-- The delay operator `z⁻¹`: shifts a stream by one step, inserting 0 at time 0. -/
def delay : operator a a := fun s t => if t = 0 then 0 else s (t - 1)

/-- Time invariance: the operator commutes with delay. -/
def time_invariant (S : operator a b) : Prop := ∀ s, S (delay s) = delay (S s)

theorem time_invariant_comp (S : operator a b) : time_invariant S ↔ S ∘ delay = delay ∘ S := by
  constructor
  · intro h; funext s; exact h s
  · intro h s; exact congrFun h s

/-- A lifted function is time invariant iff it preserves zero. -/
theorem lifting_time_invariance (f : a → b) : time_invariant (lifting f) ↔ f 0 = 0 := by
  constructor
  · intro h
    have heq := congrFun (h 0) 0
    simpa [delay, lifting] using heq
  · intro h0 s; funext t
    simp only [delay, lifting]
    split_ifs <;> simp_all

theorem lifting_time_invariant (f : a → b) : f 0 = 0 → time_invariant (lifting f) :=
  (lifting_time_invariance f).mpr

@[simp] theorem delay_t_0 (s : Stream a) : delay s 0 = 0 := rfl

@[simp] theorem delay_0 : delay (0 : Stream a) = 0 := by
  funext t; simp [delay]

@[simp] theorem delay_succ (s : Stream a) (n : ℕ) : delay s n.succ = s n := rfl

theorem delay_sub_1 (s : Stream a) (n : ℕ) : 0 < n → delay s n = s (n - 1) := by
  intro h; simp [delay, show n ≠ 0 by omega]

theorem delay_eq_at (s1 s2 : Stream a) (t : ℕ) :
    (0 < t → s1 (t - 1) = s2 (t - 1)) → delay s1 t = delay s2 t := by
  intro heq; simp only [delay]; split_ifs with h
  · rfl
  · exact heq (by omega)

theorem time_invariant_0_0 (S : operator a b) : time_invariant S → S 0 0 = 0 := by
  intro hti
  have h := congrFun (hti 0) 0
  simpa using h

theorem time_invariant_t {S : operator a b} (h : time_invariant S) :
    ∀ s t, S (delay s) t = delay (S s) t :=
  fun s t => congrFun (h s) t

/-- Zero preservation over zero streams. -/
theorem time_invariant_zpp (S : operator a b) : time_invariant S → S 0 = 0 := by
  intro hti; funext t
  induction t with
  | zero => exact time_invariant_0_0 S hti
  | succ t ih =>
    rw [← delay_0, time_invariant_t hti]; exact ih

theorem lift_time_invariant (f : a → b) : f 0 = 0 → time_invariant (lifting f) :=
  lifting_time_invariant f

theorem delay_time_invariant : time_invariant (@delay a _) := fun _ => rfl

theorem lifting2_time_invariant (f : a → b → c) : time_invariant (uncurry_op (lifting2 f)) ↔ f 0 0 = 0 := by
  constructor
  · intro h; exact congrFun (h 0) 0
  · intro h0 s; funext t
    simp only [delay, lifting2, uncurry_op, lifting]
    split_ifs <;> simp_all

/-- A causal operator depends at time `t` only on inputs up to `t`. -/
def causal (S : operator a b) : Prop := ∀ (s s' : Stream a) t, (s ==t== s') → S s t = S s' t

@[simp] theorem lifting_causal (f : a → b) : causal (lifting f) := by
  intro s s' t hpre; simp [lifting, hpre t le_rfl]

theorem delay_causal : causal (@delay a _) := by
  intro s s' t hpre; simp only [delay]; split_ifs
  · rfl
  · exact hpre _ (by omega)

theorem causal_comp_causal (S1 : operator a b) (h1 : causal S1) (S2 : operator b c) (h2 : causal S2) :
    causal (fun s => S2 (S1 s)) := by
  intro s1 s2 n heq
  apply h2; intro i hle; apply h1; intro j hj; exact heq j (by omega)

theorem causal_respects_agree_upto (S : operator a b) (h : causal S) (s1 s2 : Stream a) (n : ℕ) :
    (s1 ==n== s2) → (S s1 ==n== S s2) := by
  intro heq m hle; apply h; intro i hi; exact heq i (by omega)

theorem causal_to_agree (S : operator a b) :
    causal S ↔ (∀ s1 s2 n, (s1 ==n== s2) → (S s1 ==n== S s2)) := by
  constructor
  · intro h s1 s2 n; exact causal_respects_agree_upto S h s1 s2 n
  · intro heq_n s1 s2 t hagree; exact heq_n _ _ t hagree t le_rfl

/-- Causality for two-argument operators. -/
theorem causal2 (T : operator2 a b c) :
    causal (uncurry_op T) ↔
      (∀ s1 s1' s2 s2' n, (s1 ==n== s1') → (s2 ==n== s2') → T s1 s2 n = T s1' s2' n) := by
  constructor
  · intro hcausal s1 s1' s2 s2' n h1 h2
    have h := hcausal (sprod (s1, s2)) (sprod (s1', s2')) n
    apply h
    intro i hle; simp [h1 i hle, h2 i hle]
  · intro h s s' t heq
    apply h
    · intro i hle; simp [lifting, heq i hle]
    · intro i hle; simp [lifting, heq i hle]

theorem causal2_agree (T : operator2 a b c) :
    causal (uncurry_op T) →
      (∀ s1 s1' s2 s2' n, (s1 ==n== s1') → (s2 ==n== s2') → (T s1 s2 ==n== T s1' s2')) := by
  rw [causal2]; intro hcausal s1 s1' s2 s2' n heq1 heq2 m hle
  exact hcausal _ _ _ _ _ (agree_upto_weaken n m heq1 hle) (agree_upto_weaken n m heq2 hle)

theorem uncurry_op_lifting {d : Type} [AddCommGroup d] (f : c → d) (t : Stream a → Stream b → Stream c) :
    uncurry_op (fun (x : Stream a) (y : Stream b) => lifting f (t x y)) = lifting f ∘ uncurry_op t := rfl

theorem causal_uncurry_op_fixed (T : operator2 a b b) : causal (uncurry_op T) → ∀ s, causal (T s) := by
  intro hcausal s s' s'' n heq
  rw [causal2] at hcausal
  exact hcausal _ _ _ _ _ (agree_refl n s) heq

theorem lifting_lifting2_comp {d : Type} [Zero d] (f : c → d) (g : a → b → c) :
    ∀ s1 s2, lifting f (lifting2 g s1 s2) = lifting2 (fun x y => f (g x y)) s1 s2 := fun _ _ => rfl

theorem uncurry_op_lifting2 (f : a → b → c) :
    uncurry_op (lifting2 f) = lifting (fun (xy : a × b) => f xy.1 xy.2) := rfl

/-- Strictly causal: the output at `t` depends only on inputs before `t`. -/
def strict (S : operator a b) : Prop := ∀ (s s' : Stream a) t, (∀ i < t, s i = s' i) → S s t = S s' t

theorem strict_unique_zero (S : operator a b) (h : strict S) : ∀ s s', S s 0 = S s' 0 :=
  fun s s' => h s s' 0 (fun i hi => absurd hi (Nat.not_lt_zero i))

theorem strict_causal_to_causal (S : operator a b) : strict S → causal S :=
  fun hstrict s s' t hpre => hstrict s s' t (fun i hi => hpre i (by omega))

theorem delay_strict : strict (@delay a _) := by
  intro s s' t hpre; simp only [delay]; split_ifs
  · rfl
  · exact hpre _ (by omega)

theorem causal_strict_strict (F : operator a b) (hstrict : strict F) (T : operator b c) (hcausal : causal T) :
    strict (fun α => T (F α)) := by
  intro s1 s2 n hagree
  apply hcausal; intro i hle; apply hstrict; intro j hj; exact hagree j (by omega)

theorem strict_causal_strict (F : operator a b) (hcausal : causal F) (T : operator b c) (hstrict : strict T) :
    strict (fun α => T (F α)) := by
  intro s1 s2 n hagree
  apply hstrict; intro i hle; apply hcausal; intro j hj; exact hagree j (by omega)

/-- `nth F n` is `F (F ... (F 0))` with `n+1` copies of `F`. -/
def nth (F : operator a a) : ℕ → Stream a
  | 0 => F 0
  | n + 1 => F (nth F n)

@[simp] theorem nth_0 (F : operator a a) : nth F 0 = F 0 := rfl

@[simp] theorem nth_succ (F : operator a a) (n : ℕ) : nth F n.succ = F (nth F n) := rfl

/-- The fixpoint of a strict operator: a solution of `α = F α` (`fix_eq`), and the only one (`fix_unique`). -/
def fix (F : operator a a) : Stream a := fun t => nth F t t

@[simp] theorem fix_0 (F : operator a a) : fix F 0 = F 0 0 := rfl

theorem strict_zpp_zero (S : operator a b) (hstrict : strict S) (hzpp : S 0 0 = 0) : ∀ s, S s 0 = 0 :=
  fun s => (strict_unique_zero S hstrict s 0).trans hzpp

theorem strict_agree_at_next (S : operator a b) (hstrict : strict S) :
    ∀ s s' n, (s ==n== s') → S s n.succ = S s' n.succ :=
  fun s s' n hagree => hstrict s s' _ (fun i hi => hagree i (by omega))

theorem agree_upto_strict_extend (S : operator a b) (hstrict : strict S) (s s' : Stream a) :
    ∀ n, (s ==n== s') → (S s ==n.succ== S s') :=
  fun n hagree t hle => hstrict s s' t (fun i hi => hagree i (by omega))

theorem strict_as_agree_upto (S : operator a b) :
    strict S ↔ ((∀ s s', S s ==0== S s') ∧ ∀ s s' n, (s ==n== s') → (S s ==n.succ== S s')) := by
  constructor
  · intro hstrict
    refine ⟨fun s s' => ?_, fun s s' n h => agree_upto_strict_extend S hstrict s s' n h⟩
    rw [agree_upto_0]; exact strict_unique_zero S hstrict s s'
  · rintro ⟨h_zpp, h_ext⟩ s s' t hagree
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact h_zpp s s' 0 le_rfl
    · exact h_ext _ _ (t - 1) (fun i hi => hagree i (by omega)) t (by omega)

theorem delay_succ_upto (s1 s2 : Stream a) (n : ℕ) : (s1 ==n== s2) → (delay s1 ==n.succ== delay s2) := by
  intro heqn t hle; simp only [delay]; split_ifs
  · rfl
  · exact heqn _ (by omega)

private theorem nth_fix_agree_aux (F : operator a a) (hstrict : strict F) (n : ℕ) :
    (nth F n ==n== fix F) ∧ (fix F ==n== F (fix F)) := by
  induction n with
  | zero =>
    rw [agree_upto_0, agree_upto_0]
    exact ⟨rfl, strict_unique_zero F hstrict _ _⟩
  | succ n ih =>
    obtain ⟨h_fix, h_unfold⟩ := ih
    have h : F (nth F n) ==n.succ== F (fix F) := agree_upto_strict_extend _ hstrict _ _ n h_fix
    have h2 : fix F ==n.succ== F (fix F) :=
      agree_upto_extend n _ _ h_unfold (strict_agree_at_next _ hstrict _ _ n h_fix)
    exact ⟨agree_trans _ _ _ h (agree_symm _ _ _ h2), h2⟩

/-- The key characterization of `fix F`. -/
theorem fix_eq (F : operator a a) (hstrict : strict F) : fix F = F (fix F) := by
  funext t; exact (nth_fix_agree_aux F hstrict t).2 t le_rfl

protected theorem fixpoints_unique (F : operator a a) (hstrict : strict F) (α β : Stream a) :
    α = F α → β = F β → α = β := by
  intro hα hβ
  rw [agree_everywhere_eq]; intro n
  induction n with
  | zero => rw [hα, hβ, agree_upto_0]; exact strict_unique_zero F hstrict _ _
  | succ n ih => rw [hα, hβ]; exact agree_upto_strict_extend F hstrict _ _ n ih

theorem fix_unique (F : operator a a) (hstrict : strict F) (α : Stream a) (h_fix : α = F α) : α = fix F :=
  DBSP.fixpoints_unique F hstrict α (fix F) h_fix (fix_eq F hstrict)

section fix2

def fix2 (F : operator (Stream a) (Stream a)) : Stream (Stream a) := fun n t => nth F t n t

def causal_nested (Q : operator (Stream a) (Stream b)) : Prop :=
  ∀ (s s' : Stream (Stream a)) n t, (∀ n' ≤ n, ∀ t' ≤ t, s n' t' = s' n' t') → Q s n t = Q s' n t

def strict2 (Q : operator (Stream a) (Stream b)) : Prop :=
  ∀ (s s' : Stream (Stream a)) n t, (∀ n' ≤ n, ∀ t' < t, s n' t' = s' n' t') → Q s n t = Q s' n t

theorem strict2_is_causal_nested (Q : operator (Stream a) (Stream b)) : strict2 Q → causal_nested Q :=
  fun hstrict s s' n t heq => hstrict s s' n t (fun n' hn t' ht => heq n' hn t' (by omega))

theorem strict2_agree_0 (F : operator (Stream a) (Stream b)) (hstrict : strict2 F) :
    ∀ s s' n, F s n 0 = F s' n 0 :=
  fun s s' n => hstrict s s' n 0 (fun _ _ t' ht => absurd ht (Nat.not_lt_zero t'))

theorem strict2_eq_0 (F : operator (Stream a) (Stream b)) (hstrict : strict2 F) : ∀ s n, F s n 0 = F 0 n 0 :=
  fun s n => strict2_agree_0 F hstrict s 0 n

def agree_upto2 (t : ℕ) (s1 s2 : Stream (Stream a)) : Prop := ∀ n, ∀ t' ≤ t, s1 n t' = s2 n t'

theorem agree_upto2_symm (t : ℕ) (s1 s2 : Stream (Stream a)) : agree_upto2 t s1 s2 → agree_upto2 t s2 s1 :=
  fun h n t' hle => (h n t' hle).symm

theorem agree_upto2_trans (t : ℕ) (s1 s2 s3 : Stream (Stream a)) :
    agree_upto2 t s1 s2 → agree_upto2 t s2 s3 → agree_upto2 t s1 s3 :=
  fun h1 h2 n t' hle => (h1 n t' hle).trans (h2 n t' hle)

theorem agree_upto2_0 (s1 s2 : Stream (Stream a)) : agree_upto2 0 s1 s2 ↔ ∀ n, s1 n 0 = s2 n 0 := by
  constructor
  · intro h n; exact h n 0 le_rfl
  · intro h n t' hle; obtain rfl : t' = 0 := by omega
    exact h n

theorem agree_upto2_extend (t : ℕ) (s s' : Stream (Stream a)) :
    agree_upto2 t s s' → (∀ n, s n t.succ = s' n t.succ) → agree_upto2 t.succ s s' := by
  intro hagree heqn n t' hle
  rcases Nat.lt_or_ge t t' with h | h
  · obtain rfl : t' = t.succ := by omega
    exact heqn n
  · exact hagree n t' h

theorem agree_upto2_strict_extend (S : operator (Stream a) (Stream b)) (hstrict : strict2 S)
    (s s' : Stream (Stream a)) : ∀ t, agree_upto2 t s s' → agree_upto2 t.succ (S s) (S s') :=
  fun t hagree n t' hle => hstrict s s' n t' (fun n' _ t'' ht'' => hagree n' t'' (by omega))

theorem strict_agree2_at_next (S : operator (Stream a) (Stream b)) (hstrict : strict2 S) :
    ∀ s s' t, agree_upto2 t s s' → ∀ n, S s n t.succ = S s' n t.succ :=
  fun s s' t hagree n => hstrict s s' n _ (fun n' _ t' ht' => hagree n' t' (by omega))

private theorem nth_fix2_agree_aux (F : operator (Stream a) (Stream a)) (hstrict : strict2 F) (t : ℕ) :
    agree_upto2 t (nth F t) (fix2 F) ∧ agree_upto2 t (fix2 F) (F (fix2 F)) := by
  induction t with
  | zero =>
    rw [agree_upto2_0, agree_upto2_0]
    exact ⟨fun n => rfl, fun n => strict2_agree_0 _ hstrict _ _ _⟩
  | succ t ih =>
    obtain ⟨h_fix, h_unfold⟩ := ih
    have h : agree_upto2 t.succ (F (nth F t)) (F (fix2 F)) := agree_upto2_strict_extend _ hstrict _ _ t h_fix
    have h2 : agree_upto2 t.succ (fix2 F) (F (fix2 F)) :=
      agree_upto2_extend t _ _ h_unfold (fun n => strict_agree2_at_next _ hstrict _ _ t h_fix n)
    exact ⟨agree_upto2_trans _ _ _ _ h (agree_upto2_symm _ _ _ h2), h2⟩

theorem fix2_eq (F : operator (Stream a) (Stream a)) (hstrict : strict2 F) : fix2 F = F (fix2 F) := by
  funext n t; exact (nth_fix2_agree_aux F hstrict t).2 n t le_rfl

theorem agree2_everywhere_eq (s1 s2 : Stream (Stream a)) : (∀ t, agree_upto2 t s1 s2) → s1 = s2 := by
  intro heq; funext n t; exact heq t n t le_rfl

protected theorem fixpoints2_unique (F : operator (Stream a) (Stream a)) (hstrict : strict2 F)
    (α β : Stream (Stream a)) : α = F α → β = F β → α = β := by
  intro hα hβ
  apply agree2_everywhere_eq; intro n
  induction n with
  | zero =>
    rw [hα, hβ]; intro n t' hle
    obtain rfl : t' = 0 := by omega
    exact strict2_agree_0 F hstrict _ _ _
  | succ n ih => rw [hα, hβ]; exact agree_upto2_strict_extend F hstrict _ _ n ih

theorem fix2_unique (F : operator (Stream a) (Stream a)) (hstrict : strict2 F) (α : Stream (Stream a))
    (h_fix : α = F α) : α = fix2 F :=
  DBSP.fixpoints2_unique F hstrict α (fix2 F) h_fix (fix2_eq F hstrict)

end fix2

theorem lifting_delay_strict2 : strict2 (lifting (@delay a _)) := by
  intro s s' n t heq
  simp only [lifting, delay]
  split_ifs
  · rfl
  · exact heq n le_rfl _ (by omega)

@[simp] theorem causal_nested_const (c : Stream (Stream b)) :
    causal_nested (fun (_ : Stream (Stream a)) => c) := fun _ _ _ _ _ => rfl

theorem causal_nested_id : causal_nested (fun (x : Stream (Stream a)) => x) :=
  fun _ _ n t heq => heq n le_rfl t le_rfl

theorem causal_nested_comp (Q1 : operator (Stream b) (Stream c)) (Q2 : operator (Stream a) (Stream b)) :
    causal_nested Q1 → causal_nested Q2 → causal_nested (fun s => Q1 (Q2 s)) :=
  fun h1 h2 s s' n t heq =>
    h1 _ _ n t (fun n' hn t' ht => h2 _ _ n' t' (fun n'' hn'' t'' ht'' => heq n'' (by omega) t'' (by omega)))

@[simp] theorem causal_nested_lifting (Q : operator a b) : causal Q → causal_nested (lifting Q) :=
  fun h s s' n t heq => h _ _ t (fun t' ht => heq n le_rfl t' ht)

theorem feedback_ckt_body_strict (F : operator b b) (hstrict : strict F) (T : operator2 a b b)
    (hcausal : causal (uncurry_op T)) (s : Stream a) : strict (fun α => T s (F α)) :=
  causal_strict_strict F hstrict (T s) (causal_uncurry_op_fixed T hcausal s)

theorem feedback_ckt_unfold (F : operator b b) (hstrict : strict F) (T : operator2 a b b)
    (hcausal : causal (uncurry_op T)) (s : Stream a) :
    fix (fun α => T s (F α)) = T s (F (fix (fun α => T s (F α)))) :=
  fix_eq _ (feedback_ckt_body_strict F hstrict T hcausal s)

theorem feedback_ckt_causal (F : operator b b) (hstrict : strict F) (T : operator2 a b b)
    (hcausal : causal (uncurry_op T)) : causal (fun s => fix (fun α => T s (F α))) := by
  have h := hcausal
  rw [causal_to_agree]
  rw [causal2] at h
  have h2 := causal2_agree _ hcausal
  intro s1 s2 n heq
  induction n with
  | zero =>
    rw [feedback_ckt_unfold _ hstrict _ hcausal s1, feedback_ckt_unfold _ hstrict _ hcausal s2,
      agree_upto_0]
    exact h _ _ _ _ 0 heq ((agree_upto_0 _ _).2 (strict_unique_zero F hstrict _ _))
  | succ n ih =>
    rw [feedback_ckt_unfold _ hstrict _ hcausal s1, feedback_ckt_unfold _ hstrict _ hcausal s2]
    exact h2 _ _ _ _ _ heq (agree_upto_strict_extend F hstrict _ _ n (ih (agree_upto_weaken1 n heq)))

end DBSP
