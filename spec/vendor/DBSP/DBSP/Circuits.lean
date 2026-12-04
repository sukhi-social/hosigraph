-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/circuits.lean) to Lean 4.  The circuit type is indexed by bundled groups
-- (`Grp`) instead of types carrying instance arguments, so `denote` is plain structural recursion.
import DBSP.Incremental

/-!
# Circuits

A small deep embedding of DBSP circuits over a parameter type `Func` of primitive functions, with its
denotation as a stream operator.  Every circuit is causal, a sound strictness check, a generic
optimisation pass that is proved correct, and `incrementalize`, which is proved to compute `(denote c)^Δ`.
-/

namespace DBSP

/-- A type with its commutative group structure. -/
structure Grp where
  carrier : Type
  [inst : AddCommGroup carrier]

attribute [instance] Grp.inst

instance : CoeSort Grp Type := ⟨Grp.carrier⟩

/-- The product of two bundled groups. -/
abbrev Grp.prod (a b : Grp) : Grp := ⟨a × b⟩

/-- Circuits whose primitive functions are drawn from `Func`. -/
inductive Ckt (Func : Grp → Grp → Type) : Grp → Grp → Type 1
  | delay {a} : Ckt Func a a
  | derivative {a} : Ckt Func a a
  | integral {a} : Ckt Func a a
  | incremental {a b} (f : Ckt Func a b) : Ckt Func a b
  | lifting {a b} (f : Func a b) : Ckt Func a b
  | seq {a b c} (f1 : Ckt Func a b) (f2 : Ckt Func b c) : Ckt Func a c
  | par {a₁ b₁ a₂ b₂} (f1 : Ckt Func a₁ b₁) (f2 : Ckt Func a₂ b₂) : Ckt Func (a₁.prod a₂) (b₁.prod b₂)
  | feedback {a b} (F : Ckt Func (a.prod b) b) : Ckt Func a b

namespace Ckt

variable {Func : Grp → Grp → Type} (Func_denote : ∀ {a b : Grp}, Func a b → a → b)

/-- The stream operator a circuit denotes. -/
def denote : {a b : Grp} → Ckt Func a b → operator a b
  | _, _, .delay => DBSP.delay
  | _, _, .derivative => D
  | _, _, .integral => I
  | _, _, .incremental f => DBSP.incremental (denote f)
  | _, _, .lifting f => DBSP.lifting (Func_denote f)
  | _, _, .seq f1 f2 => fun x => denote f2 (denote f1 x)
  | _, _, .par f1 f2 => uncurry_op (fun x1 x2 => sprod (denote f1 x1, denote f2 x2))
  | _, _, .feedback F => fun s => fix (fun α => denote F (sprod (s, DBSP.delay α)))

/-- Two circuits are equivalent when they denote the same operator. -/
def equiv {a b : Grp} (f1 f2 : Ckt Func a b) : Prop := denote Func_denote f1 = denote Func_denote f2

variable {Func_denote}
variable {a b c d : Grp}

theorem equiv_refl (f : Ckt Func a b) : equiv Func_denote f f := rfl

theorem equiv_symm {f1 f2 : Ckt Func a b} : equiv Func_denote f1 f2 → equiv Func_denote f2 f1 := Eq.symm

theorem equiv_trans {f1 f2 f3 : Ckt Func a b} :
    equiv Func_denote f1 f2 → equiv Func_denote f2 f3 → equiv Func_denote f1 f3 := Eq.trans

@[simp] theorem denote_seq (f1 : Ckt Func a b) (f2 : Ckt Func b c) :
    denote Func_denote (seq f1 f2) = fun x => denote Func_denote f2 (denote Func_denote f1 x) := rfl

@[simp] theorem denote_par (f1 : Ckt Func a b) (f2 : Ckt Func c d) :
    denote Func_denote (par f1 f2) =
      uncurry_op (fun x1 x2 => sprod (denote Func_denote f1 x1, denote Func_denote f2 x2)) := rfl

@[simp] theorem denote_delay : denote Func_denote (@delay Func a) = DBSP.delay := rfl

@[simp] theorem denote_derivative : denote Func_denote (@derivative Func a) = D := rfl

@[simp] theorem denote_integral : denote Func_denote (@integral Func a) = I := rfl

@[simp] theorem denote_incremental (f : Ckt Func a b) :
    denote Func_denote (incremental f) = DBSP.incremental (denote Func_denote f) := rfl

@[simp] theorem denote_lifting (f : Func a b) :
    denote Func_denote (lifting f) = DBSP.lifting (Func_denote f) := rfl

@[simp] theorem denote_feedback (F : Ckt Func (a.prod b) b) :
    denote Func_denote (feedback F) =
      fun s => fix (fun α => denote Func_denote F (sprod (s, DBSP.delay α))) := rfl

theorem seq_assoc (f1 : Ckt Func a b) (f2 : Ckt Func b c) (f3 : Ckt Func c d) :
    equiv Func_denote (seq (seq f1 f2) f3) (seq f1 (seq f2 f3)) := rfl

/-- Every circuit denotes a causal operator. -/
theorem ckt_causal : ∀ {a b : Grp} (f : Ckt Func a b), causal (denote Func_denote f)
  | _, _, .delay => delay_causal
  | _, _, .derivative => derivative_causal
  | _, _, .integral => integral_causal
  | _, _, .incremental f => causal_incremental _ (ckt_causal f)
  | _, _, .lifting f => lifting_causal _
  | _, _, .seq f1 f2 => causal_comp_causal _ (ckt_causal f1) _ (ckt_causal f2)
  | _, _, .par f1 f2 => by
    show causal (uncurry_op _)
    rw [causal2]
    intro s1 s1' s2 s2' n h1 h2
    exact Prod.ext (ckt_causal f1 _ _ _ h1) (ckt_causal f2 _ _ _ h2)
  | _, _, .feedback F => by
    refine feedback_ckt_causal DBSP.delay delay_strict
      (fun s α => denote Func_denote F (sprod (s, α))) ?_
    rw [causal2]
    intro s1 s1' s2 s2' n h1 h2
    apply ckt_causal F
    intro m hle
    simp [h1 m hle, h2 m hle]

/-- A sound strictness check: `true` means the circuit is strict. -/
def is_strict : ∀ {a b : Grp} (f : Ckt Func a b), {b : Bool // b = true → strict (denote Func_denote f)}
  | _, _, .delay => ⟨true, fun _ => delay_strict⟩
  | _, _, .derivative => ⟨false, nofun⟩
  | _, _, .integral => ⟨false, nofun⟩
  | _, _, .incremental f =>
    match is_strict f with
    | ⟨b, h⟩ => ⟨b, fun hb => by
        have e : denote Func_denote (incremental f) = fun s => D (denote Func_denote f (I s)) :=
          funext (incremental_unfold _)
        rw [e]
        exact causal_strict_strict _ (strict_causal_strict _ integral_causal _ (h hb)) _ derivative_causal⟩
  | _, _, .lifting _ => ⟨false, nofun⟩
  | _, _, .seq f1 f2 =>
    match is_strict f1, is_strict f2 with
    | ⟨b1, h1⟩, ⟨b2, h2⟩ => ⟨b1 || b2, fun hb => by
        rcases Bool.or_eq_true_iff.mp hb with hb | hb
        · exact causal_strict_strict _ (h1 hb) _ (ckt_causal f2)
        · exact strict_causal_strict _ (ckt_causal f1) _ (h2 hb)⟩
  | _, _, .par f1 f2 =>
    match is_strict f1, is_strict f2 with
    | ⟨b1, h1⟩, ⟨b2, h2⟩ => ⟨b1 && b2, fun hb => by
        rw [Bool.and_eq_true] at hb
        intro s s' n hagree
        exact Prod.ext (h1 hb.1 _ _ n (fun i hi => by simp [hagree i hi]))
          (h2 hb.2 _ _ n (fun i hi => by simp [hagree i hi]))⟩
  | _, _, .feedback _ => ⟨false, nofun⟩

section recursive_opt

variable (opt : ∀ {a b : Grp}, Ckt Func a b → Option (Ckt Func a b))

/-- Apply `opt` at every node, falling back to optimising the children. -/
def recursive_opt : ∀ {a b : Grp}, Ckt Func a b → Ckt Func a b
  | _, _, .delay => (opt .delay).getD .delay
  | _, _, .derivative => (opt .derivative).getD .derivative
  | _, _, .integral => (opt .integral).getD .integral
  | _, _, .incremental f => (opt (.incremental f)).getD (.incremental (recursive_opt f))
  | _, _, .lifting f => (opt (.lifting f)).getD (.lifting f)
  | _, _, .seq f1 f2 => (opt (.seq f1 f2)).getD (.seq (recursive_opt f1) (recursive_opt f2))
  | _, _, .par f1 f2 => (opt (.par f1 f2)).getD (.par (recursive_opt f1) (recursive_opt f2))
  | _, _, .feedback F => (opt (.feedback F)).getD (.feedback (recursive_opt F))

variable {opt}
variable (h_opt : ∀ {a b : Grp} (f1 f2 : Ckt Func a b), opt f1 = some f2 → equiv Func_denote f1 f2)
include h_opt

theorem opt_or_else_ok (f1 f2 : Ckt Func a b) :
    equiv Func_denote f2 f1 → equiv Func_denote ((opt f1).getD f2) f1 := by
  intro heq
  cases hopt : opt f1 with
  | none => simpa using heq
  | some f => exact equiv_symm (h_opt _ _ hopt)

theorem recursive_opt_ok : ∀ {a b : Grp} (f : Ckt Func a b), equiv Func_denote (recursive_opt opt f) f
  | _, _, .delay => opt_or_else_ok h_opt _ _ rfl
  | _, _, .derivative => opt_or_else_ok h_opt _ _ rfl
  | _, _, .integral => opt_or_else_ok h_opt _ _ rfl
  | _, _, .incremental f => opt_or_else_ok h_opt _ _ (by
      have ih := recursive_opt_ok f
      unfold equiv at ih ⊢
      simp only [denote_incremental, ih])
  | _, _, .lifting _ => opt_or_else_ok h_opt _ _ rfl
  | _, _, .seq f1 f2 => opt_or_else_ok h_opt _ _ (by
      have ih1 := recursive_opt_ok f1
      have ih2 := recursive_opt_ok f2
      unfold equiv at ih1 ih2 ⊢
      simp only [denote_seq, ih1, ih2])
  | _, _, .par f1 f2 => opt_or_else_ok h_opt _ _ (by
      have ih1 := recursive_opt_ok f1
      have ih2 := recursive_opt_ok f2
      unfold equiv at ih1 ih2 ⊢
      simp only [denote_par, ih1, ih2])
  | _, _, .feedback F => opt_or_else_ok h_opt _ _ (by
      have ih := recursive_opt_ok F
      unfold equiv at ih ⊢
      simp only [denote_feedback, ih])

end recursive_opt

section incrementalize

variable (is_linear : ∀ {a b : Grp}, Func a b → Bool)

/-- An optimised circuit for `c^Δ`: linear primitives are their own incremental versions. -/
def incrementalize : ∀ {a b : Grp}, Ckt Func a b → Ckt Func a b
  | _, _, .delay => .delay
  | _, _, .derivative => .derivative
  | _, _, .integral => .integral
  | _, _, .incremental f => .incremental (incrementalize f)
  | _, _, .lifting f => if is_linear f then .lifting f else .incremental (.lifting f)
  | _, _, .seq f1 f2 => .seq (incrementalize f1) (incrementalize f2)
  | _, _, .par f1 f2 => .par (incrementalize f1) (incrementalize f2)
  | _, _, .feedback F => .feedback (incrementalize F)

variable {is_linear}
variable (is_linear_ok : ∀ {a b : Grp} (f : Func a b), is_linear f = true →
  ∀ x y, Func_denote f (x + y) = Func_denote f x + Func_denote f y)
include is_linear_ok

theorem incrementalize_ok : ∀ {a b : Grp} (f : Ckt Func a b),
    denote Func_denote (incrementalize is_linear f) = DBSP.incremental (denote Func_denote f)
  | _, _, .delay => delay_incremental.symm
  | _, _, .derivative => D_incremental.symm
  | _, _, .integral => I_incremental.symm
  | _, _, .incremental f => by
    simp only [incrementalize, denote_incremental, incrementalize_ok f]
  | _, _, .lifting f => by
    simp only [incrementalize]
    split_ifs with h
    · simp only [denote_lifting]
      rw [lti_incremental _ (lifting_lti _ (is_linear_ok f h))]
    · rfl
  | _, _, .seq f1 f2 => by
    simp only [incrementalize, denote_seq, incrementalize_ok f1, incrementalize_ok f2]
    funext s
    exact (incremental_comp _ _ s).symm
  | _, _, .par f1 f2 => by
    simp only [incrementalize, denote_par, incrementalize_ok f1, incrementalize_ok f2]
    funext s
    simp only [uncurry_op, incremental_unfold]
    rw [derivative_sprod, integral_fst_comm, integral_snd_comm]
  | _, _, .feedback F => by
    simp only [incrementalize, denote_feedback, incrementalize_ok F]
    rw [cycle_incremental (fun s α => denote Func_denote F (sprod (s, α)))]
    · funext s
      congr 1
      funext α
      rw [incremental_sprod]
    · rw [causal2]
      intro s1 s1' s2 s2' n h1 h2
      apply ckt_causal F
      intro m hle
      simp [h1 m hle, h2 m hle]

end incrementalize

end Ckt

end DBSP
