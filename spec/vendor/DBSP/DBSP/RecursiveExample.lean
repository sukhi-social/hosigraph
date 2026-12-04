-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/recursive_example.lean) to Lean 4.  The loop body of the closure is named
-- (`closure_body`) so the circuits can be stated with `lifting2 closure_body`; the Lean 3 versions wrote
-- the same body out inline, and the two are equal by definition.  The intermediate
-- `join_double_incremental1` is folded into the proof of `join_double_incremental_ok`.
import DBSP.Recursive

/-!
# A recursive example: transitive closure

The transitive closure of a graph, as a recursive query, made efficient in three steps: semi-naive
evaluation (`closure_efficient_ok`), incrementalisation of the whole query (`incremental_closure_ok`,
`incremental_closure2_ok`), and the optimised double-incremental `distinct` and join
(`incremental_closure_opt_ok`).
-/

namespace DBSP

open ZSet

variable {Node : Type} [DecidableEq Node]

abbrev Edge (Node : Type) := Node × Node

/-- A self-edge on the head. -/
def πh (input : Edge Node) : Edge Node := (input.1, input.1)

/-- A self-edge on the tail. -/
def πt (input : Edge Node) : Edge Node := (input.2, input.2)

def πht (x : Edge Node × Edge Node) : Edge Node := (x.1.1, x.2.2)

/-- One step of the closure: the paths so far extended by an edge, plus the edges and self-loops. -/
def closure1 (E R1 : Z[Edge Node]) : Z[Edge Node] :=
  distinct (ZSet.map πht (equi_join Prod.snd Prod.fst R1 E) + E + ZSet.map πh E + ZSet.map πt E)

theorem lifting_closure1_eq (E R1 : Stream Z[Edge Node]) :
    lifting2 closure1 E R1 =
      lifting distinct (lifting (ZSet.map πht) (lifting2 (equi_join Prod.snd Prod.fst) R1 E) + E +
        lifting (ZSet.map πh) E + lifting (ZSet.map πt) E) := rfl

noncomputable def closure : Z[Edge Node] → Z[Edge Node] := naive closure1

/-- The semi-naive loop body on a stream of edges `E` and a stream of path changes `R`. -/
def closure_body (E R : Stream Z[Edge Node]) : Stream Z[Edge Node] :=
  incremental (lifting distinct)
    (lifting (ZSet.map πht) (incremental2 (lifting2 (equi_join Prod.snd Prod.fst)) R E) + E +
      lifting (ZSet.map πh) E + lifting (ZSet.map πt) E)

noncomputable def closure_seminaive : Z[Edge Node] → Z[Edge Node] :=
  fun E => stream_elim (fix (fun R => closure_body (δ0 E) (delay R)))

theorem closure_efficient_ok : @closure_seminaive Node _ = closure := by
  unfold closure
  rw [← seminaive_equiv]
  funext E
  unfold closure_seminaive seminaive
  apply congrArg stream_elim
  apply congrArg fix
  funext R
  symm
  rw [incremental2_unfold]
  show D (lifting distinct (lifting (ZSet.map πht)
      (lifting2 (equi_join Prod.snd Prod.fst) (I (delay R)) (I (δ0 E))) + I (δ0 E) +
      lifting (ZSet.map πh) (I (δ0 E)) + lifting (ZSet.map πt) (I (δ0 E)))) = _
  rw [D_push (lifting distinct), linear_add derivative_linear, linear_add derivative_linear,
    linear_add derivative_linear, D_push (lifting (ZSet.map πht)), map_incremental,
    ← incremental2_unfold (lifting2 (equi_join Prod.snd Prod.fst)),
    D_push (lifting (ZSet.map πh)), map_incremental, D_push (lifting (ZSet.map πt)), map_incremental]
  simp only [integral_derivative]
  rfl

theorem closure_body_causal : causal (uncurry_op (@closure_body Node _)) := by
  have h1 : causal (fun s : Stream (Z[Edge Node] × Z[Edge Node]) => lifting (ZSet.map πht)
      (incremental2 (lifting2 (equi_join Prod.snd Prod.fst)) (lifting Prod.snd s) (lifting Prod.fst s))) :=
    causal_comp_causal _ (causal_lifting2_incremental _ _ _ (lifting_causal _) (lifting_causal _)) _
      (lifting_causal _)
  have h2 : causal (fun s : Stream (Z[Edge Node] × Z[Edge Node]) => lifting Prod.fst s) := lifting_causal _
  have h3 : causal (fun s : Stream (Z[Edge Node] × Z[Edge Node]) => lifting (ZSet.map πh) (lifting Prod.fst s)) :=
    causal_comp_causal _ (lifting_causal _) _ (lifting_causal _)
  have h4 : causal (fun s : Stream (Z[Edge Node] × Z[Edge Node]) => lifting (ZSet.map πt) (lifting Prod.fst s)) :=
    causal_comp_causal _ (lifting_causal _) _ (lifting_causal _)
  exact causal_comp_causal _ (sum_causal _ _ (sum_causal _ _ (sum_causal _ _ h1 h2) h3) h4) _
    (causal_incremental _ (lifting_causal _))

/-- The closure, incrementalised as a whole, with the recursion as a nested stream. -/
noncomputable def incremental_closure : operator Z[Edge Node] Z[Edge Node] :=
  incremental (fun dE => lifting stream_elim (fix2 (fun R => lifting2 closure_body (lifting δ0 dE) (lifting delay R))))

theorem incremental_closure_ok : @incremental_closure Node _ = incremental (lifting closure) := by
  unfold incremental_closure
  rw [← closure_efficient_ok]
  apply congrArg incremental
  funext E
  show _ = lifting stream_elim (lifting (fun s => fix (fun α => closure_body s (delay α))) (lifting δ0 E))
  rw [lifting_cycle closure_body closure_body_causal]

/-- The incrementalised closure with the incremental operators pushed inside the loop. -/
noncomputable def incremental_closure2 : operator Z[Edge Node] Z[Edge Node] := fun dE =>
  incremental (lifting stream_elim) (fix2 (fun R =>
    incremental (lifting (incremental (lifting distinct)))
      (lifting (lifting (ZSet.map πht))
          (incremental2 (lifting2 (incremental2 (lifting2 (equi_join Prod.snd Prod.fst)))) (lifting delay R)
            (lifting δ0 dE)) +
        lifting δ0 dE + lifting (lifting (ZSet.map πh)) (lifting δ0 dE) +
        lifting (lifting (ZSet.map πt)) (lifting δ0 dE))))

theorem incremental_closure2_ok : @incremental_closure2 Node _ = incremental (lifting closure) := by
  rw [← incremental_closure_ok]
  funext dE
  unfold incremental_closure incremental_closure2
  have hcausal : ∀ s, causal_nested (fun R => lifting2 (@closure_body Node _) (lifting δ0 s) R) := fun s =>
    causal_nested_lifting2 closure_body (fun _ => lifting δ0 s) (fun R => R) closure_body_causal
      (causal_nested_const _) causal_nested_id
  rw [incremental_comp (lifting stream_elim)
      (fun s => fix2 (fun R => lifting2 closure_body (lifting δ0 s) (lifting delay R))) dE,
    cycle2_incremental (fun s R => lifting2 closure_body (lifting δ0 s) R) hcausal]
  apply congrArg (incremental (lifting stream_elim))
  apply congrArg fix2
  funext R
  symm
  rw [incremental2_unfold]
  show D (lifting (incremental (lifting distinct))
      (lifting (lifting (ZSet.map πht))
          (lifting2 (incremental2 (lifting2 (equi_join Prod.snd Prod.fst))) (I (lifting delay R))
            (lifting δ0 (I dE))) +
        lifting δ0 (I dE) + lifting (lifting (ZSet.map πh)) (lifting δ0 (I dE)) +
        lifting (lifting (ZSet.map πt)) (lifting δ0 (I dE)))) = _
  rw [← integral_lift_comm δ0 dE delta_linear,
    D_push (lifting (incremental (lifting distinct))), linear_add derivative_linear,
    linear_add derivative_linear, linear_add derivative_linear,
    D_push (lifting (lifting (ZSet.map πht))), lifting_map_incremental,
    ← incremental2_unfold (lifting2 (incremental2 (lifting2 (equi_join Prod.snd Prod.fst)))),
    D_push (lifting (lifting (ZSet.map πh))), lifting_map_incremental,
    D_push (lifting (lifting (ZSet.map πt))), lifting_map_incremental]
  simp only [integral_derivative]

/-- `distinct` incrementalised twice, in closed form. -/
def distinct_double_incremental {A : Type} [DecidableEq A] : operator (Stream Z[A]) (Stream Z[A]) :=
  fun i => D (lifting2 (lifting2 (@distinct_H A _)) (lifting delay (lifting I (I i))) (I i))

theorem distinct_double_incremental_ok {A : Type} [DecidableEq A] :
    incremental (lifting (incremental (lifting (@distinct A _)))) = distinct_double_incremental := by
  funext s
  rw [distinct_incremental_ok, incremental_unfold]
  rfl

section equi_join

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable (π1 : A → C) (π2 : B → C)

/-- The join lifted twice, to streams of streams. -/
abbrev join2 : operator2 (Stream Z[A]) (Stream Z[B]) (Stream Z[A × B]) :=
  lifting2 (lifting2 (equi_join π1 π2))

/-- The join incrementalised twice, in closed form. -/
def join_double_incremental : operator2 (Stream Z[A]) (Stream Z[B]) (Stream Z[A × B]) := fun a b =>
  join2 π1 π2 (delay (I a)) (lifting delay (lifting I b)) + join2 π1 π2 (I (lifting I a)) b +
    join2 π1 π2 (lifting I a) (delay (I b)) + join2 π1 π2 a (lifting delay (I (lifting I b)))

theorem equi_join_double_lift_bilinear : bilinear (join2 π1 π2) :=
  lifting_bilinear _ (lifting_bilinear _ (equi_join_bilinear π1 π2))

theorem equi_join_double_time_invariant : time_invariant (uncurry_op (join2 π1 π2)) :=
  (lifting2_time_invariant _).mpr (by funext t; simp)

theorem join_double_incremental_ok :
    incremental2 (lifting2 (incremental2 (lifting2 (equi_join π1 π2)))) = join_double_incremental π1 π2 := by
  funext a b
  have hB := equi_join_double_lift_bilinear π1 π2
  have hJ := bilinear_incremental_forward_proof (join2 π1 π2) (equi_join_double_time_invariant π1 π2) hB
  have hsplit : lifting2 (incremental2 (lifting2 (equi_join π1 π2))) =
      fun x y => join2 π1 π2 x y + join2 π1 π2 (lifting delay (lifting I x)) y +
        join2 π1 π2 x (lifting delay (lifting I y)) := by
    rw [equi_join_incremental]
    funext x y n
    show times_incremental (lifting2 (equi_join π1 π2)) (x n) (y n) = _
    unfold times_incremental
    rw [integral_time_invariant, integral_time_invariant]
    rfl
  have hΛI : ∀ {X : Type} [AddCommGroup X] (s : Stream (Stream X)),
      lifting delay (lifting I (I s)) = I (lifting delay (lifting I s)) := by
    intro X _ s
    rw [← integral_lift_comm I s integral_linear, integral_lift_time_invariant]
  have hIu : ∀ {X : Type} [AddCommGroup X] (s : Stream X), I s = s + I (delay s) := by
    intro X _ s
    rw [integral_time_invariant]
    exact integral_unfold s
  have hL : ∀ {X : Type} [AddCommGroup X] (s : Stream (Stream X)),
      lifting I s = s + lifting delay (lifting I s) := fun s => funext fun n => integral_unfold (s n)
  rw [hsplit, incremental2_unfold, linear_add derivative_linear, linear_add derivative_linear, hΛI a, hΛI b,
    ← incremental2_unfold (join2 π1 π2) a b, ← incremental2_unfold (join2 π1 π2) _ b,
    ← incremental2_unfold (join2 π1 π2) a, hJ, hJ, hJ]
  unfold join_double_incremental
  rw [← integral_time_invariant a, ← integral_time_invariant b,
    ← integral_lift_time_invariant (lifting I b)]
  set A' := lifting delay (lifting I a) with hA'
  set B' := lifting delay (lifting I b) with hB'
  rw [hL a, ← hA', linear_add integral_linear, hIu a, hIu A', hIu B']
  simp only [hB.1, hB.2]
  abel

end equi_join

/-- The fully optimised incremental closure. -/
noncomputable def incremental_closure_opt : operator Z[Edge Node] Z[Edge Node] := fun dE =>
  incremental (lifting stream_elim) (fix2 (fun R =>
    distinct_double_incremental
      (lifting (lifting (ZSet.map πht)) (join_double_incremental Prod.snd Prod.fst (lifting delay R) (lifting δ0 dE)) +
        lifting δ0 dE + lifting (lifting (ZSet.map πh)) (lifting δ0 dE) +
        lifting (lifting (ZSet.map πt)) (lifting δ0 dE))))

theorem incremental_closure_opt_ok : @incremental_closure_opt Node _ = incremental (lifting closure) := by
  rw [← incremental_closure2_ok]
  funext dE
  simp only [incremental_closure_opt, incremental_closure2, distinct_double_incremental_ok,
    join_double_incremental_ok]

end DBSP
