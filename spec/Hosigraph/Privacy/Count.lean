/-
# Publishing counts without giving away an account (SampCert)

TODO's "owned by" and `EraseOwnedBy`: an account's data is the facts it owns, and erasing the account takes them
all away.  SampCert's neighbouring databases (one element added or taken away) are exactly "this account is
there" and "this account was erased".  So a count that sukhi publishes ("how many accounts posted this month",
"how many posts") is differentially private when noised by SampCert's Laplace mechanism with the count's
sensitivity: whether one account is there, or erased, changes what is published by at most a factor `exp ε`.

* `accountCount_dp`: the number of accounts that satisfy a property has sensitivity 1; noised, it is `ε`-DP.
* `clippedTotal_dp`: the number of facts (posts) has no bound as it is (`total_unbounded`: one account can move
  it by any amount); counting at most `B` from each account gives sensitivity `B`, and noised with `Δ = B` it is
  `ε`-DP.
-/
import SampCert.DifferentialPrivacy.Pure.Mechanism.Properties

namespace Privacy
open SLang

variable {T : Type}

/-! ## How many accounts -/

/-- How many accounts satisfy `p`. -/
def accountCount (p : T → Bool) (l : List T) : ℤ := (l.filter p).length

theorem filter_singleton_le (p : T → Bool) (n : T) : (List.filter p [n]).length ≤ 1 := by
  simp only [List.filter_cons, List.filter_nil]; split <;> simp

theorem accountCount_sensitivity (p : T → Bool) : sensitivity (accountCount p) 1 := by
  intro l₁ l₂ h
  cases h with
  | @Addition a b n h1 h2 =>
    subst h1 h2; simp only [accountCount, List.filter_append, List.length_append]
    have := filter_singleton_le p n; omega
  | @Deletion a n b h1 h2 =>
    subst h1 h2; simp only [accountCount, List.filter_append, List.length_append]
    have := filter_singleton_le p n; omega

theorem accountCount_dp (p : T → Bool) (ε₁ ε₂ : ℕ+) (ε : NNReal) (HN : laplace_pureDP_noise_priv ε₁ ε₂ ε) :
    PureDP (privNoisedQueryPure (accountCount p) 1 ε₁ ε₂) ε :=
  privNoisedQueryPure_DP _ 1 ε₁ ε₂ ε HN (by simpa using accountCount_sensitivity p)

/-! ## How many facts -/

/-- How many facts the accounts own, all of them. -/
def total (facts : T → ℕ) (l : List T) : ℤ := (l.map facts).sum

/-- With no bound on what one account owns, no sensitivity holds. -/
theorem total_unbounded (Δ : ℕ) (x : T) :
    ∃ facts : T → ℕ, ¬ Int.natAbs (total facts [x] - total facts []) ≤ Δ :=
  ⟨fun _ => Δ + 1, by simp [total]; omega⟩

/-- At most `B` facts counted from each account. -/
def clippedTotal (B : ℕ) (facts : T → ℕ) (l : List T) : ℤ := (l.map fun x => min B (facts x)).sum

theorem clippedTotal_sensitivity (B : ℕ) (facts : T → ℕ) : sensitivity (clippedTotal B facts) B := by
  intro l₁ l₂ h
  cases h with
  | @Addition a b n h1 h2 =>
    subst h1 h2
    simp only [clippedTotal, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast; omega
  | @Deletion a n b h1 h2 =>
    subst h1 h2
    simp only [clippedTotal, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast; omega

theorem clippedTotal_dp (B : ℕ+) (facts : T → ℕ) (ε₁ ε₂ : ℕ+) (ε : NNReal)
    (HN : laplace_pureDP_noise_priv ε₁ ε₂ ε) :
    PureDP (privNoisedQueryPure (clippedTotal B facts) B ε₁ ε₂) ε :=
  privNoisedQueryPure_DP _ B ε₁ ε₂ ε HN (clippedTotal_sensitivity B facts)

end Privacy
