# Vendored copy of SampCert

Upstream: https://github.com/leanprover/SampCert, commit a2c53bb5ff790e729e252958060699b7eff898b9
(Lean 4.34.1). Licensed under Apache-2.0 (see LICENSE).

Changes for Lean 4.36.0 and Mathlib v4.36.0:

- `lean-toolchain` and the Mathlib requirement moved to v4.36.0; the doc-gen4 requirement removed.
- Proofs that timed out or blew up in the kernel were rewritten without changing any statement:
  `rfl` between unrolled `probWhileCut` terms became rewrites with the `*_succ_false` lemmas
  (Geometric, BernoulliNegativeExponential), `congr` steps on real-valued sums became explicit
  `congrArg`/rewrites (GaussianGen, ConcentratedBound, Mechanism), and unfolding of the recursive
  histogram definitions became `show` (Histogram, ParHistogram).
- Small repairs for renamed or changed Mathlib lemmas (Generic, GaussConvergence, DP, Postprocessing,
  AboveThresh).
- The `.github` workflows and the `Tests/IBM` submodule entry were dropped.
