# Vendored copy of Veil and its dependencies

Veil (https://github.com/verse-lab/veil) is on Lean 4.35.0 upstream. Veil and the packages it needs
were moved here to Lean 4.36.0, with the versions of batteries, aesop, Qq and ProofWidgets that
Mathlib v4.36.0 pins. Each directory is a copy of the upstream commit in `UPSTREAM.txt` and keeps
its own LICENSE:

| Directory      | Upstream                          | License    |
|----------------|-----------------------------------|------------|
| `Veil`         | verse-lab/veil                    | Apache-2.0 |
| `smt`          | verse-lab/lean-smt                | Apache-2.0 |
| `cvc5`         | abdoo8080/lean-cvc5               | Apache-2.0 |
| `auto`         | leanprover-community/lean-auto (tag v4.36.0) | Apache-2.0 |
| `Loom`         | verse-lab/loom                    | Apache-2.0 |
| `VerifiedHAMT` | verse-lab/VerifiedHAMT            | Apache-2.0 |
| `Lasso`        | verse-lab/Lasso                   | Apache-2.0 |
| `lentil`       | verse-lab/Lentil                  | Apache-2.0 |

Upstream's own move to Lean v4.37.0-rc1 (veil branch `bump-v4.37.0-rc1`, commit b14c7a6, for
issue verse-lab/veil#240) served as the guide; only what 4.36.0 needs was taken from it.

Changes:

- Every `lean-toolchain` is `leanprover/lean4:v4.36.0` (lean-auto was already there).
- Requirements between these packages are path dependencies (`require smt from "../smt"`, …,
  `path = "../lentil"` in Lasso). batteries v4.36.0, Qq v4.36.0, aesop 66ff77c and ProofWidgets
  2f0f352 are required as Mathlib v4.36.0 pins them. The upstream `lake-manifest.json` files were
  removed: the spec's manifest is the one that counts.
- `preferReleaseBuild` is off (Veil, lean-auto, lean-cvc5) and Veil's `releaseRepo` is removed:
  upstream's release archives are built for 4.35.0.
- `mkTheoremValEx` is gone from 4.36.0: the theorem is built as a `TheoremVal` record
  (`lentil/Lentil/Utils/MetaUtil.lean`, `Veil/Veil/Util/Meta.lean`).
- Lean 4.36.0 core defines `Lean.Html`, and `ProofWidgets.Html` is protected, so a bare `Html`
  under `open Lean` named the wrong type: Veil's widget modules write `ProofWidgets.Html`
  (`Core/UI/Widget/{ProgressViewer,RefreshComponent,SynthesizerProgress}`, `Core/UI/Verifier/
  {Model,VerificationResults}`, `Core/UI/Trace/TraceDisplay`, `Core/Tools/ModelChecker/Symbolic/
  TraceLang`).
- `veilModelCheckBuild` (Veil's lakefile) fetches a module's `irArts` and compares its IR trace as
  well, as upstream's 4.37 move does: since 4.36 the IR artifacts have their own trace.
- The `.github` directories and Lasso's `.claude` directory were dropped.

The other changes of the 4.37 move (`Vector.modifyInBound`, TraceRecovery, TrustAudit, the
VerifiedHAMT `dsimp only`, lean-cvc5's `synthInstance.maxSize`) are not needed on 4.36.0.

Building: lean-cvc5 downloads the cvc5-1.3.2 release (needs `unzip`) and compiles `ffi/ffi.cpp`
with the system `clang -stdlib=libc++`, so the libc++ headers must be installed. The widget
JavaScript is the committed bundle in `Veil/widget/js`; npm is not needed unless `widget/src`
changes. To run a Veil file, use `lake lean <file>` (from `spec/`), which loads the cvc5 binding;
`lake env lean` does not. Checked: `lake lean vendor/veil/Veil/Examples/Ivy/Ring.lean` (model
checking, trace queries and `#check_invariants` with `veil.smt.trust false`).
