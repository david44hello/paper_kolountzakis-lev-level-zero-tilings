# What to Read: Lean 4 Formalization Guide

This guide explains the structure, mathematical scope, explicit external hypotheses, proof strategy, and verification checks of the Lean 4 (`v4.35.0`) formalization of *The Kolountzakis–Lev (2021) level-zero uniform-density problem has a negative answer* (`v1.32`, Zenodo `10.5281/zenodo.24946658`, Hexagon `2612.00652v3`).

## 1. Summary of Scope and Axioms

All `13` mapped declarations in `KLLevelZero/Paper/Statements.lean` (covering all `13` numbered results of the paper) are proved in Lean 4 using only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` declarations, zero `native_decide`, and zero `sorry` placeholders anywhere in `lean/KLLevelZero/` or `lean/RegistrySolution.lean`.

- **`11 / 13` declarations are proved unconditionally** (zero external mathematical hypotheses):
  - **Section 2 (1D Analytic Construction Engine):** `lem_2_1_diffeo` (Lemma 2.1 — smooth 3-plateau cycle diffeomorphism and perturbed density spectra), `lem_2_2_poisson` (Lemma 2.2 — two-step non-stationary Poisson summation with explicit `O(1/C₀)` residual `poissonK0 / C₀`), `lem_2_3_frame` (Lemma 2.3 — asymptotically sharp half-window frame bounds, explicit `C₀`-independent Wirtinger–Bernstein frame bound, and bounded adjoint/right inverse `R` on `H_J`), `lem_2_4_contraction` (Lemma 2.4 — quadratic remainder Lipschitz bound and Banach `1/2`-contraction in `H_J`).
  - **Section 1 (Negative Resolution & Corollaries):** `thm_1_level_zero_spectra` (Theorem 1 — negative resolution of Kolountzakis–Lev (2021) realizing arbitrary Beurling `[Dmin, Dmax]` and nested symmetric `[dmin, dmax]` spectra across every alias-free half-window), `cor_1_1_ordinary_vs_uniform` (Corollary 1.1 — separation of ordinary symmetric density and uniform density), `cor_1_2_lev_level_zero_only` (Corollary 1.2 — Fubini–Tonelli uniform-density step for bounded-density sets reproving Lev's existence theorem on level-zero-only sets).
  - **Section 3 (Structural Lemmas):** `lem_3_1_isolated_origin` (Lemma 3.1 — isolated origin support implies `δ̂_Λ = c₀ δ_0` on `(-η, η)`, uniform density `c₀` with `O(1)` discrepancy, and nonnegative Schwartz tiling `θ + Λ = c₀`), `lem_3_2_block_extraction` (Lemma 3.2 — uniform-density block extraction at arbitrary ratio `C ≥ 10`).
  - **Sections 4 & 5 (Decay Dichotomy & Higher Dimensions):** `thm_3_decay_dichotomy` (Theorem 3 — exact exponential vs. stretched-exponential decay dichotomy), `thm_4_higher_dim_irreducible` (Theorem 4 — higher-dimensional `d ≥ 2` product and zero-parallelogram totally irreducible level-zero Schwartz tilings realizing arbitrary cube and Euclidean-ball density spectra).

- **`2 / 13` declarations take one explicit named `Prop` hypothesis each** (`KLLevelZero/Defs/ExternalInputs.lean`) for published classical theorems (zero custom axioms):
  1. `KL21RelativeDensity` (Kolountzakis–Lev 2021, Theorem 1.3): used only in Part (1b) of `thm_2_spectral_gap_and_rigidity` (`0 < D⁻(Λ)` for nonempty bounded-density sets with a spectral gap). Part (1a) (`b - a ≤ D⁻(Λ)` for relatively dense bounded-density sets), Part (1c) (sharpness on `s⁻¹ ℤ`), and Part (2) (deterministic zero-adjacent single-lattice rigidity) are proved unconditionally.
  2. `LandauNecessaryDensity` (Landau 1967): used only in the final density inequality `b - a ≤ D⁻(range lam) / 2` of `prop_3_5_obstructions` Part (1). Both the real-Hermitian sampling equivalence in Part (1) and the plateau half-integer aliasing wall in Part (2) are proved unconditionally.

- **Not formalized in Lean:** Expository Remarks 3.3–3.4 (`rem:weighted`, `rem:shifted-nonlattice`) and Open Questions 1–2 (listed as `NOT COUNTED` in `CLAIM_MAP.tsv`), historical introduction, and bibliography.

## 2. File Layout

- `KLLevelZero/Defs/DensityAndTiling.lean`: 1D bounded density, uniform discreteness, Beurling/symmetric spectra, distributional Fourier vanishing/Dirac mass, and level-`w` / everywhere-with-tail tilings.
- `KLLevelZero/Defs/SpectralObjects.lean`: Smooth bump transitions `bumpPsi0`/`bumpEta0`/`bumpMr`, `SmoothCycleDiffeo`, `poissonK0`, `HermL2`, `sampleCoord`, `quadKernel`, `quadOp`, and `IsSamplingSetPW`.
- `KLLevelZero/Defs/HigherDim.lean`: `Euc d`, cube and ball `WindowShape`/`windowSet`, higher-dimensional density spectra, distributional vanishing, tilings, `axisSlab`, `prodPoint`, `ZeroParallelogram`, `IsAffineProductImage`, and `HasTrivialTranslationSymmetry`.
- `KLLevelZero/Defs/ExternalInputs.lean`: Explicit named `Prop` hypotheses `KL21RelativeDensity` and `LandauNecessaryDensity`.
- `KLLevelZero/Paper/Statements.lean`: All `13` mapped theorem statements wired cleanly to `KLLevelZero/Proofs/*`.
- `KLLevelZero/Proofs/Lane1/` (`9` modules, `module` mode, targeted `Mathlib.*` imports):
  - `BumpAndCycle.lean`, `DiffeoAndSpectra.lean`, `PoissonResidual.lean`, `FrameBounds.lean`, `FrameWirtingerInverse.lean`, `ContractionAndThm1.lean`, `HigherDimProduct.lean`, `HigherDimIrreducible.lean`, `Thm4Assembly.lean`.
- `KLLevelZero/Proofs/Lane2/` (`12` modules, `module` mode, targeted `Mathlib.*` imports):
  - `Basic.lean`, `Cor12.lean`, `Lem31.lean`, `Lem32.lean`, `Prop35.lean`, `Thm2.lean`, `Thm2Part1.lean`, `Thm2Part1Match.lean`, `Thm2Part1Main.lean`, `Thm3.lean`, `Thm3Part2.lean`, `All.lean`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`: Self-contained Mathlib-only 5-theorem flagship unconditional challenge (`295` lines, pure term-mode definitions, zero tactic proof blocks, `5` deliberate `sorry` placeholders) and solution entry point for Palomar `lake comparator` verification.
- `../comparator/`: All-13-theorem `Challenge.lean`, `comparator.json`, and `lakefile.toml` for whole-library `lake comparator` verification.
- `CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`, `AUDIT_NOTES.md`, `AUDIT.md`, `scripts/{check.sh,audit.py,kernel_replay.sh}`: Traceability maps and verification scripts.

## 3. Mathematical and Mathlib Notes

- **Imported Mathlib theorems:** The formalization relies on Mathlib's `Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay` (1D Poisson summation), `SchwartzMap` and `FourierTransform.fourierInv_fourier_eq`, `MeasureTheory.Lp` / `MeasureTheory.integral_prod` (Fubini–Tonelli) / `Measure.pi`, `ContinuousLinearMap` Neumann-series inversion (`NormedRing.isUnit_one_sub_of_norm_lt_one` / `ContractingWith.fixedPoint`), `Real.volume_ball` / `PiLp.volume_preserving_toLp`, and `Complex.analyticAt` identity-theorem machinery for Theorem 3(1).
- **Direct elementary proofs avoiding heavy external machinery:** Lemma 3.1 avoids a general distribution structure theorem via direct `W^{2,1}` cutoff decay; Theorem 2(1a) avoids Paley–Wiener via explicit partial fractions of finite sine-quotient products; Theorem 3(2) constructs stretched-exponential Schwartz tiles via an explicit infinite `sinc` product.

## 4. Verification Summary

Verified independently from a cold checkout (`Lean v4.35.0`, `Mathlib v4.35.0`, default 200k heartbeats, `0` `set_option`/`maxHeartbeats` overrides):

- **Cold `bash scripts/check.sh` from empty:** PASS (`22m 08.91s`, `3,282` jobs, `0` errors, `0` warnings, peak RSS `3.34 GiB`, clean working tree, `AUDIT.md` exact match across `13` mapped + `4` unmapped rows), plus `lake --no-cache build RegistrySolution` (`6 s`, `0` warnings), `lake env leanchecker RegistrySolution` (`10 s`, exit `0`), and independent 18-declaration `#print axioms` probe (`13` `KLLevelZero` + `5` `KLLevelZeroRegistry`: all `18/18` strictly `[propext, Classical.choice, Quot.sound]`).
- **Whole-library kernel replay (`bash scripts/kernel_replay.sh`, `24m 48.59s`) + standalone `nanoda 0.4.32` = `7/7` PASS:** `26` non-empty modules + `1` declaration-free parent (`KLLevelZero`), `586/586` safe names (`missing=0`), `60,088` declaration records (`547,777,478` bytes, export SHA-256 `6d4a06a8edbbab39680dc7505c0c014727f49cf025d507ae62c4ceb9c4cd0a55`), accepted by all 6 export checkers (`leanchecker --from-export` `212 s`, `leanchecker-paranoid --from-export` `285 s`, `lean4lean` `60,085` decls `223 s`, toolchain `nanoda` `62,269` decls `110 s`, `con-leche --verified` `60,088` decls `159 s`, `con-ron --verified` `60,088` decls `94 s`) and standalone `nanoda 0.4.32` (`62,269` decls, `0` typechecker errors, `2m 02.83s`, `620.6 MiB`).
- **Sandboxed `lake comparator` (`6` positive modes + `1` mutated-definition negative control = `7/7` PASS):**
  - `lean/comparator.json` (`RegistryChallenge` vs `RegistrySolution`, 5 flagship unconditional targets): standard PASS (`6m 24.69s`), external `nanoda 0.4.32` PASS (`9m 30.12s`), `--paranoid` PASS (`23m 38.25s`, `lean4lean` `59,753`, `nanoda`, `con-leche`/`con-ron` `59,756`), plus mutated-definition negative control (`UniformlyDiscrete1D`: `0 < δ` → `1 < δ`) properly rejected (`exit 1`, `2m 34.82s`).
  - `comparator/comparator.json` (`comparator/Challenge.lean` vs `KLLevelZero`, all 13 mapped targets): standard PASS (`6m 59.93s`), external `nanoda 0.4.32` PASS (`8m 37.10s`), `--paranoid` PASS (`24m 29.19s`, `lean4lean` `60,013`, `nanoda`, `con-leche`/`con-ron` `60,016`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
