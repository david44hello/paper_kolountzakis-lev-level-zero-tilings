/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KLLevelZero.Defs.DensityAndTiling
public import KLLevelZero.Defs.SpectralObjects
public import KLLevelZero.Defs.HigherDim
public import KLLevelZero.Defs.ExternalInputs
import KLLevelZero.Proofs.Lane1.DiffeoAndSpectra
import KLLevelZero.Proofs.Lane1.PoissonResidual
import KLLevelZero.Proofs.Lane1.FrameWirtingerInverse
import KLLevelZero.Proofs.Lane1.ContractionAndThm1
import KLLevelZero.Proofs.Lane1.Thm4Assembly
import KLLevelZero.Proofs.Lane2.All

/-!
# Paper Statement Surface — All 13 Numbered Results

This file states all 13 numbered results of *The Kolountzakis–Lev (2021) level-zero
uniform-density problem has a negative answer*:
- Section 1: `thm_1_level_zero_spectra`, `cor_1_1_ordinary_vs_uniform`,
  `cor_1_2_lev_level_zero_only`, `thm_2_spectral_gap_and_rigidity`,
  `thm_3_decay_dichotomy`, `thm_4_higher_dim_irreducible`.
- Section 2: `lem_2_1_diffeo`, `lem_2_2_poisson`, `lem_2_3_frame`, `lem_2_4_contraction`.
- Section 3: `lem_3_1_isolated_origin`, `lem_3_2_block_extraction`, `prop_3_5_obstructions`.

Eleven of the 13 results (including Theorem 1, Corollaries 1.1–1.2, Theorem 2(1) for relatively
dense sets, Theorem 2(2), Theorem 3(1)–(2), Theorem 4(1)–(2), Lemmas 2.1–2.4, Lemmas 3.1–3.2,
and Proposition 3.5(2) plus the equivalence in Proposition 3.5(1)) are unconditional in Mathlib;
only the general-set relative-density step of Theorem 2(1) takes `KL21RelativeDensity` and the
final inequality of Proposition 3.5(1) takes `LandauNecessaryDensity`.
-/

@[expose] public section

namespace KLLevelZero

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

/-! ### Section 2: Diffeomorphism, Non-Stationary Poisson Summation, Frames, and Contraction -/

/-- **Lemma 2.1 (Smooth 3-plateau cycle diffeomorphism and exact density spectra):**
100% unconditional: for every `0 < Dmin ≤ dmin ≤ dmax ≤ Dmax < ∞` and every scale parameter
`C₀ ≥ 1`, there exists a `SmoothCycleDiffeo Dmin dmin dmax Dmax C₀` satisfying all derivative,
total-variation, midpoint, gap, and perturbed density-spectrum properties. -/
theorem lem_2_1_diffeo
    (Dmin dmin dmax Dmax C₀ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hC₀ : 1 ≤ C₀) :
    Nonempty (SmoothCycleDiffeo Dmin dmin dmax Dmax C₀) :=
  Lane1.lem_2_1_diffeo_proof Dmin dmin dmax Dmax C₀ hDmin hd₁ hd₂ hd₃ hC₀

/-- **Lemma 2.2 (Two-step non-stationary Poisson summation and `O(1/C₀)` spectral residual):**
100% unconditional: for every `m : ℕ`, `m Dmax < a < b < (m + 1) Dmin`, and every
`φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀`, there exists a continuous Hermitian-symmetric
function `F` on `J = [-b, -a] ∪ [a, b]` representing `δ̂_{φ(ℤ)}` on `C_c^∞(J°)` with uniform
bound `‖F ξ‖ ≤ poissonK0 a b m Dmin Dmax / C₀` and `L²(J)` bound
`∫_J ‖F ξ‖² ≤ 2 (b - a) (poissonK0 a b m Dmin Dmax / C₀)²`. -/
theorem lem_2_2_poisson
    (m : ℕ) (Dmin dmin dmax Dmax C₀ a b : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hC₀ : 1 ≤ C₀)
    (ha : (m : ℝ) * Dmax < a) (hab : a < b) (hb : b < ((m : ℝ) + 1) * Dmin)
    (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀) :
    ∃ F : ℝ → ℂ,
      ContinuousOn F (symBand a b) ∧
      (∀ ξ ∈ symBand a b, F (-ξ) = starRingEnd ℂ (F ξ)) ∧
      (∀ ψ : ℝ → ℂ, IsSmoothCompactSupportIn (symBandOpen a b) ψ →
        deltaHatEval1D (Set.range (fun n : ℤ => φ.φ n)) ψ =
          ∫ ξ in symBand a b, ψ ξ * F ξ) ∧
      (∀ ξ ∈ symBand a b, ‖F ξ‖ ≤ poissonK0 a b m Dmin Dmax / C₀) ∧
      (∫ ξ in symBand a b, ‖F ξ‖ ^ 2) ≤
        2 * (b - a) * (poissonK0 a b m Dmin Dmax / C₀) ^ 2 :=
  Lane1.lem_2_2_poisson_proof m Dmin dmin dmax Dmax C₀ a b hDmin hd₁ hd₂ hd₃ hC₀ ha hab hb φ

/-- **Lemma 2.3 (Two-sided frame bounds and uniform right inverse):**
100% unconditional:
(1) Across every alias-free half-window `InHalfWindow m Dmin Dmax a b`, there exists `K_fr ≥ 0`
    independent of `C₀` such that `(Dmin - K_fr / C₀) ‖g‖² ≤ ‖A g‖² ≤ (Dmax + K_fr / C₀) ‖g‖²`
    on `HermL2 (symBand a b)`;
(2) Explicit `C₀`-independent Wirtinger–Bernstein frame bound on `HermL2 [-b, b]` for every
    `0 < b < Dmin / 2` and every bi-infinite sequence with consecutive gaps in `[1/Dmax, 1/Dmin]`;
(3) Whenever two-sided frame bounds `0 < A_fr ≤ B_fr` hold on `HermL2 (symBand a b)`, the
    adjoint `A_adj` and linearized operator `L(α)(ξ) = -2πi ξ (A_adj α)(ξ)` possess a bounded
    `ℝ`-linear right inverse `R` with `‖R h‖ ≤ (1 / (2π a √A_fr)) ‖h‖` on `HermL2 J`. -/
theorem lem_2_3_frame :
    (∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
      0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → InHalfWindow m Dmin Dmax a b →
      ∃ Kfr : ℝ, 0 ≤ Kfr ∧
        ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
          (g : Lp ℂ 2 (volume.restrict (symBand a b))),
          g ∈ HermL2 (symBand a b) →
          Summable (fun n : ℤ => ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
          (Dmin - Kfr / C₀) * ‖g‖ ^ 2 ≤
            (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
          (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ≤
            (Dmax + Kfr / C₀) * ‖g‖ ^ 2) ∧
    (∀ (Dmin Dmax b : ℝ) (lam : ℤ → ℝ),
      0 < Dmin → Dmin ≤ Dmax → 0 < b → b < Dmin / 2 →
      (∀ n : ℤ, 1 / Dmax ≤ lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ 1 / Dmin) →
      ∀ (g : Lp ℂ 2 (volume.restrict (Set.Icc (-b) b))),
        g ∈ HermL2 (Set.Icc (-b) b) →
        Summable (fun n : ℤ => ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ∧
        Dmin * (1 - 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 ≤
          (∑' n : ℤ, ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ∧
        (∑' n : ℤ, ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ≤
          Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2) ∧
    (∀ (a b Afr Bfr : ℝ) (lam : ℤ → ℝ),
      0 < a → a < b → 0 < Afr → Afr ≤ Bfr →
      (∀ g : Lp ℂ 2 (volume.restrict (symBand a b)), g ∈ HermL2 (symBand a b) →
        Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
        Afr * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
        (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ≤ Bfr * ‖g‖ ^ 2) →
      ∃ (Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)))
        (R : Lp ℂ 2 (volume.restrict (symBand a b)) →L[ℝ] Ell2Z),
        (∀ α : Ell2Z, Aadj α ∈ HermL2 (symBand a b)) ∧
        (∀ α : Ell2Z, ‖Aadj α‖ ≤ Real.sqrt Bfr * ‖α‖) ∧
        (∀ (α : Ell2Z) (h : Lp ℂ 2 (volume.restrict (symBand a b))),
          h ∈ HermL2 (symBand a b) →
          (∫ ξ in symBand a b, (Aadj α : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
            ∑' n : ℤ, (α n : ℂ) * starRingEnd ℂ (sampleCoord (symBand a b) lam h n)) ∧
        (∀ h : Lp ℂ 2 (volume.restrict (symBand a b)), h ∈ HermL2 (symBand a b) →
          (∀ᵐ (ξ : ℝ) ∂(volume.restrict (symBand a b)),
            (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj (R h) : ℝ → ℂ) ξ = h ξ) ∧
          ‖R h‖ ≤ (1 / (2 * Real.pi * a * Real.sqrt Afr)) * ‖h‖)) :=
  Lane1.lem_2_3_frame_proof

/-- **Lemma 2.4 (Quadratic remainder and Banach contraction in `H_J`):**
100% unconditional:
(1) `quadOp λ` maps `Ell2Z` into continuous Hermitian functions on `J = [-b, -a] ∪ [a, b]`
    with `quadOp λ 0 = 0` and Lipschitz `L²(J)` bound `K_Q (‖α‖ + ‖β‖) ‖α - β‖` where
    `K_Q = 2 π² b² √(2 (b - a))`;
(2) For every `0 < Dmin ≤ dmin ≤ dmax ≤ Dmax` and `InHalfWindow m Dmin Dmax a b`, choosing
    `C₀ ≥ 1` sufficiently large yields `φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀`, a
    residual `F` from Lemma 2.2, an adjoint `A_adj`, and a perturbation `α ∈ Ell2Z` with
    `‖α‖ ≤ 1 / (8 Dmax)` satisfying `-2πi ξ (A_adj α)(ξ) + quadOp (φ.φ) α ξ = -F ξ` a.e. on `J`. -/
theorem lem_2_4_contraction :
    (∀ (a b : ℝ) (lam : ℤ → ℝ), 0 < a → a < b →
      (∀ ξ ∈ symBand a b, quadOp lam 0 ξ = 0) ∧
      (∀ α : Ell2Z, ContinuousOn (quadOp lam α) (symBand a b) ∧
        ∀ ξ ∈ symBand a b, quadOp lam α (-ξ) = starRingEnd ℂ (quadOp lam α ξ)) ∧
      (∀ α β : Ell2Z,
        let KQ := 2 * Real.pi ^ 2 * b ^ 2 * Real.sqrt (2 * (b - a))
        (∫ ξ in symBand a b, ‖quadOp lam α ξ - quadOp lam β ξ‖ ^ 2) ≤
          (KQ * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2)) ∧
    (∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
      0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → InHalfWindow m Dmin Dmax a b →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
        (F : ℝ → ℂ)
        (Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)))
        (α : Ell2Z),
        (∀ ψ : ℝ → ℂ, IsSmoothCompactSupportIn (symBandOpen a b) ψ →
          deltaHatEval1D (Set.range (fun n : ℤ => φ.φ n)) ψ =
            ∫ ξ in symBand a b, ψ ξ * F ξ) ∧
        (∀ (β : Ell2Z) (h : Lp ℂ 2 (volume.restrict (symBand a b))),
          h ∈ HermL2 (symBand a b) →
          (∫ ξ in symBand a b, (Aadj β : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
            ∑' n : ℤ, (β n : ℂ) * starRingEnd ℂ (sampleCoord (symBand a b) (fun k => φ.φ k) h n)) ∧
        (∀ n : ℤ, |α n| ≤ ‖α‖) ∧
        ‖α‖ ≤ 1 / (8 * Dmax) ∧
        (∀ᵐ (ξ : ℝ) ∂(volume.restrict (symBand a b)),
          (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ +
            quadOp (fun k => φ.φ k) α ξ = -F ξ)) :=
  Lane1.lem_2_4_contraction_proof

/-! ### Section 1 (Part A): Theorem 1 and Corollaries 1.1–1.2 -/

/-- **Theorem 1 (Negative resolution of [KL21], prescribed density spectra, and multi-window gaps):**
100% unconditional: for every `0 < Dmin ≤ dmin ≤ dmax ≤ Dmax < ∞` and every compact interval
`[a, b]` (`0 < a < b`) in an alias-free half-window `InHalfWindow m Dmin Dmax a b` (`m : ℕ`),
there exist a uniformly discrete bounded-density set `Λ ⊂ ℝ` and a nonzero real even Schwartz
function `f ∈ 𝒮(ℝ)` with `tsupport (𝓕 f) ⊆ (-b, -a) ∪ (a, b)` such that:
(1) `f + Λ` tiles `ℝ` at level `0` everywhere with absolute convergence, uniform convergence
    on compacta, and global centered tail decay;
(2) `δ̂_Λ = 0` on `(-b, -a) ∪ (a, b)` in `𝒮'(ℝ)`;
(3) `𝒜_Beur(Λ) = [Dmin, Dmax]` and simultaneously `𝒜_sym(Λ) = [dmin, dmax]`. -/
theorem thm_1_level_zero_spectra
    (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha : 0 < a) (hWin : InHalfWindow m Dmin Dmax a b) :
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧
      BoundedDensity1D Λ ∧
      IsRealEvenSchwartz1D f ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      FourierVanishesOn1D Λ (symBandOpen a b) ∧
      beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧
      symSpectrum1D Λ = Set.Icc dmin dmax :=
  Lane1.thm_1_level_zero_spectra_proof m Dmin dmin dmax Dmax a b hDmin hd₁ hd₂ hd₃ ha hWin

/-- **Corollary 1.1 (Separation of ordinary and uniform density):**
100% unconditional: for every `0 < Dmin < Dmax < ∞` and every `d ∈ [Dmin, Dmax]`, there exist
a uniformly discrete bounded-density set `Λ ⊂ ℝ` and a nonzero real even Schwartz function `f`
tiling `ℝ` at level `0` everywhere such that `Λ` has ordinary symmetric density `d` yet no
uniform density (`D⁻(Λ) = Dmin < Dmax = D⁺(Λ)`). -/
theorem cor_1_1_ordinary_vs_uniform
    (Dmin Dmax d : ℝ) (hDmin : 0 < Dmin) (hD : Dmin < Dmax) (hd₁ : Dmin ≤ d) (hd₂ : d ≤ Dmax) :
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧
      BoundedDensity1D Λ ∧
      IsRealEvenSchwartz1D f ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      HasSymDensity1D Λ d ∧
      lowerBeurlingDensity1D Λ = Dmin ∧
      upperBeurlingDensity1D Λ = Dmax ∧
      (∀ D : ℝ, ¬ HasUniformDensity1D Λ D) :=
  Lane1.cor_1_1_ordinary_vs_uniform_proof Dmin Dmax d hDmin hD hd₁ hd₂

/-- **Corollary 1.2 (Elementary reproof of Lev's existence theorem on level-zero-only sets):**
100% unconditional: Part (1) shows via Fubini–Tonelli averaging that every nonzero-level `L¹`
tiling `g + Λ = w` (`g ∈ L¹(ℝ)`, `w ≠ 0`) over a bounded-density set `Λ ⊂ ℝ` forces uniform
density; Part (2) combines this with Theorem 1 to reprove Lev's existence theorem, yielding
uniformly discrete bounded-density sets admitting level-zero Schwartz tilings yet no nonzero-level
`L¹` tiling at all. -/
theorem cor_1_2_lev_level_zero_only :
    (∀ (Λ : Set ℝ), BoundedDensity1D Λ →
      ∀ (g : ℝ → ℂ) (w : ℂ), Integrable g → w ≠ 0 → TilesAtLevel1D g Λ w →
        (∫ x : ℝ, g x) ≠ 0 ∧ (w / ∫ x : ℝ, g x).im = 0 ∧
        HasUniformDensity1D Λ (w / ∫ x : ℝ, g x).re ∧
        lowerBeurlingDensity1D Λ = upperBeurlingDensity1D Λ) ∧
    (∀ (Dmin Dmax : ℝ), 0 < Dmin → Dmin < Dmax →
      ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        UniformlyDiscrete1D Λ ∧
        BoundedDensity1D Λ ∧
        IsRealEvenSchwartz1D f ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
        (∀ (g : ℝ → ℂ) (w : ℂ), Integrable g → w ≠ 0 → ¬ TilesAtLevel1D g Λ w)) :=
  Lane2.cor_1_2_lev_level_zero_only_proof thm_1_level_zero_spectra

/-! ### Section 3: Isolated Origin Support, Block Extraction, Theorem 2, and Obstructions -/

/-- **Lemma 3.1 (Isolated origin support implies pure Dirac mass and `O(1)` discrepancy):**
100% unconditional: if `Λ ⊂ ℝ` is nonempty of bounded density and `δ̂_Λ = 0` on
`(-η, η) \ {0}` (`η > 0`), then there exists `c₀ > 0` such that `δ̂_Λ|_{(-η, η)} = c₀ δ_0`,
`Λ` has uniform density `c₀` with uniformly bounded `O(1)` discrepancy, and `Λ` admits a
nonzero-level real nonnegative Schwartz tiling `θ + Λ = c₀`. -/
theorem lem_3_1_isolated_origin
    (Λ : Set ℝ) (hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (η : ℝ) (hη : 0 < η)
    (hIso : FourierVanishesOn1D Λ (Set.Ioo (-η) η \ {(0 : ℝ)})) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀ ∧
      HasUniformDensity1D Λ c₀ ∧
      (∃ B : ℝ, ∀ x R : ℝ, 0 < R →
        |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B) ∧
      (∃ θ : 𝓢(ℝ, ℂ), (∀ x : ℝ, (θ x).im = 0 ∧ 0 ≤ (θ x).re) ∧
        TilesEverywhereWithTail1D (fun x => θ x) Λ (c₀ : ℂ)) :=
  Lane2.lem_3_1_isolated_origin_proof Λ hNe hBD η hη hIso

/-- **Lemma 3.2 (Uniform-density block extraction at arbitrary ratio `C`):**
100% unconditional pigeonhole lemma: for every bounded-density `Λ ⊂ ℝ` with `α := D⁻(Λ) > 0`,
every `ε > 0`, `D = α + 2ε`, integer `C ≥ 10`, and threshold `Lmin ≥ 1`, there exist an integer
`L ≥ max(Lmin, ⌈1/ε⌉, ⌈1/D⌉)` and `y ∈ ℝ` such that every half-open subinterval `[s, s + L)`
contained in `[y, y + C L)` has `(α / 2) L ≤ #(Λ ∩ [s, s + L)) ≤ (α + ε) L`. -/
theorem lem_3_2_block_extraction
    (Λ : Set ℝ) (hBD : BoundedDensity1D Λ)
    (hPos : 0 < lowerBeurlingDensity1D Λ)
    (ε : ℝ) (hε : 0 < ε)
    (C : ℕ) (hC : 10 ≤ C) (Lmin : ℕ) (hLmin : 1 ≤ Lmin) :
    let α := lowerBeurlingDensity1D Λ
    let D := α + 2 * ε
    ∃ (L : ℕ) (y : ℝ),
      Lmin ≤ L ∧ 1 / ε ≤ (L : ℝ) ∧ 1 / D ≤ (L : ℝ) ∧
      ∀ s : ℝ, y ≤ s → s + (L : ℝ) ≤ y + (C : ℝ) * (L : ℝ) →
        (α / 2) * (L : ℝ) ≤ ((Λ ∩ Set.Ico s (s + (L : ℝ))).ncard : ℝ) ∧
        ((Λ ∩ Set.Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ) :=
  Lane2.lem_3_2_block_extraction_proof Λ hBD hPos ε hε C hC Lmin hLmin

/-- **Theorem 2 (Sharp spectral-gap lower density bound and deterministic lattice rigidity):**
(1a) Unconditional for relatively dense bounded-density `Λ ⊂ ℝ`: if `0 < D⁻(Λ)` and
     `δ̂_Λ = 0` on `(a, b)`, then `b - a ≤ D⁻(Λ)`.
(1b) Full Part (1) for every nonempty bounded-density `Λ ⊂ ℝ` given `KL21RelativeDensity`
     (`[KL21, Theorem 1.3]`).
(1c) Unconditional sharpness: for every `s > 0`, the lattice `s⁻¹ ℤ` has `D⁻(s⁻¹ ℤ) = s` and
     `δ̂_{s⁻¹ ℤ} = 0` on `(m s, (m + 1) s)` for every `m ∈ ℤ`.
(2)  Unconditional deterministic zero-adjacent lattice rigidity: if `Λ ⊂ ℝ` is nonempty of
     bounded density, `δ̂_Λ = 0` on `(0, b)` (`b > 0`), and `D⁻(Λ) = b`, then
     `Λ = λ₀ + b⁻¹ ℤ` for every `λ₀ ∈ Λ`. -/
theorem thm_2_spectral_gap_and_rigidity :
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ (a b : ℝ), a < b → FourierVanishesOn1D Λ (Set.Ioo a b) →
        0 < lowerBeurlingDensity1D Λ → b - a ≤ lowerBeurlingDensity1D Λ) ∧
    (KL21RelativeDensity →
      ∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
        ∀ (a b : ℝ), a < b → FourierVanishesOn1D Λ (Set.Ioo a b) →
          b - a ≤ lowerBeurlingDensity1D Λ) ∧
    (∀ s : ℝ, 0 < s →
      let Γ : Set ℝ := Set.range (fun n : ℤ => (n : ℝ) / s)
      BoundedDensity1D Γ ∧
      lowerBeurlingDensity1D Γ = s ∧
      ∀ m : ℤ, FourierVanishesOn1D Γ (Set.Ioo ((m : ℝ) * s) (((m : ℝ) + 1) * s))) ∧
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ b : ℝ, 0 < b → FourierVanishesOn1D Λ (Set.Ioo 0 b) →
        lowerBeurlingDensity1D Λ = b →
        ∀ x₀ ∈ Λ, Λ = Set.range (fun n : ℤ => x₀ + (n : ℝ) / b)) :=
  Lane2.thm_2_spectral_gap_and_rigidity_proof

/-- **Proposition 3.5 (Exact linearization and plateau half-integer aliasing obstructions):**
(1) Unconditional equivalence: for any uniformly discrete injective `lam : ℤ → ℝ` and
    `J = [-b, -a] ∪ [a, b]` (`0 < a < b`), the real-Hermitian sampling lower bound on
    `HermL2 J` holds iff `IsSamplingSetPW J lam`; combined with `LandauNecessaryDensity`
    (`[Lan67]`), this forces `b - a ≤ D⁻(range lam) / 2`.
(2) Unconditional plateau half-integer aliasing wall: if `Λ₀ = range lam` has bounded density,
    contains arbitrarily long constant-density plateaus of density `D > 0` (`lam_n = τ_j + m/D`
    on `[c_j - L_j/2, c_j + L_j/2]` with `L_j → ∞`), and `(k / 2) D ∈ (a, b)` for some `k ≥ 1`,
    then `¬ IsSamplingSetPW J lam`. -/
theorem prop_3_5_obstructions :
    (∀ (a b : ℝ) (lam : ℤ → ℝ), 0 < a → a < b →
      UniformlyDiscrete1D (Set.range lam) → Function.Injective lam →
      ((∃ A : ℝ, 0 < A ∧ ∀ g : Lp ℂ 2 (volume.restrict (symBand a b)),
          g ∈ HermL2 (symBand a b) →
          Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
          A * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2)) ↔
        IsSamplingSetPW (symBand a b) lam) ∧
      (LandauNecessaryDensity →
        IsSamplingSetPW (symBand a b) lam →
        b - a ≤ lowerBeurlingDensity1D (Set.range lam) / 2)) ∧
    (∀ (a b D : ℝ) (k : ℕ) (lam : ℤ → ℝ),
      0 < a → a < b → 0 < D → 1 ≤ k →
      BoundedDensity1D (Set.range lam) →
      a < ((k : ℝ) / 2) * D → ((k : ℝ) / 2) * D < b →
      (∃ (c τ L : ℕ → ℝ), Tendsto L atTop atTop ∧
        ∀ j : ℕ, ∀ n : ℤ, |lam n - c j| ≤ L j / 2 →
          ∃ m : ℤ, lam n = τ j + (m : ℝ) / D) →
      ¬ IsSamplingSetPW (symBand a b) lam) :=
  Lane2.prop_3_5_obstructions_proof

/-! ### Section 4 & Section 5: Theorems 3 and 4 -/

/-- **Theorem 3 (Exact exponential versus stretched-exponential decay dichotomy):**
100% unconditional:
(1) If `Λ ⊂ ℝ` is a nonempty translation set of bounded density, `f ∈ L¹(ℝ)` is nonzero on a set
    of positive measure (`¬ f =ᵐ 0`) with an integrable exponential moment
    `∫ ‖f x‖ exp(δ |x|) dx < ∞` (`δ > 0`), and `f + Λ` tiles `ℝ` at level `0`, then there
    exist `η > 0` and `c₀ > 0` with `δ̂_Λ = c₀ δ_0` on the open neighborhood `(-η, η)` of zero
    (`FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀`), uniform density `c₀` with
    uniformly bounded `O(1)` discrepancy, and a nonnegative nonzero-level Schwartz tiling
    `θ + Λ = c₀`.
(2) Conversely, for every `p ∈ (0, 1)`, `0 < Dmin < Dmax < ∞`, and `[a, b] ⊂ (0, Dmin/2)`,
    there exist `c > 0`, a uniformly discrete bounded-density set `Λ` with
    `D⁻(Λ) = Dmin < Dmax = D⁺(Λ)`, and a nonzero real even `f ∈ 𝒮(ℝ)` with
    `‖f x‖ ≤ 4 exp(-c |x|^p)` for all `x ∈ ℝ` tiling `ℝ` at level `0` everywhere with global
    centered tail decay. -/
theorem thm_3_decay_dichotomy :
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ (f : ℝ → ℂ) (δ : ℝ), 0 < δ → Integrable f → ¬ (f =ᵐ[volume] 0) →
        Integrable (fun x : ℝ => ‖f x‖ * Real.exp (δ * |x|)) →
        TilesAtLevel1D f Λ 0 →
        ∃ η c₀ : ℝ, 0 < η ∧ 0 < c₀ ∧
          FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀ ∧
          HasUniformDensity1D Λ c₀ ∧
          (∃ B : ℝ, ∀ x R : ℝ, 0 < R →
            |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B) ∧
          (∃ θ : 𝓢(ℝ, ℂ), (∀ x : ℝ, (θ x).im = 0 ∧ 0 ≤ (θ x).re) ∧
            TilesEverywhereWithTail1D (fun x => θ x) Λ (c₀ : ℂ))) ∧
    (∀ (p Dmin Dmax a b : ℝ),
      0 < p → p < 1 → 0 < Dmin → Dmin < Dmax → 0 < a → a < b → b < Dmin / 2 →
      ∃ (c : ℝ) (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        0 < c ∧
        UniformlyDiscrete1D Λ ∧
        BoundedDensity1D Λ ∧
        lowerBeurlingDensity1D Λ = Dmin ∧
        upperBeurlingDensity1D Λ = Dmax ∧
        IsRealEvenSchwartz1D f ∧
        (∀ x : ℝ, ‖f x‖ ≤ 4 * Real.exp (-c * |x| ^ p)) ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0) :=
  Lane2.thm_3_decay_dichotomy_proof thm_1_level_zero_spectra

/-- **Theorem 4 (Higher-dimensional product and zero-parallelogram irreducible tilings):**
100% unconditional for every `d ≥ 2`, `0 < Dmin ≤ dmin ≤ dmax ≤ Dmax < ∞`, and
`[a₁, b₁] ⊂ (0, Dmin/2)`, stated as two separately quantified existence claims (each binding its
own 1D base sequence `lam₁ : ℤ → ℝ`; in the underlying proof construction, both parts arise from
the same 1D base family):
(1) Existence of a 1D base sequence `lam₁ : ℤ → ℝ` whose product
    `Λ_prod = Set.range (prodPoint d lam₁)` is uniformly discrete and relatively dense, has
    `δ̂_{Λ_prod} = 0` on `((-b₁, -a₁) ∪ (a₁, b₁)) × ℝ^{d-1}`, realizes `𝒜_Beur^K = [Dmin, Dmax]`
    and `𝒜_sym^K = [dmin, dmax]` for both `K = cube` and `K = ball`, and admits no nonzero-level
    `L¹(ℝ^d)` tiling when `Dmin < Dmax`.
(2) Separately quantified existence of a 1D base sequence `lam₁ : ℤ → ℝ` and `ℓ²(ℤ^d; ℝ)`
    sequences `(α_n), (β_n^{(2)})` whose perturbed product set
    `Λ = Set.range (fun n => prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂)` is uniformly discrete
    and relatively dense and satisfies:
    (a) `δ̂_Λ = 0` on `axisSlab d a₁ b₁` and every real even `F ∈ 𝒮(ℝ^d)` with
        `tsupport (𝓕 F) ⊆ axisSlab d a₁ b₁` tiles `ℝ^d` at level `0` everywhere with tail decay;
    (b) `𝒜_Beur^K(Λ) = [Dmin, Dmax]` and `𝒜_sym^K(Λ) = [dmin, dmax]` for both `K = cube` and
        `K = ball`;
    (c) `ZeroParallelogram Λ`, `¬ IsAffineProductImage d Λ`, `HasTrivialTranslationSymmetry d Λ`,
        and every hyperplane `{x_2 = c}` meets `Λ` in at most one point. -/
theorem thm_4_higher_dim_irreducible
    (d : ℕ) (hd : 2 ≤ d)
    (Dmin dmin dmax Dmax a₁ b₁ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < Dmin / 2) :
    (∃ (lam₁ : ℤ → ℝ),
      let Λprod : Set (Euc d) := Set.range (prodPoint d lam₁)
      UniformlyDiscreteRd d Λprod ∧
      RelativelyDenseRd d Λprod ∧
      BoundedDensityRd d Λprod ∧
      FourierVanishesOnRd d Λprod
        {ξ : Euc d | a₁ < |ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩| ∧
          |ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩| < b₁} ∧
      (∀ K : WindowShape,
        beurlingSpectrumRd d K Λprod = Set.Icc Dmin Dmax ∧
        symSpectrumRd d K Λprod = Set.Icc dmin dmax) ∧
      (Dmin < Dmax → ∀ (g : Euc d → ℂ) (w : ℂ), Integrable g → w ≠ 0 →
        ¬ TilesAtLevelRd d g Λprod w)) ∧
    (∃ (lam₁ : ℤ → ℝ) (α β₂ : (Fin d → ℤ) → ℝ),
      Summable (fun n : Fin d → ℤ => (α n) ^ 2) ∧
      Summable (fun n : Fin d → ℤ => (β₂ n) ^ 2) ∧
      let e₁ : Euc d := EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
      let e₂ : Euc d := EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ 1
      let Λ : Set (Euc d) := Set.range (fun n : Fin d → ℤ =>
        prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂)
      UniformlyDiscreteRd d Λ ∧
      RelativelyDenseRd d Λ ∧
      BoundedDensityRd d Λ ∧
      FourierVanishesOnRd d Λ (axisSlab d a₁ b₁) ∧
      (∀ F : 𝓢(Euc d, ℂ), IsRealEvenSchwartzRd d F →
        tsupport (𝓕 (F : Euc d → ℂ)) ⊆ axisSlab d a₁ b₁ →
        TilesEverywhereWithTailRd d (fun x => F x) Λ 0) ∧
      (∀ K : WindowShape,
        beurlingSpectrumRd d K Λ = Set.Icc Dmin Dmax ∧
        symSpectrumRd d K Λ = Set.Icc dmin dmax) ∧
      ZeroParallelogram Λ ∧
      ¬ IsAffineProductImage d Λ ∧
      HasTrivialTranslationSymmetry d Λ ∧
      (∀ c : ℝ, Set.Subsingleton
        {x : Euc d | x ∈ Λ ∧ x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ = c})) :=
  Lane1.thm_4_higher_dim_irreducible_proof d hd Dmin dmin dmax Dmax a₁ b₁ hDmin hd₁ hd₂ hd₃ ha₁ hab₁ hb₁

end KLLevelZero
end
