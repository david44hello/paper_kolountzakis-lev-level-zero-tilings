/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import KLLevelZero.Paper.Statements

/-!
# Standalone Solution: Level-Zero Translational Tilings Without Uniform Density

Proves all five flagship 100%-unconditional main theorems matching `RegistryChallenge.lean`
verbatim in `namespace KLLevelZeroRegistry`, directly from `KLLevelZero.Paper.Statements`:
- `thm_1_level_zero_spectra` (Theorem 1)
- `cor_1_2_lev_level_zero_only` (Corollary 1.2)
- `thm_2_spectral_gap_and_rigidity` (Theorem 2 — unconditional core)
- `thm_3_decay_dichotomy` (Theorem 3)
- `thm_4_higher_dim_irreducible` (Theorem 4)
-/

@[expose] public section

namespace KLLevelZeroRegistry

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

/-! ### Part 1: One-Dimensional Density Spectra, Distributional Gaps, and Tilings -/

def BoundedDensity1D (Λ : Set ℝ) : Prop :=
  ∃ M : ℕ, ∀ x : ℝ, (Λ ∩ Set.Ico x (x + 1)).Finite ∧ (Λ ∩ Set.Ico x (x + 1)).ncard ≤ M

def UniformlyDiscrete1D (Λ : Set ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y|

def beurlingSpectrum1D (Λ : Set ℝ) : Set ℝ :=
  {L : ℝ | ∃ (x : ℕ → ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ Set.Ico (x m) (x m + R m)).ncard : ℝ) / R m) atTop (nhds L)}

def symSpectrum1D (Λ : Set ℝ) : Set ℝ :=
  {L : ℝ | ∃ (R : ℕ → ℝ), Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ Set.Icc (-R m) (R m)).ncard : ℝ) / (2 * R m)) atTop (nhds L)}

noncomputable def lowerBeurlingDensity1D (Λ : Set ℝ) : ℝ := sInf (beurlingSpectrum1D Λ)
noncomputable def upperBeurlingDensity1D (Λ : Set ℝ) : ℝ := sSup (beurlingSpectrum1D Λ)

def HasUniformDensity1D (Λ : Set ℝ) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
    |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) / R - D| < ε

def IsSmoothCompactSupportIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (φ : E → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

noncomputable def deltaHatEval1D (Λ : Set ℝ) (φ : ℝ → ℂ) : ℂ := ∑' y : Λ, 𝓕 φ (y : ℝ)

def FourierVanishesOn1D (Λ : Set ℝ) (U : Set ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEval1D Λ φ = 0

def FourierEqDiracOn1D (Λ : Set ℝ) (U : Set ℝ) (c₀ : ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEval1D Λ φ = (c₀ : ℂ) * φ 0

def TilesAtLevel1D (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ),
    Summable (fun y : Λ => ‖f (x - (y : ℝ))‖) ∧ (∑' y : Λ, f (x - (y : ℝ))) = w

def TilesEverywhereWithTail1D (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  (∀ x : ℝ, Summable (fun y : Λ => ‖f (x - (y : ℝ))‖) ∧ (∑' y : Λ, f (x - (y : ℝ))) = w) ∧
  (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ,
    (∑' y : {z : Λ // T < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖) < ε) ∧
  (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
    (∑' y : {z : Λ // R < |(z : ℝ)|}, ‖f (x - (y.1 : ℝ))‖) < ε)

def IsRealEvenSchwartz1D (f : 𝓢(ℝ, ℂ)) : Prop :=
  (∃ x : ℝ, f x ≠ 0) ∧ (∀ x : ℝ, (f x).im = 0) ∧ (∀ x : ℝ, f (-x) = f x)

def InHalfWindow (m : ℕ) (Dmin Dmax a b : ℝ) : Prop :=
  ((m : ℝ) * Dmax < a ∧ a < b ∧ b < ((m : ℝ) + (1 : ℝ) / 2) * Dmin) ∨
  (((m : ℝ) + (1 : ℝ) / 2) * Dmax < a ∧ a < b ∧ b < ((m : ℝ) + 1) * Dmin)

def symBandOpen (a b : ℝ) : Set ℝ := Set.Ioo (-b) (-a) ∪ Set.Ioo a b

/-! ### Part 2: Higher-Dimensional Density Spectra, Tilings, and Zero-Parallelogram Sets -/

abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

inductive WindowShape
  | cube
  | ball
  deriving DecidableEq

def windowSet (d : ℕ) (K : WindowShape) (x : Euc d) (R : ℝ) : Set (Euc d) :=
  match K with
  | .cube => {y | ∀ i : Fin d, |y i - x i| ≤ R}
  | .ball => Metric.ball x R

def unitCube (d : ℕ) (x : Euc d) : Set (Euc d) :=
  {y | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1}

def BoundedDensityRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ M : ℕ, ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M

def UniformlyDiscreteRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y

def RelativelyDenseRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : Euc d, (Λ ∩ Metric.ball x R).Nonempty

def beurlingSpectrumRd (d : ℕ) (K : WindowShape) (Λ : Set (Euc d)) : Set ℝ :=
  {L : ℝ | ∃ (x : ℕ → Euc d) (R : ℕ → ℝ), Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) /
      (volume (windowSet d K (x m) (R m))).toReal) atTop (nhds L)}

def symSpectrumRd (d : ℕ) (K : WindowShape) (Λ : Set (Euc d)) : Set ℝ :=
  {L : ℝ | ∃ (R : ℕ → ℝ), Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ windowSet d K 0 (R m)).ncard : ℝ) /
      (volume (windowSet d K 0 (R m))).toReal) atTop (nhds L)}

noncomputable def deltaHatEvalRd (d : ℕ) (Λ : Set (Euc d)) (φ : Euc d → ℂ) : ℂ :=
  ∑' y : Λ, 𝓕 φ (y : Euc d)

def FourierVanishesOnRd (d : ℕ) (Λ : Set (Euc d)) (U : Set (Euc d)) : Prop :=
  ∀ φ : Euc d → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEvalRd d Λ φ = 0

def TilesAtLevelRd (d : ℕ) (F : Euc d → ℂ) (Λ : Set (Euc d)) (w : ℂ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Euc d)),
    Summable (fun y : Λ => ‖F (x - (y : Euc d))‖) ∧ (∑' y : Λ, F (x - (y : Euc d))) = w

def TilesEverywhereWithTailRd (d : ℕ) (F : Euc d → ℂ) (Λ : Set (Euc d)) (w : ℂ) : Prop :=
  (∀ x : Euc d, Summable (fun y : Λ => ‖F (x - (y : Euc d))‖) ∧
    (∑' y : Λ, F (x - (y : Euc d))) = w) ∧
  (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : Euc d,
    (∑' y : {z : Λ // T < ‖(z : Euc d) - x‖}, ‖F (x - (y.1 : Euc d))‖) < ε) ∧
  (∀ K : Set (Euc d), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
    (∑' y : {z : Λ // R < ‖(z : Euc d)‖}, ‖F (x - (y.1 : Euc d))‖) < ε)

def IsRealEvenSchwartzRd (d : ℕ) (F : 𝓢(Euc d, ℂ)) : Prop :=
  (∃ x : Euc d, F x ≠ 0) ∧ (∀ x : Euc d, (F x).im = 0) ∧ (∀ x : Euc d, F (-x) = F x)

def axisSlab (d : ℕ) (a₁ b₁ : ℝ) : Set (Euc d) :=
  {ξ | (∀ h : 0 < d, a₁ < |ξ ⟨0, h⟩| ∧ |ξ ⟨0, h⟩| < b₁) ∧
       (∀ i : Fin d, i.val ≠ 0 → |ξ i| < (1 : ℝ) / 4)}

noncomputable def prodPoint (d : ℕ) (lam₁ : ℤ → ℝ) (n : Fin d → ℤ) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then lam₁ (n i) else (n i : ℝ))

def ZeroParallelogram {E : Type*} [AddCommMonoid E] (Λ : Set E) : Prop :=
  ∀ p₁ ∈ Λ, ∀ p₂ ∈ Λ, ∀ p₃ ∈ Λ, ∀ p₄ ∈ Λ,
    p₁ + p₄ = p₂ + p₃ → (p₁ = p₂ ∧ p₄ = p₃) ∨ (p₁ = p₃ ∧ p₄ = p₂)

def IsAffineProductImage (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ (d₁ d₂ : ℕ), 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ + d₂ = d ∧
    ∃ (A : (Euc d₁ × Euc d₂) ≃L[ℝ] Euc d) (v : Euc d)
      (Γ₁ : Set (Euc d₁)) (Γ₂ : Set (Euc d₂)),
      Γ₁.Nontrivial ∧ Γ₂.Nontrivial ∧
      Λ = (fun p : Euc d₁ × Euc d₂ => A p + v) '' (Γ₁ ×ˢ Γ₂)

def HasTrivialTranslationSymmetry (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∀ v : Euc d, (fun x => x + v) '' Λ = Λ → v = 0

/-! ### Part 3: Five Flagship Unconditional Main Theorems -/

/-- **Theorem 1:** Negative resolution of Kolountzakis–Lev (2021), realizing arbitrary prescribed
Beurling spectra `[Dmin, Dmax]` and nested symmetric spectra `[dmin, dmax]` across every
alias-free half-window of order `m : ℕ`. -/
theorem thm_1_level_zero_spectra
    (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha : 0 < a) (hWin : InHalfWindow m Dmin Dmax a b) :
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧ IsRealEvenSchwartz1D f ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      FourierVanishesOn1D Λ (symBandOpen a b) ∧
      beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧ symSpectrum1D Λ = Set.Icc dmin dmax :=
  KLLevelZero.thm_1_level_zero_spectra m Dmin dmin dmax Dmax a b hDmin hd₁ hd₂ hd₃ ha hWin

/-- **Corollary 1.2:** Every nonzero-level `L¹` tiling over a bounded-density set `Λ` forces
uniform density via Fubini–Tonelli averaging, yielding an elementary reproof of Lev's existence
theorem for uniformly discrete level-zero-only sets. -/
theorem cor_1_2_lev_level_zero_only :
    (∀ (Λ : Set ℝ), BoundedDensity1D Λ →
      ∀ (g : ℝ → ℂ) (w : ℂ), Integrable g → w ≠ 0 → TilesAtLevel1D g Λ w →
        (∫ x : ℝ, g x) ≠ 0 ∧ (w / ∫ x : ℝ, g x).im = 0 ∧
        HasUniformDensity1D Λ (w / ∫ x : ℝ, g x).re ∧
        lowerBeurlingDensity1D Λ = upperBeurlingDensity1D Λ) ∧
    (∀ (Dmin Dmax : ℝ), 0 < Dmin → Dmin < Dmax →
      ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧ IsRealEvenSchwartz1D f ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
        (∀ (g : ℝ → ℂ) (w : ℂ), Integrable g → w ≠ 0 → ¬ TilesAtLevel1D g Λ w)) :=
  KLLevelZero.cor_1_2_lev_level_zero_only

/-- **Theorem 2 (Unconditional Core):** Sharp spectral-gap lower bound `b - a ≤ D⁻(Λ)` for
relatively dense bounded-density sets, sharpness on `s⁻¹ ℤ`, and deterministic zero-adjacent
single-lattice rigidity (`a = 0`, `D⁻(Λ) = b` forces `Λ = x₀ + b⁻¹ ℤ`). -/
theorem thm_2_spectral_gap_and_rigidity :
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ (a b : ℝ), a < b → FourierVanishesOn1D Λ (Set.Ioo a b) →
        0 < lowerBeurlingDensity1D Λ → b - a ≤ lowerBeurlingDensity1D Λ) ∧
    (∀ s : ℝ, 0 < s →
      let Γ : Set ℝ := Set.range (fun n : ℤ => (n : ℝ) / s)
      BoundedDensity1D Γ ∧ lowerBeurlingDensity1D Γ = s ∧
      ∀ m : ℤ, FourierVanishesOn1D Γ (Set.Ioo ((m : ℝ) * s) (((m : ℝ) + 1) * s))) ∧
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ b : ℝ, 0 < b → FourierVanishesOn1D Λ (Set.Ioo 0 b) →
        lowerBeurlingDensity1D Λ = b →
        ∀ x₀ ∈ Λ, Λ = Set.range (fun n : ℤ => x₀ + (n : ℝ) / b)) :=
  ⟨KLLevelZero.thm_2_spectral_gap_and_rigidity.1,
   KLLevelZero.thm_2_spectral_gap_and_rigidity.2.2.1,
   KLLevelZero.thm_2_spectral_gap_and_rigidity.2.2.2⟩

/-- **Theorem 3:** Exact exponential versus stretched-exponential decay dichotomy: any level-zero
tiling over a nonempty bounded-density set `Λ` by an integrable function `f` that is nonzero on a
set of positive measure (`¬ f =ᵐ 0`) and has an integrable exponential moment (`δ > 0`) forces
`δ̂_Λ = c₀ δ_0` on some open neighborhood `(-η, η)` of zero (`η > 0`), uniform density with `O(1)`
discrepancy, and a nonnegative nonzero-level Schwartz tiling, while every rate `p ∈ (0, 1)` refutes
uniform density. -/
theorem thm_3_decay_dichotomy :
    (∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
      ∀ (f : ℝ → ℂ) (δ : ℝ), 0 < δ → Integrable f → ¬ (f =ᵐ[volume] 0) →
        Integrable (fun x : ℝ => ‖f x‖ * Real.exp (δ * |x|)) → TilesAtLevel1D f Λ 0 →
        ∃ η c₀ : ℝ, 0 < η ∧ 0 < c₀ ∧
          FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀ ∧ HasUniformDensity1D Λ c₀ ∧
          (∃ B : ℝ, ∀ x R : ℝ, 0 < R →
            |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B) ∧
          (∃ θ : 𝓢(ℝ, ℂ), (∀ x : ℝ, (θ x).im = 0 ∧ 0 ≤ (θ x).re) ∧
            TilesEverywhereWithTail1D (fun x => θ x) Λ (c₀ : ℂ))) ∧
    (∀ (p Dmin Dmax a b : ℝ),
      0 < p → p < 1 → 0 < Dmin → Dmin < Dmax → 0 < a → a < b → b < Dmin / 2 →
      ∃ (c : ℝ) (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        0 < c ∧ UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧
        lowerBeurlingDensity1D Λ = Dmin ∧ upperBeurlingDensity1D Λ = Dmax ∧
        IsRealEvenSchwartz1D f ∧ (∀ x : ℝ, ‖f x‖ ≤ 4 * Real.exp (-c * |x| ^ p)) ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0) :=
  KLLevelZero.thm_3_decay_dichotomy

/-- **Theorem 4:** Higher-dimensional (`d ≥ 2`) level-zero Schwartz tilings realizing arbitrary
cube and Euclidean-ball spectra, stated as two separately quantified existence claims: (1) a
product set `Λprod` (no nonzero-level `L¹` tiling when `Dmin < Dmax`), and (2) an `ℓ²(ℤ^d)`-
perturbed product set `Λ` with `ZeroParallelogram`, no affine product image, and trivial
translation symmetry (built from the same 1D base family in the proof). -/
theorem thm_4_higher_dim_irreducible
    (d : ℕ) (hd : 2 ≤ d)
    (Dmin dmin dmax Dmax a₁ b₁ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < Dmin / 2) :
    (∃ (lam₁ : ℤ → ℝ),
      let Λprod : Set (Euc d) := Set.range (prodPoint d lam₁)
      UniformlyDiscreteRd d Λprod ∧ RelativelyDenseRd d Λprod ∧ BoundedDensityRd d Λprod ∧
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
      UniformlyDiscreteRd d Λ ∧ RelativelyDenseRd d Λ ∧ BoundedDensityRd d Λ ∧
      FourierVanishesOnRd d Λ (axisSlab d a₁ b₁) ∧
      (∀ F : 𝓢(Euc d, ℂ), IsRealEvenSchwartzRd d F →
        tsupport (𝓕 (F : Euc d → ℂ)) ⊆ axisSlab d a₁ b₁ →
        TilesEverywhereWithTailRd d (fun x => F x) Λ 0) ∧
      (∀ K : WindowShape,
        beurlingSpectrumRd d K Λ = Set.Icc Dmin Dmax ∧
        symSpectrumRd d K Λ = Set.Icc dmin dmax) ∧
      ZeroParallelogram Λ ∧ ¬ IsAffineProductImage d Λ ∧
      HasTrivialTranslationSymmetry d Λ ∧
      (∀ c : ℝ, Set.Subsingleton
        {x : Euc d | x ∈ Λ ∧ x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ = c})) := by
  obtain ⟨⟨lam₁, h1, h2, h3, h4, h5, h6⟩,
          ⟨lam₂, α, β₂, hs1, hs2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩⟩ :=
    KLLevelZero.thm_4_higher_dim_irreducible d hd Dmin dmin dmax Dmax a₁ b₁
      hDmin hd₁ hd₂ hd₃ ha₁ hab₁ hb₁
  refine ⟨⟨lam₁, h1, h2, h3, h4, fun K => ?_, h6⟩,
          ⟨lam₂, α, β₂, hs1, hs2, g1, g2, g3, g4, g5, fun K => ?_, g7, g8, g9, g10⟩⟩
  · cases K with
    | cube => exact h5 .cube
    | ball => exact h5 .ball
  · cases K with
    | cube => exact g6 .cube
    | ball => exact g6 .ball

end KLLevelZeroRegistry
end
