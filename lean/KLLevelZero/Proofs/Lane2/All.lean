/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import KLLevelZero.Proofs.Lane2.Cor12
public import KLLevelZero.Proofs.Lane2.Lem31
public import KLLevelZero.Proofs.Lane2.Lem32
public import KLLevelZero.Proofs.Lane2.Prop35
public import KLLevelZero.Proofs.Lane2.Thm2
public import KLLevelZero.Proofs.Lane2.Thm2Part1Main
public import KLLevelZero.Proofs.Lane2.Thm3
public import KLLevelZero.Proofs.Lane2.Thm3Part2

/-!
# Lane 2 Master Export — All Six Disjoint Paper Declarations

Exports the six Lane 2 proof declarations with types matching `KLLevelZero/Paper/Statements.lean`:
1. `cor_1_2_lev_level_zero_only_proof` (parameterized by Theorem 1)
2. `lem_3_1_isolated_origin_proof` (from `Lem31`, 100% standalone)
3. `lem_3_2_block_extraction_proof` (from `Lem32`, 100% standalone)
4. `thm_2_spectral_gap_and_rigidity_proof` (100% standalone)
5. `prop_3_5_obstructions_proof` (100% standalone)
6. `thm_3_decay_dichotomy_proof` (parameterized by Theorem 1)
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

/-- Type of `KLLevelZero.thm_1_level_zero_spectra` (for parameterizing Lane 2 results that invoke Theorem 1). -/
abbrev Thm1Type : Prop :=
  ∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
    0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → 0 < a →
    InHalfWindow m Dmin Dmax a b →
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧
      BoundedDensity1D Λ ∧
      IsRealEvenSchwartz1D f ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      FourierVanishesOn1D Λ (symBandOpen a b) ∧
      beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧
      symSpectrum1D Λ = Set.Icc dmin dmax

/-- **Corollary 1.2** (`KLLevelZero.cor_1_2_lev_level_zero_only`), parameterized by Theorem 1. -/
theorem cor_1_2_lev_level_zero_only_proof (hThm1 : Thm1Type) :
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
  ⟨cor_1_2_part1, cor_1_2_part2_of_thm1 hThm1⟩

/-- **Theorem 2** (`KLLevelZero.thm_2_spectral_gap_and_rigidity`), 100% standalone. -/
theorem thm_2_spectral_gap_and_rigidity_proof :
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
  ⟨thm_2_part1a_bound, thm_2_part1b_kl21, thm_2_part1c_sharpness, thm_2_part2_rigidity⟩

/-- **Proposition 3.5** (`KLLevelZero.prop_3_5_obstructions`), 100% standalone. -/
theorem prop_3_5_obstructions_proof :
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
  ⟨prop_3_5_part1, prop_3_5_part2⟩

/-- **Theorem 3** (`KLLevelZero.thm_3_decay_dichotomy`), parameterized by Theorem 1. -/
theorem thm_3_decay_dichotomy_proof (hThm1 : Thm1Type) :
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
  ⟨thm_3_part1, thm_3_part2_of_thm1 hThm1⟩

end KLLevelZero.Lane2
end
