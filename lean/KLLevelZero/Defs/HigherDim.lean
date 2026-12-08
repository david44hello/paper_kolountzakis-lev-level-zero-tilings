/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import KLLevelZero.Defs.DensityAndTiling

/-!
# Higher-Dimensional Density Spectra, Tilings, and Zero-Parallelogram Irreducibility

Definitions in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`, `d ≥ 2`) for Theorem 4: cube and Euclidean-ball
Beurling/symmetric density spectra, distributional Fourier vanishing, axis-centered spectral slabs
`axisSlab`, zero-parallelogram property, non-affine-product irreducibility, and trivial translation
symmetry.
-/

@[expose] public section

namespace KLLevelZero

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

/-- Ambient `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Window shape `K ∈ {cube, ball}` for higher-dimensional density spectra. -/
inductive WindowShape
  | cube
  | ball
  deriving DecidableEq

/-- The cube `x + [-R, R]^d` or open Euclidean ball `{y : ‖y - x‖ < R}` in `ℝ^d`. -/
def windowSet (d : ℕ) (K : WindowShape) (x : Euc d) (R : ℝ) : Set (Euc d) :=
  match K with
  | .cube => {y | ∀ i : Fin d, |y i - x i| ≤ R}
  | .ball => Metric.ball x R

/-- Half-open unit cube `x + [0, 1)^d` in `ℝ^d`. -/
def unitCube (d : ℕ) (x : Euc d) : Set (Euc d) :=
  {y | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1}

/-- Bounded density in `ℝ^d`: `sup_{x ∈ ℝ^d} #(Λ ∩ (x + [0, 1)^d)) < ∞`. -/
def BoundedDensityRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ M : ℕ, ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M

/-- Uniform discreteness in `ℝ^d`: distinct points of `Λ` stay separated by at least `δ > 0`. -/
def UniformlyDiscreteRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y

/-- Relative density in `ℝ^d`: every ball of radius `R` meets `Λ`. -/
def RelativelyDenseRd (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : Euc d, (Λ ∩ Metric.ball x R).Nonempty

/-- Higher-dimensional Beurling density spectrum `𝒜_Beur^K(Λ)` for `K ∈ {cube, ball}`. -/
def beurlingSpectrumRd (d : ℕ) (K : WindowShape) (Λ : Set (Euc d)) : Set ℝ :=
  {L : ℝ | ∃ (x : ℕ → Euc d) (R : ℕ → ℝ),
    Tendsto R atTop atTop ∧
    Tendsto (fun m =>
      ((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) /
        (volume (windowSet d K (x m) (R m))).toReal)
      atTop (nhds L)}

/-- Higher-dimensional symmetric density spectrum `𝒜_sym^K(Λ)` for `K ∈ {cube, ball}`. -/
def symSpectrumRd (d : ℕ) (K : WindowShape) (Λ : Set (Euc d)) : Set ℝ :=
  {L : ℝ | ∃ (R : ℕ → ℝ),
    Tendsto R atTop atTop ∧
    Tendsto (fun m =>
      ((Λ ∩ windowSet d K 0 (R m)).ncard : ℝ) /
        (volume (windowSet d K 0 (R m))).toReal)
      atTop (nhds L)}

/-- Distributional pairing `⟨δ̂_Λ, φ⟩ = ∑_{λ ∈ Λ} φ̂(λ)` in `ℝ^d`. -/
noncomputable def deltaHatEvalRd (d : ℕ) (Λ : Set (Euc d)) (φ : Euc d → ℂ) : ℂ :=
  ∑' y : Λ, 𝓕 φ (y : Euc d)

/-- `δ̂_Λ = 0` on an open set `U ⊂ ℝ^d` in `𝒮'(ℝ^d)`. -/
def FourierVanishesOnRd (d : ℕ) (Λ : Set (Euc d)) (U : Set (Euc d)) : Prop :=
  ∀ φ : Euc d → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEvalRd d Λ φ = 0

/-- `F + Λ` tiles `ℝ^d` at level `w : ℂ` almost everywhere. -/
def TilesAtLevelRd (d : ℕ) (F : Euc d → ℂ) (Λ : Set (Euc d)) (w : ℂ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Euc d)),
    Summable (fun y : Λ => ‖F (x - (y : Euc d))‖) ∧
    (∑' y : Λ, F (x - (y : Euc d))) = w

/-- Strong everywhere tiling in `ℝ^d` with absolute convergence at every `x`, uniform convergence
on compact subsets, and global centered tail decay. -/
def TilesEverywhereWithTailRd (d : ℕ) (F : Euc d → ℂ) (Λ : Set (Euc d)) (w : ℂ) : Prop :=
  (∀ x : Euc d, Summable (fun y : Λ => ‖F (x - (y : Euc d))‖) ∧
    (∑' y : Λ, F (x - (y : Euc d))) = w) ∧
  (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : Euc d,
    (∑' y : {z : Λ // T < ‖(z : Euc d) - x‖}, ‖F (x - (y.1 : Euc d))‖) < ε) ∧
  (∀ K : Set (Euc d), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
    (∑' y : {z : Λ // R < ‖(z : Euc d)‖}, ‖F (x - (y.1 : Euc d))‖) < ε)

/-- A nonzero real-valued even Schwartz function `F ∈ 𝒮(ℝ^d)`. -/
def IsRealEvenSchwartzRd (d : ℕ) (F : 𝓢(Euc d, ℂ)) : Prop :=
  (∃ x : Euc d, F x ≠ 0) ∧ (∀ x : Euc d, (F x).im = 0) ∧ (∀ x : Euc d, F (-x) = F x)

/-- Open axis-centered slab `Q_axis^* = ((-b₁, -a₁) ∪ (a₁, b₁)) × (-1/4, 1/4)^{d-1} ⊂ ℝ^d`. -/
def axisSlab (d : ℕ) (a₁ b₁ : ℝ) : Set (Euc d) :=
  {ξ | (∀ h : 0 < d, a₁ < |ξ ⟨0, h⟩| ∧ |ξ ⟨0, h⟩| < b₁) ∧
       (∀ i : Fin d, i.val ≠ 0 → |ξ i| < (1 : ℝ) / 4)}

/-- Base product lattice point `μ_n = (lam₁(n_0), n_1, ..., n_{d-1}) ∈ ℝ^d` for `n : Fin d → ℤ`. -/
noncomputable def prodPoint (d : ℕ) (lam₁ : ℤ → ℝ) (n : Fin d → ℤ) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then lam₁ (n i) else (n i : ℝ))

/-- Zero-parallelogram property: `p₁ + p₄ = p₂ + p₃` forces `{p₁, p₄} = {p₂, p₃}`. -/
def ZeroParallelogram {E : Type*} [AddCommMonoid E] (Λ : Set E) : Prop :=
  ∀ p₁ ∈ Λ, ∀ p₂ ∈ Λ, ∀ p₃ ∈ Λ, ∀ p₄ ∈ Λ,
    p₁ + p₄ = p₂ + p₃ → (p₁ = p₂ ∧ p₄ = p₃) ∨ (p₁ = p₃ ∧ p₄ = p₂)

/-- `Λ ⊂ ℝ^d` is an invertible affine image `A(Γ₁ × Γ₂) + v` of a nontrivial Cartesian product
(`|Γ₁|, |Γ₂| ≥ 2`, `d₁, d₂ ≥ 1`, `d₁ + d₂ = d`). -/
def IsAffineProductImage (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∃ (d₁ d₂ : ℕ), 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ + d₂ = d ∧
    ∃ (A : (Euc d₁ × Euc d₂) ≃L[ℝ] Euc d) (v : Euc d)
      (Γ₁ : Set (Euc d₁)) (Γ₂ : Set (Euc d₂)),
      Γ₁.Nontrivial ∧ Γ₂.Nontrivial ∧
      Λ = (fun p : Euc d₁ × Euc d₂ => A p + v) '' (Γ₁ ×ˢ Γ₂)

/-- `Λ ⊂ ℝ^d` has trivial translation symmetry group `{v : Λ + v = Λ} = {0}`. -/
def HasTrivialTranslationSymmetry (d : ℕ) (Λ : Set (Euc d)) : Prop :=
  ∀ v : Euc d, (fun x => x + v) '' Λ = Λ → v = 0

end KLLevelZero
end
