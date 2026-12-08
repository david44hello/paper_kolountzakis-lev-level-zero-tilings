/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import KLLevelZero.Defs.DensityAndTiling

/-!
# Spectral Construction Objects (Section 2 & Proposition 3.3)

Definitions of the smooth bump transition `bumpPsi0` / `bumpEta0` / `bumpMr`, the bundled
3-plateau cycle diffeomorphism `SmoothCycleDiffeo`, the explicit Poisson residual constant
`poissonK0`, the Hermitian `L²` space `HermL2`, the sampling/synthesis/linearization/quadratic
operators `sampleOp`, `synthOp`, `linPerturbOp`, `quadKernel`, `quadOp`, and Paley–Wiener
sampling sets `IsSamplingSetPW`.
-/

@[expose] public section

namespace KLLevelZero

open MeasureTheory Filter Topology

/-! ### Smooth Transition Function (Lemma 2.1) -/

/-- `ψ₀(u) = exp(-1 / (u(1 - u)))` on `(0, 1)` and `0` outside `(0, 1)`. -/
noncomputable def bumpPsi0 (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0

/-- Normalized smooth transition `η₀(u) = (∫_{-∞}^u ψ₀(v) dv) / (∫_0^1 ψ₀(v) dv)`. -/
noncomputable def bumpEta0 (u : ℝ) : ℝ :=
  (∫ v in Set.Iic u, bumpPsi0 v) / (∫ v in Set.Icc (0 : ℝ) 1, bumpPsi0 v)

/-- Derivative sup-norm `M_r := max_{u ∈ [0, 1]} |η₀^(r)(u)|`. -/
noncomputable def bumpMr (r : ℕ) : ℝ :=
  sSup ((fun u : ℝ => |iteratedDeriv r bumpEta0 u|) '' Set.Icc (0 : ℝ) 1)

/-- Bundled smooth 3-plateau cycle diffeomorphism `φ : ℝ → ℝ` with scale parameter `C₀ ≥ 1`
for prescribed density parameters `0 < D⁻ ≤ d₋ ≤ d₊ ≤ D⁺ < ∞` (Lemma 2.1). -/
structure SmoothCycleDiffeo (Dmin dmin dmax Dmax C₀ : ℝ) where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  odd : ∀ t : ℝ, φ (-t) = -φ t
  strictMono : StrictMono φ
  zero_eq : φ 0 = 0
  deriv_bounds : ∀ t : ℝ, 1 / Dmax ≤ deriv φ t ∧ deriv φ t ≤ 1 / Dmin
  higher_deriv_bounds : ∀ r : ℕ, 2 ≤ r → ∀ t : ℝ,
    |iteratedDeriv r φ t| ≤ (1 / Dmin - 1 / Dmax) * bumpMr (r - 1) / (2 * C₀) ^ (r - 1)
  midpoint_seq : ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
    ∀ j : ℕ, deriv φ (R j) = 1 / dmin ∧ deriv φ (-(R j)) = 1 / dmin ∧
      iteratedDeriv 2 φ (R j) = 0 ∧ iteratedDeriv 2 φ (-(R j)) = 0
  int_deriv3 : Integrable (fun t => |iteratedDeriv 3 φ t|) ∧
    (∫ t : ℝ, |iteratedDeriv 3 φ t|) ≤ 2 * (1 / Dmin - 1 / Dmax) * bumpMr 2 / C₀
  int_deriv2_sq : Integrable (fun t => (iteratedDeriv 2 φ t) ^ 2) ∧
    (∫ t : ℝ, (iteratedDeriv 2 φ t) ^ 2) ≤ 2 * (1 / Dmin - 1 / Dmax) ^ 2 * (bumpMr 1) ^ 2 / C₀
  base_gaps : ∀ n : ℤ, 1 / Dmax ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ 1 / Dmin
  perturbed_spectra : ∀ (α : ℤ → ℝ) (δ : ℝ), 0 ≤ δ → δ < 1 / (4 * Dmax) → (∀ n : ℤ, |α n| ≤ δ) →
    let Λ : Set ℝ := Set.range (fun n : ℤ => φ n + α n)
    UniformlyDiscrete1D Λ ∧
    (∀ n : ℤ, 1 / (2 * Dmax) ≤ (φ (n + 1) + α (n + 1)) - (φ n + α n) ∧
      (φ (n + 1) + α (n + 1)) - (φ n + α n) ≤ 1 / Dmin + 1 / (2 * Dmax)) ∧
    beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧
    symSpectrum1D Λ = Set.Icc dmin dmax

/-- Explicit `C₀`-independent Poisson residual constant `K₀` from Lemma 2.2. -/
noncomputable def poissonK0 (a b : ℝ) (m : ℕ) (Dmin Dmax : ℝ) : ℝ :=
  let Δ := 1 / Dmin - 1 / Dmax
  let γ₀ := min (a / Dmax - (m : ℝ)) (((m : ℝ) + 1) - b / Dmin)
  (1 / (2 * Real.pi ^ 2)) *
    (b * Δ * bumpMr 2 * ((4 * (m : ℝ) + 3) / γ₀ ^ 3 + 4) +
     3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 * ((4 * (m : ℝ) + 3) / γ₀ ^ 4 + 4))

/-! ### Hermitian `L²` Space, Frame Operators, and Quadratic Remainder (Lemmas 2.3–2.4) -/

/-- A function `g : ℝ → ℂ` is Hermitian-symmetric on `J`: `g(-ξ) = conj(g(ξ))` a.e. on `J`. -/
def IsHermitianOn (J : Set ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ᵐ ξ ∂(volume.restrict J), g (-ξ) = starRingEnd ℂ (g ξ)

/-- Real Hilbert subspace `H_J = L²_Herm(J)` of Hermitian-symmetric functions in
`Lp ℂ 2 (volume.restrict J)`. -/
def HermL2 (J : Set ℝ) : Set (Lp ℂ 2 (volume.restrict J)) :=
  {g | ∀ᵐ ξ ∂(volume.restrict J), g (-ξ) = starRingEnd ℂ (g ξ)}

/-- Real sequence space `ℓ²(ℤ; ℝ)`. -/
abbrev Ell2Z : Type := lp (fun _ : ℤ => ℝ) 2

/-- Sampling coordinate `(A g)_n = ∫_J g(ξ) exp(2πi lam_n ξ) dξ`. -/
noncomputable def sampleCoord (J : Set ℝ) (lam : ℤ → ℝ) (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ ξ in J, g ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))

/-- Quadratic remainder kernel `q(t) = exp(-i t) - 1 + i t`. -/
noncomputable def quadKernel (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ)) - 1 + Complex.I * (t : ℂ)

/-- Nonlinear quadratic perturbation operator `Q(α)(ξ) = ∑' n, q(2π ξ α_n) exp(-2πi ξ lam_n)`. -/
noncomputable def quadOp (lam : ℤ → ℝ) (α : Ell2Z) (ξ : ℝ) : ℂ :=
  ∑' n : ℤ, quadKernel (2 * Real.pi * ξ * α n) *
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))

/-- `Λ₀ = range lam` is a sampling set for the Paley–Wiener space `PW_J` (equivalently, the
sampling operator `g ↦ (∫_J g(ξ) e^{2πi lam_n ξ} dξ)_{n ∈ ℤ}` satisfies two-sided `ℓ²`-frame
bounds on `L²(J)`). -/
def IsSamplingSetPW (J : Set ℝ) (lam : ℤ → ℝ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
    ∀ g : Lp ℂ 2 (volume.restrict J),
      Summable (fun n : ℤ => ‖sampleCoord J lam g n‖ ^ 2) ∧
      A * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord J lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord J lam g n‖ ^ 2) ≤ B * ‖g‖ ^ 2

end KLLevelZero
end
