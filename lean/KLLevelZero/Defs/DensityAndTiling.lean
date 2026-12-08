/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Density Spectra, Distributional Spectral Gaps, and Translational Tilings

Core definitions for bounded-density discrete sets `Λ ⊂ ℝ`, Beurling (sliding-window) and
symmetric density spectra `beurlingSpectrum1D` / `symSpectrum1D`, lower and upper Beurling
densities, distributional Fourier vanishing on open sets, translational tilings at level `w`,
and alias-free spectral half-windows.
-/

@[expose] public section

namespace KLLevelZero

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

/-! ### Discrete Sets and Density Conditions in `ℝ` -/

/-- Bounded density in `ℝ`: there exists `M : ℕ` such that every half-open unit interval
`[x, x + 1)` contains finitely many points of `Λ`, at most `M`. -/
def BoundedDensity1D (Λ : Set ℝ) : Prop :=
  ∃ M : ℕ, ∀ x : ℝ, (Λ ∩ Set.Ico x (x + 1)).Finite ∧ (Λ ∩ Set.Ico x (x + 1)).ncard ≤ M

/-- Uniform discreteness in `ℝ`: distinct points of `Λ` are separated by at least `δ > 0`. -/
def UniformlyDiscrete1D (Λ : Set ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y|

/-- Relative density in `ℝ`: every half-open interval `[x, x + R)` contains a point of `Λ`. -/
def RelativelyDense1D (Λ : Set ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, (Λ ∩ Set.Ico x (x + R)).Nonempty

/-! ### Beurling and Symmetric Density Spectra in `ℝ` -/

/-- The Beurling (sliding-window) density spectrum `𝒜_Beur(Λ)` of `Λ ⊂ ℝ`. -/
def beurlingSpectrum1D (Λ : Set ℝ) : Set ℝ :=
  {L : ℝ | ∃ (x : ℕ → ℝ) (R : ℕ → ℝ),
    Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ Set.Ico (x m) (x m + R m)).ncard : ℝ) / R m) atTop (nhds L)}

/-- The symmetric density spectrum `𝒜_sym(Λ)` of `Λ ⊂ ℝ`. -/
def symSpectrum1D (Λ : Set ℝ) : Set ℝ :=
  {L : ℝ | ∃ (R : ℕ → ℝ),
    Tendsto R atTop atTop ∧
    Tendsto (fun m => ((Λ ∩ Set.Icc (-R m) (R m)).ncard : ℝ) / (2 * R m)) atTop (nhds L)}

/-- Lower Beurling density `D⁻(Λ) := inf 𝒜_Beur(Λ)`. -/
noncomputable def lowerBeurlingDensity1D (Λ : Set ℝ) : ℝ :=
  sInf (beurlingSpectrum1D Λ)

/-- Upper Beurling density `D⁺(Λ) := sup 𝒜_Beur(Λ)`. -/
noncomputable def upperBeurlingDensity1D (Λ : Set ℝ) : ℝ :=
  sSup (beurlingSpectrum1D Λ)

/-- `Λ ⊂ ℝ` has uniform density `D`: `#(Λ ∩ [x, x + R)) / R → D` as `R → +∞`, uniformly in `x`. -/
def HasUniformDensity1D (Λ : Set ℝ) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
    |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) / R - D| < ε

/-- `Λ ⊂ ℝ` has ordinary (symmetric) density `d`: `𝒜_sym(Λ) = {d}`. -/
def HasSymDensity1D (Λ : Set ℝ) (d : ℝ) : Prop :=
  symSpectrum1D Λ = {d}

/-! ### Smooth Compactly Supported Test Functions and Distributional Fourier Transform -/

/-- `φ ∈ C_c^∞(U)` with values in `ℂ`: smooth, compactly supported, and `tsupport φ ⊆ U`. -/
def IsSmoothCompactSupportIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (φ : E → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Distributional pairing `⟨δ̂_Λ, φ⟩ := ∑_{λ ∈ Λ} φ̂(λ)` in `ℝ`, using Mathlib's normalization
`𝓕 φ ξ = ∫ x, exp(-2πi x ξ) φ(x) dx`. -/
noncomputable def deltaHatEval1D (Λ : Set ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∑' y : Λ, 𝓕 φ (y : ℝ)

/-- `δ̂_Λ = 0` on an open set `U ⊂ ℝ` in `𝒮'(ℝ)`. -/
def FourierVanishesOn1D (Λ : Set ℝ) (U : Set ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEval1D Λ φ = 0

/-- `δ̂_Λ|_U = c₀ δ_0` on an open set `U ⊂ ℝ` in `𝒮'(ℝ)`. -/
def FourierEqDiracOn1D (Λ : Set ℝ) (U : Set ℝ) (c₀ : ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn U φ → deltaHatEval1D Λ φ = (c₀ : ℂ) * φ 0

/-! ### Translational Tilings and Schwartz Tiles in `ℝ` -/

/-- `f + Λ` is a translational tiling of `ℝ` at level `w : ℂ`: `∑_{λ ∈ Λ} f(x - λ) = w` for
almost every `x ∈ ℝ` with absolute convergence almost everywhere. -/
def TilesAtLevel1D (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ),
    Summable (fun y : Λ => ‖f (x - (y : ℝ))‖) ∧
    (∑' y : Λ, f (x - (y : ℝ))) = w

/-- Strong everywhere tiling with absolute convergence at every `x ∈ ℝ`, uniform convergence on
compact subsets of `ℝ`, and global centered tail decay `sup_x ∑_{|λ - x| > T} |f(x - λ)| → 0`. -/
def TilesEverywhereWithTail1D (f : ℝ → ℂ) (Λ : Set ℝ) (w : ℂ) : Prop :=
  (∀ x : ℝ, Summable (fun y : Λ => ‖f (x - (y : ℝ))‖) ∧
    (∑' y : Λ, f (x - (y : ℝ))) = w) ∧
  (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ,
    (∑' y : {z : Λ // T < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖) < ε) ∧
  (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
    (∑' y : {z : Λ // R < |(z : ℝ)|}, ‖f (x - (y.1 : ℝ))‖) < ε)

/-- A nonzero real-valued even Schwartz function `f ∈ 𝒮(ℝ)`. -/
def IsRealEvenSchwartz1D (f : 𝓢(ℝ, ℂ)) : Prop :=
  (∃ x : ℝ, f x ≠ 0) ∧ (∀ x : ℝ, (f x).im = 0) ∧ (∀ x : ℝ, f (-x) = f x)

/-! ### Alias-Free Half-Windows and Symmetric Frequency Bands -/

/-- `[a, b]` lies in an alias-free half-window of order `m : ℕ`:
either `(I)` `m D⁺ < a < b < (m + 1/2) D⁻`, or `(II)` `(m + 1/2) D⁺ < a < b < (m + 1) D⁻`. -/
def InHalfWindow (m : ℕ) (Dmin Dmax a b : ℝ) : Prop :=
  ((m : ℝ) * Dmax < a ∧ a < b ∧ b < ((m : ℝ) + (1 : ℝ) / 2) * Dmin) ∨
  (((m : ℝ) + (1 : ℝ) / 2) * Dmax < a ∧ a < b ∧ b < ((m : ℝ) + 1) * Dmin)

/-- Symmetric closed frequency band `J = [-b, -a] ∪ [a, b]`. -/
def symBand (a b : ℝ) : Set ℝ :=
  Set.Icc (-b) (-a) ∪ Set.Icc a b

/-- Symmetric open frequency band `J° = (-b, -a) ∪ (a, b)`. -/
def symBandOpen (a b : ℝ) : Set ℝ :=
  Set.Ioo (-b) (-a) ∪ Set.Ioo a b

end KLLevelZero
end
