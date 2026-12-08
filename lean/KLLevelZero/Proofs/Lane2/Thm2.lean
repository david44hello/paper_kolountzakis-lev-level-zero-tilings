/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import KLLevelZero.Defs.ExternalInputs
public import KLLevelZero.Proofs.Lane2.Basic
public import KLLevelZero.Proofs.Lane2.Lem31
public import KLLevelZero.Proofs.Lane2.Lem32

/-!
# Proof of Theorem 2 (Sharp Spectral-Gap Lower Density Bound & Deterministic Lattice Rigidity)

- Part (1a): Unconditional sharp bound `b - a ≤ D⁻(Λ)` for relatively dense bounded-density `Λ`,
  proved via Lemma 3.2 block extraction + elementary partial-fraction sine-quotient `F̃` (zero
  Paley–Wiener!) + `K`-fold boxcar `ψ` + smooth bump `χ`.
- Part (1b): General bounded-density `Λ` given `KL21RelativeDensity` (`[KL21, Theorem 1.3]`).
- Part (1c): Unconditional sharpness on `s⁻¹ ℤ` (`D⁻ = s`, vanishing on `(m s, (m + 1) s)` via
  Poisson summation).
- Part (2): Unconditional deterministic zero-adjacent single-lattice rigidity (`a = 0`,
  `D⁻(Λ) = b` forces `Λ = x₀ + b⁻¹ ℤ`) via Lemma 3.1 + Fejér bump sequence + Poisson summation.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Part 1c: Sharpness on the Scaled Lattice `s⁻¹ ℤ` -/

/-- Exact counting bound for a translated lattice `Γ = {x₀ + n / s : n ∈ ℤ}` (`s > 0`):
every half-open interval `[x, x + R)` (`R ≥ 0`) contains between `s * R - 1` and `s * R + 1` points. -/
lemma lattice_Ico_ncard_bounds {s : ℝ} (hs : 0 < s) (x₀ x R : ℝ) (hR : 0 ≤ R) :
    let Γ : Set ℝ := Set.range (fun n : ℤ => x₀ + (n : ℝ) / s)
    (Γ ∩ Ico x (x + R)).Finite ∧
    s * R - 1 ≤ ((Γ ∩ Ico x (x + R)).ncard : ℝ) ∧
    ((Γ ∩ Ico x (x + R)).ncard : ℝ) ≤ s * R + 1 := by
  intro Γ
  have hinj : Function.Injective (fun n : ℤ => x₀ + (n : ℝ) / s) := fun m n hmn => by
    have h1 : (m : ℝ) / s = (n : ℝ) / s := add_left_cancel hmn
    have h2 : (m : ℝ) = (n : ℝ) := (div_left_inj' hs.ne').mp h1
    exact_mod_cast h2
  set a : ℤ := Int.ceil (s * (x - x₀))
  set b : ℤ := Int.ceil (s * (x + R - x₀))
  have hab : a ≤ b := Int.ceil_mono (by nlinarith)
  have hmem_iff : ∀ n : ℤ, x₀ + (n : ℝ) / s ∈ Ico x (x + R) ↔ n ∈ Finset.Ico a b := by
    intro n
    rw [mem_Ico, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : s * (x - x₀) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (show x - x₀ ≤ (n : ℝ) / s by linarith) hs.le
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      have h2' : (n : ℝ) < s * (x + R - x₀) := by
        have := mul_lt_mul_of_pos_left (show (n : ℝ) / s < x + R - x₀ by linarith) hs
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      exact ⟨Int.ceil_le.mpr h1', Int.lt_ceil.mpr h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : s * (x - x₀) ≤ (n : ℝ) := Int.ceil_le.mp h1
      have h2' : (n : ℝ) < s * (x + R - x₀) := Int.lt_ceil.mp h2
      constructor
      · have := (le_div_iff₀' hs).mpr h1'; linarith
      · have := (div_lt_iff₀' hs).mpr h2'; linarith
  have heq : Γ ∩ Ico x (x + R) = (fun n : ℤ => x₀ + (n : ℝ) / s) '' (Finset.Ico a b : Set ℤ) := by
    ext y
    constructor
    · rintro ⟨⟨n, rfl⟩, hy⟩
      exact ⟨n, (hmem_iff n).mp hy, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, rfl⟩, (hmem_iff n).mpr hn⟩
  rw [heq]
  refine ⟨(Finset.Ico a b).finite_toSet.image _, ?_⟩
  have hcard : (((fun n : ℤ => x₀ + (n : ℝ) / s) '' (Finset.Ico a b : Set ℤ)).ncard : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Ico]
    have hnn : 0 ≤ b - a := sub_nonneg.mpr hab
    have htoNat : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hnn
    have : ((b - a).toNat : ℝ) = ((b - a : ℤ) : ℝ) := by exact_mod_cast htoNat
    rw [this]; push_cast; ring
  rw [hcard]
  have ha1 : s * (x - x₀) ≤ (a : ℝ) := Int.le_ceil _
  have ha2 : (a : ℝ) < s * (x - x₀) + 1 := Int.ceil_lt_add_one _
  have hb1 : s * (x + R - x₀) ≤ (b : ℝ) := Int.le_ceil _
  have hb2 : (b : ℝ) < s * (x + R - x₀) + 1 := Int.ceil_lt_add_one _
  constructor <;> linarith

/-- Poisson summation on a translated lattice `Γ = {x₀ + n / s : n ∈ ℤ}` (`s > 0`):
for any `φ ∈ C_c^∞(ℝ)`, `deltaHatEval1D Γ φ = s * ∑' k : ℤ, exp(-2πi x₀ k s) * φ (k * s)`. -/
lemma deltaHatEval1D_lattice_eq {s : ℝ} (hs : 0 < s) (x₀ : ℝ)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    deltaHatEval1D (Set.range (fun n : ℤ => x₀ + (n : ℝ) / s)) φ =
      (s : ℂ) * ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * ((k : ℝ) * s : ℂ)) * φ ((k : ℝ) * s) := by
  have hinj : Function.Injective (fun n : ℤ => x₀ + (n : ℝ) / s) := fun m n hmn => by
    have h1 : (m : ℝ) / s = (n : ℝ) / s := add_left_cancel hmn
    have h2 : (m : ℝ) = (n : ℝ) := (div_left_inj' hs.ne').mp h1
    exact_mod_cast h2
  let ψ_fn : ℝ → ℂ := fun t => (s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * ((s * t : ℝ) : ℂ)) * φ (s * t)
  have hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ_fn := by
    refine (contDiff_const.mul (Complex.contDiff_exp.comp ?_)).mul
      (hdiff.comp (contDiff_const.mul contDiff_id))
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have hψ_supp : HasCompactSupport ψ_fn :=
    (hsupp.comp_homeomorph (Homeomorph.mulLeft₀ s hs.ne')).mul_left
  let ψS : 𝓢(ℝ, ℂ) := hψ_supp.toSchwartzMap hψ_diff
  have hFψ : ∀ n : ℤ, 𝓕 (ψS : ℝ → ℂ) (n : ℝ) = 𝓕 φ (x₀ + (n : ℝ) / s) := by
    intro n
    rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
    have hsub := Measure.integral_comp_mul_left
      (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x₀ + (n : ℝ) / s : ℝ) : ℂ)) * φ ξ) s
    have heq : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) * ψS t) =
        fun t : ℝ => (s : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ) * ((x₀ + (n : ℝ) / s : ℝ) : ℂ)) * φ (s * t)) := by
      ext t
      have hψt : ψS t = ψ_fn t := rfl
      rw [hψt]; dsimp [ψ_fn]
      calc Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) *
            ((s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * ((s * t : ℝ) : ℂ)) * φ (s * t))
          = (s : ℂ) * ((Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * ((s * t : ℝ) : ℂ))) * φ (s * t)) := by ring
        _ = (s : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * ((s * t : ℝ) : ℂ) * ((x₀ + (n : ℝ) / s : ℝ) : ℂ)) * φ (s * t)) := by
            rw [← Complex.exp_add]; congr 3; push_cast; field_simp [hs.ne']; ring
    rw [heq, integral_const_mul, hsub, abs_of_pos (inv_pos.mpr hs), Complex.real_smul, ← mul_assoc]
    have hsc : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]
    rw [hsc, one_mul]
  have hPois0 := SchwartzMap.tsum_eq_tsum_fourier ψS 0
  have hPois : (∑' n : ℤ, ψS (n : ℝ)) = ∑' n : ℤ, 𝓕 (ψS : ℝ → ℂ) (n : ℝ) := by
    simpa [zero_add, SchwartzMap.fourier_coe] using hPois0
  let e : ℤ ≃ Set.range (fun n : ℤ => x₀ + (n : ℝ) / s) := Equiv.ofInjective _ hinj
  unfold deltaHatEval1D
  rw [← e.tsum_eq]
  have hLHS : (∑' n : ℤ, 𝓕 φ (e n : ℝ)) = ∑' n : ℤ, 𝓕 (ψS : ℝ → ℂ) (n : ℝ) := by
    congr 1; ext n; exact (hFψ n).symm
  rw [hLHS, ← hPois, ← tsum_mul_left]
  congr 1; ext k
  have hk : ψS (k : ℝ) = ψ_fn (k : ℝ) := rfl
  rw [hk]; dsimp [ψ_fn]
  have hcomm : s * (k : ℝ) = (k : ℝ) * s := mul_comm s (k : ℝ)
  rw [hcomm]; push_cast; ring

/-- **Theorem 2 (Part 1c — Sharpness on `s⁻¹ ℤ`).** -/
theorem thm_2_part1c_sharpness (s : ℝ) (hs : 0 < s) :
    let Γ : Set ℝ := Set.range (fun n : ℤ => (n : ℝ) / s)
    BoundedDensity1D Γ ∧
    lowerBeurlingDensity1D Γ = s ∧
    ∀ m : ℤ, FourierVanishesOn1D Γ (Set.Ioo ((m : ℝ) * s) (((m : ℝ) + 1) * s)) := by
  intro Γ
  have hΓ_eq : Γ = Set.range (fun n : ℤ => 0 + (n : ℝ) / s) := by
    ext y; simp [Γ]
  have hBD : BoundedDensity1D Γ := by
    refine ⟨Nat.ceil s + 1, fun x => ?_⟩
    have hb := lattice_Ico_ncard_bounds hs 0 x 1 zero_le_one
    rw [← hΓ_eq] at hb
    refine ⟨hb.1, ?_⟩
    have h1 : ((Γ ∩ Ico x (x + 1)).ncard : ℝ) ≤ (Nat.ceil s + 1 : ℕ) := by
      have : s * 1 + 1 ≤ (Nat.ceil s : ℝ) + 1 := by linarith [Nat.le_ceil s]
      push_cast; linarith [hb.2.2]
    exact_mod_cast h1
  have hUnif : HasUniformDensity1D Γ s := by
    intro ε hε
    refine ⟨max 1 (2 / ε), by positivity, fun R hR x => ?_⟩
    have hRpos : 0 < R := by linarith [le_max_left 1 (2 / ε)]
    have hb := lattice_Ico_ncard_bounds hs 0 x R hRpos.le
    rw [← hΓ_eq] at hb
    have hdiff : |((Γ ∩ Ico x (x + R)).ncard : ℝ) - s * R| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    have hdiv : |((Γ ∩ Ico x (x + R)).ncard : ℝ) / R - s| =
        |((Γ ∩ Ico x (x + R)).ncard : ℝ) - s * R| / R := by
      have heq' : ((Γ ∩ Ico x (x + R)).ncard : ℝ) / R - s =
          (((Γ ∩ Ico x (x + R)).ncard : ℝ) - s * R) / R := by
        rw [sub_div, mul_div_cancel_right₀ _ hRpos.ne']
      rw [heq', abs_div, abs_of_pos hRpos]
    rw [hdiv, div_lt_iff₀ hRpos]
    have hR2 : 2 / ε ≤ R := (le_max_right _ _).trans hR
    have : 2 ≤ R * ε := by have := (div_le_iff₀ hε).mp hR2; linarith
    linarith
  refine ⟨hBD, (hasUniformDensity1D_lower_and_upper_eq hUnif).1, fun m φ hφ => ?_⟩
  rw [hΓ_eq, deltaHatEval1D_lattice_eq hs 0 hφ.1 hφ.2.1]
  have hzero : ∀ k : ℤ, φ ((k : ℝ) * s) = 0 := by
    intro k
    have hnot : (k : ℝ) * s ∉ Ioo ((m : ℝ) * s) (((m : ℝ) + 1) * s) := by
      rintro ⟨h1, h2⟩
      have h1' : (m : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right h1 hs.le
      have h2' : (k : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hs.le
      have hm1 : m < k := by exact_mod_cast h1'
      have hm2 : k < m + 1 := by exact_mod_cast h2'
      omega
    exact image_eq_zero_of_notMem_tsupport (fun h => hnot (hφ.2.2 h))
  simp [hzero]

/-! ### Part 2: Deterministic Zero-Adjacent Single-Lattice Rigidity -/

/-- Hermitian symmetry of `deltaHatEval1D`: vanishing on `(0, b)` implies vanishing on `(-b, b) \ {0}`. -/
lemma fourierVanishesOn1D_sym_punctured {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {b : ℝ} (hb : 0 < b) (hV : FourierVanishesOn1D Λ (Ioo 0 b)) :
    FourierVanishesOn1D Λ (Ioo (-b) b \ {(0 : ℝ)}) := by
  have hV_neg : FourierVanishesOn1D Λ (Ioo (-b) 0) := by
    intro φ hφ
    let ψ : ℝ → ℂ := fun ξ => starRingEnd ℂ (φ (-ξ))
    have hψ : IsSmoothCompactSupportIn (Ioo 0 b) ψ := by
      refine ⟨Complex.conjCLE.contDiff.comp (hφ.1.comp contDiff_neg), ?_, ?_⟩
      · have h1 : HasCompactSupport (fun ξ => φ (-ξ)) := hφ.2.1.comp_homeomorph (Homeomorph.neg ℝ)
        exact h1.comp_left (map_zero _)
      · intro ξ hξ
        have h1 : -ξ ∈ tsupport φ := by
          have hsub1 := tsupport_comp_subset (g := (starRingEnd ℂ : ℂ → ℂ)) (map_zero _) (fun t => φ (-t)) hξ
          exact tsupport_comp_subset_preimage φ continuous_neg hsub1
        have h2 := hφ.2.2 h1
        exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hF : ∀ y : ℝ, 𝓕 ψ y = starRingEnd ℂ (𝓕 φ y) := fun y => by
      rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_conj]
      have h1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * ψ ξ) =
          fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ)) * φ (-ξ)) := by
        ext ξ
        dsimp [ψ]
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [h1]
      simpa using Measure.integral_comp_mul_left
        (fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * φ ξ)) (-1)
    have h0 := hV ψ hψ
    unfold deltaHatEval1D at h0 ⊢
    simp_rw [hF] at h0
    have hconj_tsum : (∑' y : Λ, starRingEnd ℂ (𝓕 φ (y : ℝ))) = starRingEnd ℂ (∑' y : Λ, 𝓕 φ (y : ℝ)) :=
      (Complex.conjCLE.map_tsum (f := fun y : Λ => 𝓕 φ (y : ℝ))).symm
    rw [hconj_tsum] at h0
    exact (map_eq_zero (starRingEnd ℂ)).mp h0
  intro φ hφ
  have hnot0 : (0 : ℝ) ∉ tsupport φ := fun h => (hφ.2.2 h).2 rfl
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hopen 0 hnot0
  have hzero_near : ∀ ξ : ℝ, |ξ| < r → φ ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport (hr_ball (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hξ))
  let φPos : ℝ → ℂ := fun ξ => if 0 < ξ then φ ξ else 0
  let φNeg : ℝ → ℂ := fun ξ => if ξ < 0 then φ ξ else 0
  have hφPos : IsSmoothCompactSupportIn (Ioo 0 b) φPos := by
    refine ⟨?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : 0 < ξ
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hξ)] with t ht; simp [φPos, mem_Ioi.mp ht])
      · by_cases hξ0 : ξ < 0
        · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (by filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hξ0)] with t ht; simp [φPos, not_lt.mpr (mem_Iio.mp ht).le])
        · have h0eq : ξ = 0 := le_antisymm (not_lt.mp hξ) (not_lt.mp hξ0)
          subst h0eq
          exact contDiffAt_const.congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
                dsimp [φPos]; split_ifs
                · exact hzero_near t (abs_lt.mpr ht)
                · rfl)
    · refine HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact ?_
      intro ξ hξ; apply subset_tsupport φ; intro h0; exact hξ (by simp [φPos, h0])
    · intro ξ hξ
      have hsub : tsupport φPos ⊆ tsupport φ :=
        closure_minimal (fun t ht => subset_tsupport φ (fun h0 => ht (by simp [φPos, h0]))) (isClosed_tsupport φ)
      have hmem := hφ.2.2 (hsub hξ)
      refine ⟨?_, hmem.1.2⟩
      by_contra hle; push Not at hle
      have hlt : ξ < 0 := lt_of_le_of_ne hle hmem.2
      have hev : φPos =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)] with t ht; simp [φPos, not_lt.mpr (mem_Iio.mp ht).le]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hξ
  have hφNeg : IsSmoothCompactSupportIn (Ioo (-b) 0) φNeg := by
    refine ⟨?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : ξ < 0
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hξ)] with t ht; simp [φNeg, mem_Iio.mp ht])
      · by_cases hξ0 : 0 < ξ
        · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (by filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hξ0)] with t ht; simp [φNeg, not_lt.mpr (mem_Ioi.mp ht).le])
        · have h0eq : ξ = 0 := le_antisymm (not_lt.mp hξ0) (not_lt.mp hξ)
          subst h0eq
          exact contDiffAt_const.congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
                dsimp [φNeg]; split_ifs
                · exact hzero_near t (abs_lt.mpr ht)
                · rfl)
    · refine HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact ?_
      intro ξ hξ; apply subset_tsupport φ; intro h0; exact hξ (by simp [φNeg, h0])
    · intro ξ hξ
      have hsub : tsupport φNeg ⊆ tsupport φ :=
        closure_minimal (fun t ht => subset_tsupport φ (fun h0 => ht (by simp [φNeg, h0]))) (isClosed_tsupport φ)
      have hmem := hφ.2.2 (hsub hξ)
      refine ⟨hmem.1.1, ?_⟩
      by_contra hge; push Not at hge
      have hgt : 0 < ξ := lt_of_le_of_ne hge (Ne.symm hmem.2)
      have hev : φNeg =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht; simp [φNeg, not_lt.mpr (mem_Ioi.mp ht).le]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hξ
  have hadd_eq : φ = fun ξ => φPos ξ + φNeg ξ := by
    ext ξ
    by_cases h1 : 0 < ξ
    · simp [φPos, φNeg, h1, not_lt.mpr h1.le]
    · by_cases h2 : ξ < 0
      · simp [φPos, φNeg, h1, h2]
      · have h0 : ξ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        subst h0
        simp [φPos, φNeg, hzero_near 0 (by simpa using hr)]
  have hposU : IsSmoothCompactSupportIn (Ioo (-b) b) φPos :=
    ⟨hφPos.1, hφPos.2.1, hφPos.2.2.trans (fun ξ h => ⟨by linarith [h.1], h.2⟩)⟩
  have hnegU : IsSmoothCompactSupportIn (Ioo (-b) b) φNeg :=
    ⟨hφNeg.1, hφNeg.2.1, hφNeg.2.2.trans (fun ξ h => ⟨h.1, by linarith [h.2]⟩)⟩
  rw [hadd_eq, deltaHatEval1D_add hBD hposU hnegU, hV φPos hφPos, hV_neg φNeg hφNeg, add_zero]

/-- Explicit Fourier integral of the boxcar `1_{[-b/2, b/2]}` at `t ≠ 0`:
`∫ ξ in Icc (-b/2) (b/2), exp(-2πi ξ t) = (sin(π b t) / (π t) : ℂ)`. -/
lemma fourier_boxcar_eq {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : t ≠ 0) :
    (∫ ξ in Icc (-(b / 2)) (b / 2), Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ((Real.sin (Real.pi * b * t) / (Real.pi * t) : ℝ) : ℂ) := by
  have hEq : (∫ ξ in Icc (-(b / 2)) (b / 2), Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ∫ ξ in (-(b / 2))..(b / 2), Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [hEq]
  set c : ℂ := -2 * Real.pi * Complex.I * (t : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
  have hderiv : ∀ ξ : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
      (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c
    have h2 := (h1.cexp).div_const c
    have hsimp : Complex.exp (c * (ξ : ℂ)) * c / c =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) := by
      rw [mul_div_cancel_right₀ _ hc_ne]; congr 1; dsimp [c]; ring
    rwa [hsimp] at h2
  have hcont : Continuous (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hderiv ξ) (hcont.intervalIntegrable _ _)]
  have h1 : c * ((b / 2 : ℝ) : ℂ) = -((Real.pi * b * t : ℝ) : ℂ) * Complex.I := by
    dsimp [c]; push_cast; ring
  have h2 : c * ((-(b / 2) : ℝ) : ℂ) = ((Real.pi * b * t : ℝ) : ℂ) * Complex.I := by
    dsimp [c]; push_cast; ring
  rw [h1, h2]
  rw [Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  dsimp [c]
  push_cast
  field_simp [hpi_ne, ht_ne, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

/-- **Theorem 2 (Part 2 — Deterministic Zero-Adjacent Single-Lattice Rigidity).** -/
theorem thm_2_part2_rigidity
    (Λ : Set ℝ) (hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (b : ℝ) (hb : 0 < b) (hV : FourierVanishesOn1D Λ (Set.Ioo 0 b))
    (hLow : lowerBeurlingDensity1D Λ = b)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Λ) :
    Λ = Set.range (fun n : ℤ => x₀ + (n : ℝ) / b) := by
  have hIso := fourierVanishesOn1D_sym_punctured hBD hb hV
  obtain ⟨c₀, _, hDirac, hUnif, _, _⟩ := lem_3_1_isolated_origin_proof Λ hNe hBD b hb hIso
  have hc₀_eq : c₀ = b := by
    have h1 := (hasUniformDensity1D_lower_and_upper_eq hUnif).1
    linarith
  rw [hc₀_eq] at hDirac hUnif
  -- Step 1: Λ ⊆ Γ := range (fun n : ℤ => x₀ + n / b) via ContDiffBump Fejér approximation
  set Γ : Set ℝ := Set.range (fun n : ℤ => x₀ + (n : ℝ) / b)
  have hsub : Λ ⊆ Γ := by
    intro y hyΛ
    by_cases hyx : y = x₀
    · subst hyx; exact ⟨0, by simp⟩
    have hne : x₀ - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
    -- Construct sequence of smooth even bumps b_n ∈ C_c^∞((-b/2, b/2)) converging to 1_{[-b/2, b/2]}
    let bump : ℕ → ContDiffBump (0 : ℝ) := fun n =>
      ⟨b / 2 - b / (2 * ((n : ℝ) + 3)), b / 2 - b / (4 * ((n : ℝ) + 3)),
        by
          have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h1 : b / (2 * ((n : ℝ) + 3)) ≤ b / 6 :=
            div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
          linarith,
        by
          have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          have h1 : b / (4 * ((n : ℝ) + 3)) < b / (2 * ((n : ℝ) + 3)) :=
            div_lt_div_of_pos_left hb (by positivity) (by linarith)
          linarith⟩
    -- For each n, h_n = (𝓕 b_n)^2 ≥ 0 satisfies 0 ≤ (𝓕 b_n (x₀ - y))^2 ≤ b^2 - (b - b/(n+3))^2
    have hbound_n : ∀ n : ℕ,
        ‖𝓕 (fun ξ : ℝ => ((bump n ξ : ℝ) : ℂ)) (x₀ - y)‖ ^ 2 ≤
          b ^ 2 - (b - b / ((n : ℝ) + 3)) ^ 2 := by
      intro n
      let bn : ℝ → ℝ := fun ξ => bump n ξ
      let bnC : ℝ → ℂ := fun ξ => (bn ξ : ℂ)
      have hbn_diff : ContDiff ℝ (⊤ : ℕ∞) bnC := Complex.ofRealCLM.contDiff.comp (bump n).contDiff
      have hbn_supp : HasCompactSupport bnC := (bump n).hasCompactSupport.comp_left Complex.ofReal_zero
      let bnS : 𝓢(ℝ, ℂ) := hbn_supp.toSchwartzMap hbn_diff
      let gnS : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bnS bnS
      let hnS : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ gnS
      have hbn_even : ∀ ξ : ℝ, bn (-ξ) = bn ξ := fun ξ => by simpa [bn] using (bump n).sub ξ
      have hbn_zero_out : ∀ ξ : ℝ, (bump n).rOut ≤ |ξ| → bn ξ = 0 := by
        intro ξ hξ
        have hnot : ξ ∉ Metric.ball (0 : ℝ) (bump n).rOut := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hξ
        have hnot_s : ξ ∉ Function.support (bump n) := by rwa [(bump n).support_eq]
        exact Function.notMem_support.mp hnot_s
      have hgn_zero_out : ∀ ξ : ℝ, 2 * (bump n).rOut ≤ |ξ| → gnS ξ = 0 := by
        intro ξ hξ
        have h1 : gnS ξ = ∫ t : ℝ, bnC t * bnC (ξ - t) := by rw [SchwartzMap.convolution_apply]; rfl
        rw [h1]
        have hpt : ∀ t : ℝ, bnC t * bnC (ξ - t) = 0 := by
          intro t
          by_cases ht : (bump n).rOut ≤ |t|
          · simp [bnC, hbn_zero_out t ht]
          · push Not at ht
            have hsub' : (bump n).rOut ≤ |ξ - t| := by
              have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
              linarith
            simp [bnC, hbn_zero_out (ξ - t) hsub']
        simp [hpt]
      have hrOut_lt : 2 * (bump n).rOut < b := by
        have : (bump n).rOut = b / 2 - b / (4 * ((n : ℝ) + 3)) := rfl
        rw [this]; have : 0 < b / (4 * ((n : ℝ) + 3)) := by positivity
        linarith
      have hgn_tsupp : tsupport (gnS : ℝ → ℂ) ⊆ Ioo (-b) b := by
        have hsub' : tsupport (gnS : ℝ → ℂ) ⊆ Icc (-(2 * (bump n).rOut)) (2 * (bump n).rOut) :=
          closure_minimal (fun ξ hξ => by
            by_contra hnot
            have hge : 2 * (bump n).rOut ≤ |ξ| := by
              by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
            exact hξ (hgn_zero_out ξ hge)) isClosed_Icc
        exact hsub'.trans (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      have hgn_supp : HasCompactSupport (gnS : ℝ → ℂ) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          (subset_tsupport (gnS : ℝ → ℂ) |>.trans (closure_minimal (fun ξ hξ => by
            by_contra hnot
            have hge : 2 * (bump n).rOut ≤ |ξ| := by
              by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
            exact hξ (hgn_zero_out ξ hge)) isClosed_Icc))
      -- 𝓕 bnS is real and even, so hnS t = (𝓕 bnS t)^2 = ((𝓕 bnS t).re)^2 ≥ 0
      have hFbn_real_even : ∀ t : ℝ, (𝓕 (bnS : ℝ → ℂ) t).im = 0 ∧ 𝓕 (bnS : ℝ → ℂ) (-t) = 𝓕 (bnS : ℝ → ℂ) t := by
        intro t
        have hconj : starRingEnd ℂ (𝓕 (bnS : ℝ → ℂ) t) = 𝓕 (bnS : ℝ → ℂ) t := by
          rw [fourier_eq_integral_cexp, ← integral_conj]
          have h1 : (fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * bnS ξ)) =
              fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) * bnS (-ξ) := by
            ext ξ
            have hev : bnS (-ξ) = (bn ξ : ℂ) := by show bnC (-ξ) = (bn ξ : ℂ); simp [bnC, hbn_even ξ]
            have hval : bnS ξ = (bn ξ : ℂ) := rfl
            rw [hev, hval, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            congr 2; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          rw [h1]
          simpa using Measure.integral_comp_mul_left
            (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * bnS ξ) (-1)
        have heven : 𝓕 (bnS : ℝ → ℂ) (-t) = 𝓕 (bnS : ℝ → ℂ) t := by
          rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
          have h1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) * bnS ξ) =
              fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) * bnS (-ξ) := by
            ext ξ
            have hev : bnS (-ξ) = bnS ξ := by show bnC (-ξ) = bnC ξ; simp [bnC, hbn_even ξ]
            rw [hev]; congr 2; push_cast; ring
          rw [h1]
          simpa using Measure.integral_comp_mul_left
            (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * bnS ξ) (-1)
        exact ⟨Complex.conj_eq_iff_im.mp hconj, heven⟩
      have hhn_eq : ∀ t : ℝ, hnS t = ((‖𝓕 (bnS : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
        intro t
        have h1 : hnS t = 𝓕 (bnS : ℝ → ℂ) t * 𝓕 (bnS : ℝ → ℂ) t := by
          have hconv_eq : (gnS : ℝ → ℂ) =
              MeasureTheory.convolution (bnS : ℝ → ℂ) (bnS : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume := by
            ext ξ; exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) bnS bnS ξ
          have hhnf : hnS t = 𝓕 (gnS : ℝ → ℂ) t := rfl
          rw [hhnf, hconv_eq]
          exact Real.fourier_mul_convolution_eq bnS.integrable bnS.integrable t
        rw [h1]
        have him := (hFbn_real_even t).1
        have hre : 𝓕 (bnS : ℝ → ℂ) t = ((𝓕 (bnS : ℝ → ℂ) t).re : ℂ) :=
          (Complex.ext rfl (by simp [him]))
        rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        push_cast; ring
      -- Test φ_n(ξ) := gnS ξ * exp(2πi x₀ ξ) ∈ C_c^∞((-b, b)) against δ̂_Λ = b δ_0!
      let φn : ℝ → ℂ := fun ξ => gnS ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))
      have hφn : IsSmoothCompactSupportIn (Ioo (-b) b) φn :=
        ⟨gnS.smooth'.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
          hgn_supp.mul_right, Subset.trans (tsupport_mul_subset_left (f := (gnS : ℝ → ℂ)) (g := _)) hgn_tsupp⟩
      have hFφn : ∀ z : ℝ, 𝓕 φn z = hnS (x₀ - z) := fun z => by
        have heven_hn : hnS (x₀ - z) = hnS (z - x₀) := by
          rw [hhn_eq (x₀ - z), hhn_eq (z - x₀), ← neg_sub z x₀, (hFbn_real_even (z - x₀)).2]
        rw [heven_hn]
        have hhn_f : hnS (z - x₀) = 𝓕 (gnS : ℝ → ℂ) (z - x₀) := rfl
        rw [hhn_f, fourier_eq_integral_cexp, fourier_eq_integral_cexp]
        congr 1; ext ξ; dsimp [φn]
        calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ)) *
              (gnS ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ)))
            = (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))) * gnS ξ := by ring
          _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((z - x₀ : ℝ) : ℂ)) * gnS ξ := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have heval := hDirac φn hφn
      unfold deltaHatEval1D at heval
      simp_rw [hFφn, hhn_eq] at heval
      have hsum_nn : Summable (fun z : Λ => ‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2) := by
        have hsC := summable_fourier_of_smoothCompact hBD hφn
        have hre := Complex.reCLM.summable hsC
        refine hre.congr (fun z => ?_)
        change (𝓕 φn (z : ℝ)).re = _
        rw [hFφn (z : ℝ), hhn_eq, Complex.ofReal_re]
      have heval_re : (∑' z : Λ, ‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2) = b * (gnS 0).re := by
        have hre := congrArg Complex.re heval
        have hφ0 : φn 0 = gnS 0 := by simp [φn]
        rw [hφ0] at hre
        have hsum_nnC : Summable (fun z : Λ => ((‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.summable hsum_nn
        have hsum_eq : (∑' z : Λ, ((‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2 : ℝ) : ℂ)).re =
            ∑' z : Λ, ‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2 := by
          rw [Complex.re_tsum hsum_nnC]
          simp only [Complex.ofReal_re]
        rw [hsum_eq] at hre
        simpa [Complex.mul_re] using hre
      -- Extract the two distinct terms z = x₀ and z = y from the nonnegative tsum!
      have htwo_le : ‖𝓕 (bnS : ℝ → ℂ) (x₀ - x₀)‖ ^ 2 + ‖𝓕 (bnS : ℝ → ℂ) (x₀ - y)‖ ^ 2 ≤
          ∑' z : Λ, ‖𝓕 (bnS : ℝ → ℂ) (x₀ - (z : ℝ))‖ ^ 2 := by
        let p₁ : Λ := ⟨x₀, hx₀⟩
        let p₂ : Λ := ⟨y, hyΛ⟩
        have hp_ne : p₁ ≠ p₂ := fun h => hyx (congrArg Subtype.val h).symm
        have hsum_pair := hsum_nn.sum_le_tsum ({p₁, p₂} : Finset Λ) (fun _ _ => sq_nonneg _)
        rw [Finset.sum_pair hp_ne] at hsum_pair
        exact hsum_pair
      -- Bound (gnS 0).re = ∫ bn^2 ≤ b and ‖𝓕 bnS 0‖ = ∫ bn ≥ b - b / (n + 3)
      have hgn0_le : (gnS 0).re ≤ b := by
        have h1 : gnS 0 = ∫ t : ℝ, (((bn t) ^ 2 : ℝ) : ℂ) := by
          have := SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) bnS bnS 0
          change gnS 0 = ∫ t : ℝ, bnC t * bnC (0 - t) at this
          rw [this]; congr 1; ext t
          simp only [bnC, zero_sub, hbn_even t]; push_cast; ring
        have hint_bn2 : Integrable (fun t : ℝ => (bn t) ^ 2) volume := by
          have hs : HasCompactSupport (fun t : ℝ => (bn t) ^ 2) :=
            HasCompactSupport.of_support_subset_isCompact (bump n).hasCompactSupport.isCompact
              (fun t ht => subset_tsupport (bump n) (fun h0 => ht (by simp [bn, h0])))
          exact ((bump n).continuous.pow 2).integrable_of_hasCompactSupport hs
        have h1re : (gnS 0).re = ∫ t : ℝ, (bn t) ^ 2 := by
          have hcomm := Complex.ofRealCLM.integral_comp_comm hint_bn2
          rw [h1]
          change (∫ t : ℝ, Complex.ofRealCLM ((bn t) ^ 2)).re = _
          rw [hcomm, Complex.ofRealCLM_apply, Complex.ofReal_re]
        rw [h1re]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(b / 2)) (b / 2)) (fun t ht => by
          have hge : (bump n).rOut ≤ |t| := by
            have : b / 2 < |t| := by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
            linarith
          simp [hbn_zero_out t hge])]
        have hle1 : ∀ t ∈ Icc (-(b / 2)) (b / 2), (bn t) ^ 2 ≤ 1 := fun t _ => by
          have h0 : 0 ≤ bn t := (bump n).nonneg
          have h1' : bn t ≤ 1 := (bump n).le_one
          nlinarith
        calc (∫ t in Icc (-(b / 2)) (b / 2), (bn t) ^ 2)
            ≤ ∫ _ in Icc (-(b / 2)) (b / 2), (1 : ℝ) :=
              setIntegral_mono_on ((bump n).continuous.pow 2).integrableOn_Icc
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hle1
          _ = b := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]; ring
      have hF0_ge : b - b / ((n : ℝ) + 3) ≤ ‖𝓕 (bnS : ℝ → ℂ) (x₀ - x₀)‖ := by
        rw [sub_self, fourier_eq_integral_cexp]
        have heq : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * bnS ξ) =
            fun ξ : ℝ => Complex.ofRealCLM (bn ξ) := by ext ξ; simp [bnS, bnC, Complex.ofRealCLM_apply]
        rw [heq, Complex.ofRealCLM.integral_comp_comm (bump n).integrable, Complex.ofRealCLM_apply,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg (fun _ => (bump n).nonneg))]
        set rIn := (bump n).rIn
        have hrIn_pos : 0 < rIn := (bump n).rIn_pos
        have h2rIn : 2 * rIn = b - b / ((n : ℝ) + 3) := by
          have : rIn = b / 2 - b / (2 * ((n : ℝ) + 3)) := rfl
          have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
          rw [this]; field_simp [hn3]
        rw [← h2rIn]
        calc 2 * rIn
            = ∫ _ in Icc (-rIn) rIn, (1 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]; ring
          _ ≤ ∫ ξ in Icc (-rIn) rIn, bn ξ :=
              setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
                (bump n).continuous.integrableOn_Icc measurableSet_Icc (fun ξ hξ => by
                  have h1 := (bump n).one_of_mem_closedBall (by
                    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using abs_le.mpr hξ)
                  exact h1.ge)
          _ ≤ ∫ ξ : ℝ, bn ξ :=
              setIntegral_le_integral (bump n).integrable (Eventually.of_forall fun _ => (bump n).nonneg)
      have hF0_sq : (b - b / ((n : ℝ) + 3)) ^ 2 ≤ ‖𝓕 (bnS : ℝ → ℂ) (x₀ - x₀)‖ ^ 2 :=
        pow_le_pow_left₀ (by
          have : b / ((n : ℝ) + 3) ≤ b / 3 :=
            div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith) hF0_ge 2
      have hbnS_eq : 𝓕 (bnS : ℝ → ℂ) (x₀ - y) = 𝓕 (fun ξ : ℝ => ((bump n ξ : ℝ) : ℂ)) (x₀ - y) := rfl
      rw [← hbnS_eq]
      nlinarith
    -- Pass to the limit n → ∞ via DCT: 𝓕 b_n (x₀ - y) → sin(π b (x₀ - y)) / (π (x₀ - y))
    have hlim_F : Tendsto (fun n : ℕ => 𝓕 (fun ξ : ℝ => ((bump n ξ : ℝ) : ℂ)) (x₀ - y))
        atTop (nhds ((Real.sin (Real.pi * b * (x₀ - y)) / (Real.pi * (x₀ - y)) : ℝ) : ℂ)) := by
      rw [← fourier_boxcar_eq hb hne]
      rw [← integral_indicator measurableSet_Icc]
      simp_rw [fourier_eq_integral_cexp]
      refine tendsto_integral_of_dominated_convergence
        (fun ξ : ℝ => (Icc (-(b / 2)) (b / 2)).indicator (fun _ => (1 : ℝ)) ξ) ?_ ?_ ?_ ?_
      · intro n
        exact (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (bump n).continuous).aestronglyMeasurable
      · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      · intro n
        refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul]
        have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) * ((x₀ - y : ℝ) : ℂ) =
            ((-2 * Real.pi * ξ * (x₀ - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (bump n).nonneg]
        by_cases hξ : ξ ∈ Icc (-(b / 2)) (b / 2)
        · rw [Set.indicator_of_mem hξ]; exact (bump n).le_one
        · rw [Set.indicator_of_notMem hξ]
          have hgt : b / 2 < |ξ| := by by_contra hle; push Not at hle; exact hξ (abs_le.mp hle)
          have hge : (bump n).rOut ≤ |ξ| := by
            have : (bump n).rOut = b / 2 - b / (4 * ((n : ℝ) + 3)) := rfl
            have : 0 < b / (4 * ((n : ℝ) + 3)) := by positivity
            linarith
          have hnot : ξ ∉ Function.support (bump n) := by
            rw [(bump n).support_eq]; simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hge
          rw [Function.notMem_support.mp hnot]
      · -- Pointwise a.e. convergence (everywhere except the two endpoints ±b/2!)
        have hae_ne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ -(b / 2) ∧ ξ ≠ b / 2 := by
          have h1 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ -(b / 2) :=
            ae_iff.mpr (by
              have hset : {ξ : ℝ | ¬ ξ ≠ -(b / 2)} = {-(b / 2)} := by ext x; simp
              rw [hset]; exact measure_singleton _)
          have h2 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ b / 2 :=
            ae_iff.mpr (by
              have hset : {ξ : ℝ | ¬ ξ ≠ b / 2} = {b / 2} := by ext x; simp
              rw [hset]; exact measure_singleton _)
          exact h1.and h2
        filter_upwards [hae_ne] with ξ ⟨hξ1, hξ2⟩
        by_cases hξ : ξ ∈ Icc (-(b / 2)) (b / 2)
        · have hlt : |ξ| < b / 2 := abs_lt.mpr
            ⟨lt_of_le_of_ne hξ.1 (Ne.symm hξ1), lt_of_le_of_ne hξ.2 hξ2⟩
          rw [Set.indicator_of_mem hξ]
          refine tendsto_const_nhds.congr' ?_
          have hgap : 0 < b / 2 - |ξ| := sub_pos.mpr hlt
          filter_upwards [eventually_ge_atTop (Nat.ceil (b / (2 * (b / 2 - |ξ|))))] with n hn
          have hle_rIn : |ξ| ≤ (bump n).rIn := by
            have h1 : b / (2 * (b / 2 - |ξ|)) ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
            have h2 : b / (2 * ((n : ℝ) + 3)) ≤ b / 2 - |ξ| := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_le_iff₀ (by positivity)).mp h1
              linarith
            have : (bump n).rIn = b / 2 - b / (2 * ((n : ℝ) + 3)) := rfl
            linarith
          have h1 := (bump n).one_of_mem_closedBall (by
            simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hle_rIn)
          simp [h1]
        · rw [Set.indicator_of_notMem hξ]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
          have hgt : b / 2 < |ξ| := by by_contra hle; push Not at hle; exact hξ (abs_le.mp hle)
          have hge : (bump n).rOut ≤ |ξ| := by
            have : (bump n).rOut = b / 2 - b / (4 * ((n : ℝ) + 3)) := rfl
            have : 0 < b / (4 * ((n : ℝ) + 3)) := by positivity
            linarith
          have hnot : ξ ∉ Function.support (bump n) := by
            rw [(bump n).support_eq]; simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hge
          simp [Function.notMem_support.mp hnot]
    have hlim_norm : Tendsto (fun n : ℕ => ‖𝓕 (fun ξ : ℝ => ((bump n ξ : ℝ) : ℂ)) (x₀ - y)‖ ^ 2)
        atTop (nhds ((Real.sin (Real.pi * b * (x₀ - y)) / (Real.pi * (x₀ - y))) ^ 2)) := by
      have h1 := (hlim_F.norm).pow 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
      exact h1
    have hlim_rhs : Tendsto (fun n : ℕ => b ^ 2 - (b - b / ((n : ℝ) + 3)) ^ 2) atTop (nhds 0) := by
      have hdiv : Tendsto (fun n : ℕ => b / ((n : ℝ) + 3)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
      have h1 := (tendsto_const_nhds (x := b ^ 2)).sub (((tendsto_const_nhds (x := b)).sub hdiv).pow 2)
      simpa using h1
    have hle0 : (Real.sin (Real.pi * b * (x₀ - y)) / (Real.pi * (x₀ - y))) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_norm hlim_rhs (Eventually.of_forall hbound_n)
    have hsin0 : Real.sin (Real.pi * b * (x₀ - y)) = 0 := by
      have hdiv0 : Real.sin (Real.pi * b * (x₀ - y)) / (Real.pi * (x₀ - y)) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_ne_zero Real.pi_ne_zero hne)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨k, hk⟩ := hsin0
    refine ⟨-k, ?_⟩
    have h1 : b * (x₀ - y) = (k : ℝ) := by
      have : (k : ℝ) * Real.pi = (b * (x₀ - y)) * Real.pi := by linarith
      exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
    push_cast; rw [neg_div]
    have h2 : x₀ - y = (k : ℝ) / b := (eq_div_iff hb.ne').mpr (by linarith)
    linarith
  -- Step 2: Γ ⊆ Λ by testing ν = δ_Γ - δ_Λ ≥ 0 against θ = 𝓕 (ρ * ρ)
  refine Subset.antisymm hsub (fun y hyΓ => ?_)
  by_contra hy_not
  obtain ⟨ρ, hρ_diff, hρ_supp, hρ_tsupp, hρ_nn, hρ_even, hρ_int⟩ :=
    exists_smooth_even_bump (show 0 < b / 3 by linarith)
  let ρC : ℝ → ℂ := fun ξ => (ρ ξ : ℂ)
  have hρC_diff : ContDiff ℝ (⊤ : ℕ∞) ρC := Complex.ofRealCLM.contDiff.comp hρ_diff
  have hρC_supp : HasCompactSupport ρC := hρ_supp.comp_left Complex.ofReal_zero
  let ρS : 𝓢(ℝ, ℂ) := hρC_supp.toSchwartzMap hρC_diff
  let gS : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ρS ρS
  let θS : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ gS
  have hρ_zero_out : ∀ t : ℝ, b / 3 ≤ |t| → ρ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => by linarith [abs_lt.mpr (hρ_tsupp h)])
  have hgS_zero_out : ∀ ξ : ℝ, 2 * b / 3 ≤ |ξ| → gS ξ = 0 := by
    intro ξ hξ
    have h1 : gS ξ = ∫ t : ℝ, ρC t * ρC (ξ - t) := by rw [SchwartzMap.convolution_apply]; rfl
    rw [h1]
    have hpt : ∀ t : ℝ, ρC t * ρC (ξ - t) = 0 := by
      intro t
      by_cases ht : b / 3 ≤ |t|
      · simp [ρC, hρ_zero_out t ht]
      · push Not at ht
        have : b / 3 ≤ |ξ - t| := by
          have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
          linarith
        simp [ρC, hρ_zero_out (ξ - t) this]
    simp [hpt]
  have hgS_tsupp : tsupport (gS : ℝ → ℂ) ⊆ Ioo (-b) b := by
    have hsub' : tsupport (gS : ℝ → ℂ) ⊆ Icc (-(2 * b / 3)) (2 * b / 3) :=
      closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hge : 2 * b / 3 ≤ |ξ| := by by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
        exact hξ (hgS_zero_out ξ hge)) isClosed_Icc
    exact hsub'.trans (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hgS_supp : HasCompactSupport (gS : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport (gS : ℝ → ℂ) |>.trans (closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hge : 2 * b / 3 ≤ |ξ| := by by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
        exact hξ (hgS_zero_out ξ hge)) isClosed_Icc))
  have hFρ_real_even : ∀ t : ℝ, (𝓕 (ρS : ℝ → ℂ) t).im = 0 ∧ 𝓕 (ρS : ℝ → ℂ) (-t) = 𝓕 (ρS : ℝ → ℂ) t := by
    intro t
    have hconj : starRingEnd ℂ (𝓕 (ρS : ℝ → ℂ) t) = 𝓕 (ρS : ℝ → ℂ) t := by
      rw [fourier_eq_integral_cexp, ← integral_conj]
      have h1 : (fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ρS ξ)) =
          fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) * ρS (-ξ) := by
        ext ξ
        have hev : ρS (-ξ) = (ρ ξ : ℂ) := by show ρC (-ξ) = (ρ ξ : ℂ); simp [ρC, hρ_even ξ]
        have hval : ρS ξ = (ρ ξ : ℂ) := rfl
        rw [hev, hval, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [h1]
      simpa using Measure.integral_comp_mul_left
        (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ρS ξ) (-1)
    have heven : 𝓕 (ρS : ℝ → ℂ) (-t) = 𝓕 (ρS : ℝ → ℂ) t := by
      rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
      have h1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((-t : ℝ) : ℂ)) * ρS ξ) =
          fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) * ρS (-ξ) := by
        ext ξ
        have hev : ρS (-ξ) = ρS ξ := by show ρC (-ξ) = ρC ξ; simp [ρC, hρ_even ξ]
        rw [hev]; congr 2; push_cast; ring
      rw [h1]
      simpa using Measure.integral_comp_mul_left
        (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ρS ξ) (-1)
    exact ⟨Complex.conj_eq_iff_im.mp hconj, heven⟩
  have hθS_eq : ∀ t : ℝ, θS t = ((‖𝓕 (ρS : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := fun t => by
    have h1 : θS t = 𝓕 (ρS : ℝ → ℂ) t * 𝓕 (ρS : ℝ → ℂ) t := by
      have hconv_eq : (gS : ℝ → ℂ) =
          MeasureTheory.convolution (ρS : ℝ → ℂ) (ρS : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume := by
        ext ξ; exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) ρS ρS ξ
      have hθf : θS t = 𝓕 (gS : ℝ → ℂ) t := rfl
      rw [hθf, hconv_eq]
      exact Real.fourier_mul_convolution_eq ρS.integrable ρS.integrable t
    rw [h1]
    have hre : 𝓕 (ρS : ℝ → ℂ) t = ((𝓕 (ρS : ℝ → ℂ) t).re : ℂ) :=
      Complex.ext rfl (by simp [(hFρ_real_even t).1])
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; ring
  have hθS_zero : ‖𝓕 (ρS : ℝ → ℂ) 0‖ ^ 2 = 1 := by
    rw [fourier_eq_integral_cexp]
    have heq : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * ρS ξ) =
        fun ξ : ℝ => Complex.ofRealCLM (ρ ξ) := by ext ξ; simp [ρS, ρC, Complex.ofRealCLM_apply]
    have hρ_int' : Integrable ρ volume := hρ_diff.continuous.integrable_of_hasCompactSupport hρ_supp
    rw [heq, Complex.ofRealCLM.integral_comp_comm hρ_int', Complex.ofRealCLM_apply, hρ_int]; norm_num
  let φy : ℝ → ℂ := fun ξ => gS ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))
  have hφy : IsSmoothCompactSupportIn (Ioo (-b) b) φy :=
    ⟨gS.smooth'.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
      hgS_supp.mul_right, Subset.trans (tsupport_mul_subset_left (f := (gS : ℝ → ℂ)) (g := _)) hgS_tsupp⟩
  have hFφy : ∀ z : ℝ, 𝓕 φy z = ((‖𝓕 (ρS : ℝ → ℂ) (y - z)‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [← hθS_eq (y - z)]
    have heven : θS (y - z) = θS (z - y) := by
      rw [hθS_eq (y - z), hθS_eq (z - y), ← neg_sub z y, (hFρ_real_even (z - y)).2]
    rw [heven]
    have hθf : θS (z - y) = 𝓕 (gS : ℝ → ℂ) (z - y) := rfl
    rw [hθf, fourier_eq_integral_cexp, fourier_eq_integral_cexp]
    congr 1; ext ξ; dsimp [φy]
    calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ)) *
          (gS ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)))
        = (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (z : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))) * gS ξ := by ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ)) * gS ξ := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have heval_Λ : deltaHatEval1D Λ φy = (b : ℂ) * gS 0 := by
    have := hDirac φy hφy
    simpa [φy] using this
  have heval_Γ : deltaHatEval1D Γ φy = (b : ℂ) * gS 0 := by
    rw [deltaHatEval1D_lattice_eq hb x₀ hφy.1 hφy.2.1]
    have hzero : ∀ k : ℤ, k ≠ 0 → φy ((k : ℝ) * b) = 0 := by
      intro k hk
      have hnot : (k : ℝ) * b ∉ Ioo (-b) b := by
        rintro ⟨h1, h2⟩
        have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
        have hk2 : (k : ℝ) < 1 := by nlinarith
        have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
        omega
      exact image_eq_zero_of_notMem_tsupport (fun h => hnot (hφy.2.2 h))
    rw [tsum_eq_single (0 : ℤ) (fun k hk => by simp [hzero k hk])]
    simp [φy]
  -- Since Λ ⊆ Γ and y ∈ Γ \ Λ, ∑_{z ∈ Γ} ‖𝓕 ρS (y - z)‖² ≥ ‖𝓕 ρS 0‖² + ∑_{z ∈ Λ} ‖𝓕 ρS (y - z)‖²
  have hBD_Γ : BoundedDensity1D Γ := by
    refine ⟨Nat.ceil b + 1, fun x => ?_⟩
    have hb' := lattice_Ico_ncard_bounds hb x₀ x 1 zero_le_one
    refine ⟨hb'.1, ?_⟩
    have : ((Γ ∩ Ico x (x + 1)).ncard : ℝ) ≤ (Nat.ceil b + 1 : ℕ) := by
      push_cast; linarith [hb'.2.2, Nat.le_ceil b]
    exact_mod_cast this
  have hsum_Γ : Summable (fun z : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2) := by
    have hre := Complex.reCLM.summable (summable_fourier_of_smoothCompact hBD_Γ hφy)
    refine hre.congr (fun z => ?_)
    change (𝓕 φy (z : ℝ)).re = _
    rw [hFφy (z : ℝ), Complex.ofReal_re]
  have hsum_eq_re : (∑' z : Γ, ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2) =
      ∑' z : Λ, ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2 := by
    have h1 := congrArg Complex.re (heval_Γ.trans heval_Λ.symm)
    unfold deltaHatEval1D at h1
    simp_rw [hFφy] at h1
    have hsum_Λ : Summable (fun z : Λ => ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2) := by
      have hre := Complex.reCLM.summable (summable_fourier_of_smoothCompact hBD hφy)
      refine hre.congr (fun z => ?_)
      change (𝓕 φy (z : ℝ)).re = _
      rw [hFφy (z : ℝ), Complex.ofReal_re]
    have hsum_ΓC : Summable (fun z : Γ => ((‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable hsum_Γ
    have hsum_ΛC : Summable (fun z : Λ => ((‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable hsum_Λ
    rw [Complex.re_tsum hsum_ΓC, Complex.re_tsum hsum_ΛC] at h1
    simpa only [Complex.ofReal_re] using h1
  -- Split Γ into SΛ := {z : Γ | (z : ℝ) ∈ Λ} and its complement (which contains ⟨y, hyΓ⟩!)
  set SΛ : Set Γ := {z : Γ | (z : ℝ) ∈ Λ}
  have hsplit : (∑' z : Γ, ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2) =
      (∑' z : Γ, SΛ.indicator (fun w : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (w : ℝ))‖ ^ 2) z) +
      (∑' z : Γ, SΛᶜ.indicator (fun w : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (w : ℝ))‖ ^ 2) z) := by
    rw [← (hsum_Γ.indicator SΛ).tsum_add (hsum_Γ.indicator SΛᶜ)]
    congr 1; ext z
    by_cases hz : z ∈ SΛ
    · simp [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)]
    · simp [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz)]
  have hSΛ_eq : (∑' z : Γ, SΛ.indicator (fun w : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (w : ℝ))‖ ^ 2) z) =
      ∑' z : Λ, ‖𝓕 (ρS : ℝ → ℂ) (y - (z : ℝ))‖ ^ 2 := by
    rw [← tsum_subtype SΛ (fun w : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (w : ℝ))‖ ^ 2)]
    let e : Λ ≃ SΛ :=
      { toFun := fun z => ⟨⟨z.1, hsub z.2⟩, z.2⟩
        invFun := fun z => ⟨z.1.1, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (e.tsum_eq (fun z : SΛ => ‖𝓕 (ρS : ℝ → ℂ) (y - (z.1 : ℝ))‖ ^ 2)).symm
  have hcompl_ge : 1 ≤ ∑' z : Γ, SΛᶜ.indicator (fun w : Γ => ‖𝓕 (ρS : ℝ → ℂ) (y - (w : ℝ))‖ ^ 2) z := by
    have hy_mem : (⟨y, hyΓ⟩ : Γ) ∈ SΛᶜ := hy_not
    have hle := (hsum_Γ.indicator SΛᶜ).le_tsum (⟨y, hyΓ⟩ : Γ)
      (fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    rw [Set.indicator_of_mem hy_mem, sub_self, hθS_zero] at hle
    exact hle
  linarith

end KLLevelZero.Lane2
end