/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import KLLevelZero.Defs.SpectralObjects

/-!
# Two-Step Non-Stationary Poisson Summation and `O(1/C₀)` Spectral Residual (Lemma 2.2)

100%-unconditional proof of Lemma 2.2 (`lem_2_2_poisson_proof`):
- Elementary IBP Fourier decay (`O(|x|⁻¹)` and `O(|x|⁻²)`) for `C_c^∞(ℝ)` functions;
- Phase-velocity lower bound `|ξ φ'(t) - k| ≥ phaseFloor m γ₀ k` and telescoping `∑ dk^{-p}` bounds;
- Exact two-step integration by parts with `ibpU` and `ibpG2` along `[-R_j, R_j]`;
- Application of Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` yielding the
  continuous Hermitian residual `F` with exact `poissonK0 / C₀` uniform and `L²(J)` bounds.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set
open scoped FourierTransform

/-! ### Part 1: Elementary Cocompact and Fourier Decay Helpers for `C_c^∞(ℝ)` -/

lemma closedBall_compl_mem_cocompact (r : ℝ) :
    (Metric.closedBall (0 : ℝ) r)ᶜ ∈ cocompact ℝ :=
  Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r, Subset.rfl⟩

lemma tendsto_cocompact_of_tendsto_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto f l (cocompact ℝ) := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs
  obtain ⟨K, hK, hSub⟩ := hs
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [hf.eventually (eventually_gt_atTop r)] with a ha
  exact hSub fun hmem => by
    have h1 := hr hmem
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    linarith [le_abs_self (f a)]

lemma tendsto_cocompact_of_tendsto_atBot {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atBot) : Tendsto f l (cocompact ℝ) := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs
  obtain ⟨K, hK, hSub⟩ := hs
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [hf.eventually (eventually_lt_atBot (-r))] with a ha
  exact hSub fun hmem => by
    have h1 := hr hmem
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    linarith [neg_abs_le (f a)]

/-- For any `g ∈ C_c^∞(ℝ)`, `𝓕 g x = (1 / (2πi x)) * 𝓕 (deriv g) x` for all `x ≠ 0`. -/
lemma fourier_eq_div_mul_fourier_deriv {g : ℝ → ℂ}
    (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g) {x : ℝ} (hx : x ≠ 0) :
    𝓕 g x = (1 / (2 * Real.pi * Complex.I * (x : ℂ))) * 𝓕 (deriv g) x := by
  obtain ⟨M, hM⟩ := hgSupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max M 1 + 1
  have hRpos : 0 < R := by dsimp only [R]; linarith [le_max_right M 1]
  have hZeroOut : ∀ t : ℝ, R ≤ |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport g hne)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    have : M ≤ max M 1 := le_max_left M 1
    dsimp only [R] at ht; linarith
  have hZeroDerivOut : ∀ t : ℝ, R ≤ |t| → deriv g t = 0 := by
    intro t ht
    have hgt : max M 1 < |t| := by dsimp only [R] at ht; linarith
    have hEv : g =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with s hs
      by_contra hne
      have hmem : s ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport g hne)
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      have : M ≤ max M 1 := le_max_left M 1
      simp only [mem_preimage, mem_Ioi] at hs
      linarith
    rw [hEv.deriv_eq, deriv_const]
  have hIntEq : ∀ (f : ℝ → ℂ), Continuous f → (∀ t, R ≤ |t| → f t = 0) →
      𝓕 f x = ∫ ξ in (-R)..R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * f ξ := by
    intro f _hfC hf0
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hEqSet : ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) • f ξ =
        ∫ ξ in Ioc (-R) R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) • f ξ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hmem : ξ ∈ Ioc (-R) R
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        simp only [mem_Ioc, not_and_or, not_le, not_lt] at hmem
        have habs : R ≤ |ξ| := by
          rcases hmem with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hf0 ξ habs]
    simpa [smul_eq_mul] using hEqSet
  have hgC : Continuous g := hgCD.continuous
  have hdgC : Continuous (deriv g) := hgCD.continuous_deriv (by simp)
  rw [hIntEq g hgC hZeroOut, hIntEq (deriv g) hdgC hZeroDerivOut]
  set c : ℂ := -2 * Real.pi * Complex.I * (x : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)
  let F : ℝ → ℂ := fun ξ => Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ
  have hDeriv : ∀ ξ ∈ uIcc (-R) R,
      HasDerivAt F (c * (Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ) +
        Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * deriv g ξ) ξ := by
    intro ξ _
    have hLin : HasDerivAt (fun t : ℝ => (↑(-2 * Real.pi * t * x) : ℂ) * Complex.I) c ξ := by
      have h1 : HasDerivAt (fun t : ℝ => (-2 * Real.pi * x) * t) (-2 * Real.pi * x) ξ := by
        simpa using (hasDerivAt_id' ξ).const_mul (-2 * Real.pi * x)
      have h2 : HasDerivAt (fun t : ℝ => (((-2 * Real.pi * x) * t : ℝ) : ℂ))
          (((-2 * Real.pi * x : ℝ) : ℂ)) ξ := h1.ofReal_comp
      have h3 := h2.mul_const Complex.I
      have hEq1 : (fun t : ℝ => (((-2 * Real.pi * x) * t : ℝ) : ℂ) * Complex.I) =
          (fun t : ℝ => (↑(-2 * Real.pi * t * x) : ℂ) * Complex.I) := by
        ext t; congr 1; push_cast; ring
      have hEq2 : (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = c := by
        dsimp only [c]; push_cast; ring
      rwa [hEq1, hEq2] at h3
    have hExp : HasDerivAt (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I))
        (Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * c) ξ := hLin.cexp
    have hG : HasDerivAt g (deriv g ξ) ξ := (hgCD.differentiable (by simp) ξ).hasDerivAt
    convert hExp.fun_mul hG using 1; ring
  have hCont1 : Continuous (fun ξ => c * (Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ)) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul hgC)
  have hCont2 : Continuous (fun ξ => Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * deriv g ξ) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul hdgC
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    ((hCont1.add hCont2).intervalIntegrable (μ := volume) (-R) R)
  have hFR : F R = 0 := by simp [F, hZeroOut R (by rw [abs_of_pos hRpos])]
  have hFnegR : F (-R) = 0 := by simp [F, hZeroOut (-R) (by rw [abs_neg, abs_of_pos hRpos])]
  rw [hFR, hFnegR, sub_self, intervalIntegral.integral_add
    (hCont1.intervalIntegrable (μ := volume) (-R) R)
    (hCont2.intervalIntegrable (μ := volume) (-R) R),
    intervalIntegral.integral_const_mul] at hFTC
  have hRel : c * (∫ ξ in (-R)..R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ) =
      -(∫ ξ in (-R)..R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * deriv g ξ) := by
    linear_combination hFTC
  have hDiv : (∫ ξ in (-R)..R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ) =
      (-1 / c) * (∫ ξ in (-R)..R, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * deriv g ξ) := by
    have := congrArg (fun z => c⁻¹ * z) hRel
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at this
    rw [this]; ring
  rw [hDiv]
  congr 1
  dsimp only [c]
  field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos),
    Complex.I_ne_zero]

/-- Every `g ∈ C_c^∞(ℝ)` satisfies `‖𝓕 g x‖ ≤ C / |x|` (`x ≠ 0`), hence `𝓕 g x → 0` as `|x| → ∞`. -/
lemma fourier_tendsto_zero_of_smooth_compact {g : ℝ → ℂ}
    (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g) :
    Tendsto (fun x : ℝ => 𝓕 g x) (cocompact ℝ) (𝓝 0) := by
  set C : ℝ := (∫ ξ : ℝ, ‖deriv g ξ‖) / (2 * Real.pi)
  have hC0 : 0 ≤ C := div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hBound : ∀ x : ℝ, x ≠ 0 → ‖𝓕 g x‖ ≤ C / |x| := by
    intro x hx
    rw [fourier_eq_div_mul_fourier_deriv hgCD hgSupp hx, norm_mul, norm_div, norm_one]
    have hDen : ‖(2 * Real.pi * Complex.I * (x : ℂ))‖ = 2 * Real.pi * |x| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [hDen]
    have hF' : ‖𝓕 (deriv g) x‖ ≤ ∫ ξ : ℝ, ‖deriv g ξ‖ := Real.norm_fourier_le_integral_norm (deriv g) x
    calc 1 / (2 * Real.pi * |x|) * ‖𝓕 (deriv g) x‖
        ≤ 1 / (2 * Real.pi * |x|) * (∫ ξ : ℝ, ‖deriv g ξ‖) :=
          mul_le_mul_of_nonneg_left hF' (by positivity)
      _ = C / |x| := by dsimp only [C]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(Metric.closedBall (0 : ℝ) (max 1 (2 * C / ε)))ᶜ,
    closedBall_compl_mem_cocompact _, fun x hx => ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
  have hxC : 2 * C / ε < |x| := lt_of_le_of_lt (le_max_right _ _) hx
  have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx1; linarith
  rw [dist_zero_right]
  have hb := hBound x hxne
  have hCε : 2 * C < ε * |x| := (div_lt_iff₀' hε).mp hxC
  have hDiv : C / |x| < ε := by rw [div_lt_iff₀ (by linarith)]; linarith
  exact lt_of_le_of_lt hb hDiv

/-- Every `g ∈ C_c^∞(ℝ)` satisfies `‖𝓕 g x‖ ≤ C / (1 + x^2)` for all `x : ℝ`. -/
lemma fourier_decay_sq_of_smooth_compact {g : ℝ → ℂ}
    (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖𝓕 g x‖ ≤ C / (1 + x ^ 2) := by
  have hdgCD : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hgCD).2
  have hdgSupp : HasCompactSupport (deriv g) := hgSupp.deriv
  set C0 : ℝ := ∫ ξ : ℝ, ‖g ξ‖
  set C2 : ℝ := (∫ ξ : ℝ, ‖deriv (deriv g) ξ‖) / (4 * Real.pi ^ 2)
  have hC0 : 0 ≤ C0 := integral_nonneg fun _ => norm_nonneg _
  have hC2 : 0 ≤ C2 := div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  refine ⟨2 * max C0 C2, by positivity, fun x => ?_⟩
  have hB0 : ‖𝓕 g x‖ ≤ C0 := Real.norm_fourier_le_integral_norm g x
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by
      have h1 := abs_le.mp hx
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have : C0 ≤ max C0 C2 := le_max_left _ _
    nlinarith
  · push Not at hx
    have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
    have hxpos : 0 < |x| := abs_pos.mpr hxne
    have h1 := fourier_eq_div_mul_fourier_deriv hgCD hgSupp hxne
    have h2 := fourier_eq_div_mul_fourier_deriv hdgCD hdgSupp hxne
    rw [h2] at h1
    have hNorm : ‖𝓕 g x‖ ≤ C2 / x ^ 2 := by
      rw [h1, norm_mul, norm_mul, norm_div, norm_one]
      have hDen : ‖(2 * Real.pi * Complex.I * (x : ℂ))‖ = 2 * Real.pi * |x| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]
      rw [hDen]
      have hF := Real.norm_fourier_le_integral_norm (deriv (deriv g)) x
      calc 1 / (2 * Real.pi * |x|) * (1 / (2 * Real.pi * |x|) * ‖𝓕 (deriv (deriv g)) x‖)
          ≤ 1 / (2 * Real.pi * |x|) * (1 / (2 * Real.pi * |x|) * ∫ ξ : ℝ, ‖deriv (deriv g) ξ‖) := by
            gcongr
        _ = C2 / x ^ 2 := by
            dsimp only [C2]
            rw [← sq_abs x]
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hxpos]
            ring
    have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
    have hle : C2 / x ^ 2 ≤ 2 * max C0 C2 / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : C2 ≤ max C0 C2 := le_max_right _ _
      nlinarith
    exact le_trans hNorm hle

/-! ### Part 2: Phase Velocity Bound and Telescoping `∑ dk^{-p}` Estimates -/

/-- Phase-velocity floor `d_k`: `γ₀` for `|k| ≤ 2m + 1`, and `|k| / 2` for `|k| ≥ 2m + 2`. -/
noncomputable def phaseFloor (m : ℕ) (γ₀ : ℝ) (k : ℤ) : ℝ :=
  if k.natAbs ≤ 2 * m + 1 then γ₀ else (k.natAbs : ℝ) / 2

lemma phaseFloor_pos (m : ℕ) {γ₀ : ℝ} (hγ : 0 < γ₀) (k : ℤ) : 0 < phaseFloor m γ₀ k := by
  unfold phaseFloor
  split_ifs with h
  · exact hγ
  · have : 1 ≤ k.natAbs := by omega
    have : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast this
    linarith

lemma phaseFloor_neg (m : ℕ) (γ₀ : ℝ) (k : ℤ) : phaseFloor m γ₀ (-k) = phaseFloor m γ₀ k := by
  simp [phaseFloor]

lemma phaseFloor_le_abs_deriv {m : ℕ} {Dmin Dmax a b : ℝ}
    (hDmin : 0 < Dmin) (hD : Dmin ≤ Dmax)
    (ha : (m : ℝ) * Dmax < a) (hab : a < b) (hb : b < ((m : ℝ) + 1) * Dmin)
    {ξ u : ℝ} (hξ : ξ ∈ symBand a b) (hu : 1 / Dmax ≤ u ∧ u ≤ 1 / Dmin) (k : ℤ) :
    phaseFloor m (min (a / Dmax - (m : ℝ)) (((m : ℝ) + 1) - b / Dmin)) k ≤ |ξ * u - (k : ℝ)| := by
  set γ₀ := min (a / Dmax - (m : ℝ)) (((m : ℝ) + 1) - b / Dmin)
  have hDmax : 0 < Dmax := by linarith
  have hγ1 : γ₀ ≤ a / Dmax - (m : ℝ) := min_le_left _ _
  have hγ2 : γ₀ ≤ ((m : ℝ) + 1) - b / Dmin := min_le_right _ _
  have hγpos : 0 < γ₀ := lt_min (by rw [sub_pos, lt_div_iff₀ hDmax]; linarith)
    (by rw [sub_pos, div_lt_iff₀ hDmin]; linarith)
  have ha0 : 0 ≤ a := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have habsξ : a ≤ |ξ| ∧ |ξ| ≤ b := by
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hProdLo : (m : ℝ) + γ₀ ≤ |ξ * u| := by
    rw [abs_mul, abs_of_pos hupos]
    have h1 : a / Dmax ≤ |ξ| * u := by
      have := mul_le_mul habsξ.1 hu.1 (by positivity) (by linarith)
      linarith [show a * (1 / Dmax) = a / Dmax by ring]
    linarith
  have hProdHi : |ξ * u| ≤ (m : ℝ) + 1 - γ₀ := by
    rw [abs_mul, abs_of_pos hupos]
    have h1 : |ξ| * u ≤ b / Dmin := by
      have := mul_le_mul habsξ.2 hu.2 (le_of_lt hupos) (by linarith)
      linarith [show b * (1 / Dmin) = b / Dmin by ring]
    linarith
  unfold phaseFloor
  split_ifs with hk
  · by_cases hsame : (0 ≤ ξ * u ∧ 0 ≤ (k : ℝ)) ∨ (ξ * u ≤ 0 ∧ (k : ℝ) ≤ 0)
    · have hEqAbs : |ξ * u - (k : ℝ)| = |(|ξ * u| - |(k : ℝ)|)| := by
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg h2]
        · rw [abs_of_nonpos h1, abs_of_nonpos h2, ← abs_neg]; congr 1; ring
      rw [hEqAbs]
      have hkAbs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hkAbs]
      rcases le_or_gt k.natAbs m with hle | hgt
      · have hle' : (k.natAbs : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hge' : (m : ℝ) + 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    · push Not at hsame
      have hOpp : |ξ * u - (k : ℝ)| = |ξ * u| + |(k : ℝ)| := by
        rcases le_or_gt 0 (ξ * u) with h1 | h1
        · have hkneg : (k : ℝ) < 0 := hsame.1 h1
          rw [abs_of_nonneg h1, abs_of_neg hkneg, abs_of_nonneg (by linarith)]; ring
        · have hkpos : 0 < (k : ℝ) := hsame.2 (le_of_lt h1)
          rw [abs_of_neg h1, abs_of_pos hkpos, abs_of_nonpos (by linarith)]; ring
      rw [hOpp]; linarith [abs_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) m]
  · have hkge : (2 * (m : ℝ) + 2) ≤ (k.natAbs : ℝ) := by
      have : 2 * m + 2 ≤ k.natAbs := by omega
      exact_mod_cast this
    have hkAbs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have htri : |(k : ℝ)| - |ξ * u| ≤ |ξ * u - (k : ℝ)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (k : ℝ) (ξ * u)
    rw [hkAbs] at htri
    linarith

/-- Elementary telescoping bound: `∑_{n ≥ 2} 1 / n^3 ≤ 1 / 4` (for `n = k + 2`). -/
lemma tsum_inv_cube_shift_two :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 3) ∧
    (∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 3) ≤ 1 / 4 := by
  let g : ℕ → ℝ := fun n => (1 / 2) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
  have hLe : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ^ 3 ≤ g n := by
    intro n
    dsimp only [g]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hEq : (1 / 2) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      field_simp [ne_of_gt hn1, ne_of_gt hn2, ne_of_gt hn3]; ring
    rw [hEq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hHasSumG : HasSum g (1 / 4) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => le_trans (by positivity) (hLe n))]
    have hPart : ∀ N : ℕ, ∑ n ∈ Finset.range N, g n =
        1 / 4 - 1 / (2 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) := by
      intro N
      induction N with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        push_cast
        have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]; ring
    simp_rw [hPart]
    have hDen : Tendsto (fun N : ℕ => 2 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.atTop_mul_atTop₀ h2).const_mul_atTop (by norm_num)
    have hDiv0 : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (((N : ℝ) + 1) * ((N : ℝ) + 2)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hDen
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hDiv0
  have hSum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 3) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hLe hHasSumG.summable
  exact ⟨hSum, by rw [← hHasSumG.tsum_eq]; exact hSum.tsum_le_tsum hLe hHasSumG.summable⟩

/-- Helper tail bound: `∑_{n ≥ 0} (2 / (n + 2))^p ≤ 2` for `p ∈ {3, 4}`. -/
lemma tsum_two_div_shift_two {p : ℕ} (hp : p = 3 ∨ p = 4) :
    Summable (fun n : ℕ => (2 / ((n : ℝ) + 2)) ^ p) ∧
    (∑' n : ℕ, (2 / ((n : ℝ) + 2)) ^ p) ≤ 2 := by
  have hp3 : 3 ≤ p := by omega
  have hTailTerm : ∀ n : ℕ, (2 / ((n : ℝ) + 2)) ^ p ≤ 8 * (1 / ((n : ℝ) + 2) ^ 3) := by
    intro n
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : 2 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr hn
    have hpow : (2 / ((n : ℝ) + 2)) ^ p ≤ (2 / ((n : ℝ) + 2)) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) hle1 hp3
    have hEq : (2 / ((n : ℝ) + 2)) ^ 3 = 8 * (1 / ((n : ℝ) + 2) ^ 3) := by
      rw [div_pow]; ring
    rwa [hEq] at hpow
  obtain ⟨hSumC, hLeC⟩ := tsum_inv_cube_shift_two
  have hMaj : Summable (fun n : ℕ => 8 * (1 / ((n : ℝ) + 2) ^ 3)) := hSumC.mul_left 8
  have hS : Summable (fun n : ℕ => (2 / ((n : ℝ) + 2)) ^ p) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hTailTerm hMaj
  refine ⟨hS, ?_⟩
  calc ∑' n : ℕ, (2 / ((n : ℝ) + 2)) ^ p
      ≤ ∑' n : ℕ, 8 * (1 / ((n : ℝ) + 2) ^ 3) := hS.tsum_le_tsum hTailTerm hMaj
    _ = 8 * ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 3 := tsum_mul_left
    _ ≤ 8 * (1 / 4) := by linarith
    _ = 2 := by norm_num

/-- Helper: summing an even `f : ℤ → ℝ` from `f 0` and `∑' n : ℕ, f (n + 1)`. -/
private lemma tsum_int_of_even {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (hpos : Summable (fun n : ℕ => f ((n : ℤ) + 1))) :
    Summable f ∧ (∑' k : ℤ, f k) = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
  have hNegFun : (fun n : ℕ => f (-((n : ℤ) + 1))) = fun n : ℕ => f ((n : ℤ) + 1) :=
    funext fun n => heven ((n : ℤ) + 1)
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := hNegFun ▸ hpos
  have hnat : Summable (fun n : ℕ => f (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add] using hpos
  have hnegnat : Summable (fun n : ℕ => f (-(n : ℤ))) := by
    have hEq : (fun n : ℕ => f (-(n : ℤ))) = fun n : ℕ => f (n : ℤ) := funext fun n => heven n
    rwa [hEq]
  have hSum : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnegnat⟩
  refine ⟨hSum, ?_⟩
  rw [tsum_of_add_one_of_neg_add_one hpos hneg, hNegFun]
  ring

/-- Universal sum bound: `∑' k : ℤ, 1 / (phaseFloor m γ₀ k) ^ p ≤ (4m + 3) / γ₀ ^ p + 4` for `p ∈ {3, 4}`. -/
lemma tsum_inv_phaseFloor_pow (m : ℕ) {γ₀ : ℝ} (hγ : 0 < γ₀) {p : ℕ} (hp : p = 3 ∨ p = 4) :
    Summable (fun k : ℤ => 1 / (phaseFloor m γ₀ k) ^ p) ∧
    (∑' k : ℤ, 1 / (phaseFloor m γ₀ k) ^ p) ≤ (4 * (m : ℝ) + 3) / γ₀ ^ p + 4 := by
  obtain ⟨hTailS, hTailLe⟩ := tsum_two_div_shift_two hp
  have hBoundShift : ∀ n : ℕ,
      1 / (phaseFloor m γ₀ (((n + (2 * m + 1) : ℕ) : ℤ) + 1)) ^ p ≤ (2 / ((n : ℝ) + 2)) ^ p := by
    intro n
    unfold phaseFloor
    have hnot : ¬ ((((n + (2 * m + 1) : ℕ) : ℤ) + 1).natAbs ≤ 2 * m + 1) := by omega
    rw [ite_eq_right_iff.mpr fun h => (hnot h).elim]
    have habs : ((((n + (2 * m + 1) : ℕ) : ℤ) + 1).natAbs : ℝ) = (n : ℝ) + 2 * (m : ℝ) + 2 := by
      have : (((n + (2 * m + 1) : ℕ) : ℤ) + 1).natAbs = n + 2 * m + 2 := by omega
      rw [this]; push_cast; ring
    rw [habs, one_div, ← inv_pow, inv_div]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])) p
  have hPosSummable : Summable (fun n : ℕ => 1 / (phaseFloor m γ₀ ((n : ℤ) + 1)) ^ p) := by
    rw [← summable_nat_add_iff (2 * m + 1)]
    refine Summable.of_nonneg_of_le
      (fun n => by have := phaseFloor_pos m hγ (((n + (2 * m + 1) : ℕ) : ℤ) + 1); positivity)
      hBoundShift hTailS
  have hPosSumLe : (∑' n : ℕ, 1 / (phaseFloor m γ₀ ((n : ℤ) + 1)) ^ p) ≤ (2 * (m : ℝ) + 1) / γ₀ ^ p + 2 := by
    rw [← hPosSummable.sum_add_tsum_nat_add (2 * m + 1)]
    have hHead : ∑ i ∈ Finset.range (2 * m + 1), 1 / (phaseFloor m γ₀ ((i : ℤ) + 1)) ^ p =
        (2 * (m : ℝ) + 1) / γ₀ ^ p := by
      have hTerm : ∀ i ∈ Finset.range (2 * m + 1),
          1 / (phaseFloor m γ₀ ((i : ℤ) + 1)) ^ p = 1 / γ₀ ^ p := by
        intro i hi
        rw [Finset.mem_range] at hi
        unfold phaseFloor
        have hle : ((i : ℤ) + 1).natAbs ≤ 2 * m + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h => (h hle).elim]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hTailS' : Summable (fun n : ℕ => 1 / (phaseFloor m γ₀ (((n + (2 * m + 1) : ℕ) : ℤ) + 1)) ^ p) :=
      (summable_nat_add_iff (2 * m + 1)).mpr hPosSummable
    have hTail : (∑' n : ℕ, 1 / (phaseFloor m γ₀ (((n + (2 * m + 1) : ℕ) : ℤ) + 1)) ^ p) ≤ 2 :=
      le_trans (hTailS'.tsum_le_tsum hBoundShift hTailS) hTailLe
    rw [hHead]
    linarith
  obtain ⟨hSumInt, hEqInt⟩ := tsum_int_of_even (f := fun k : ℤ => 1 / (phaseFloor m γ₀ k) ^ p)
    (fun k => by rw [phaseFloor_neg]) hPosSummable
  refine ⟨hSumInt, ?_⟩
  rw [hEqInt]
  have h0 : 1 / (phaseFloor m γ₀ 0) ^ p = 1 / γ₀ ^ p := by
    unfold phaseFloor; simp
  rw [h0]
  have hAlg : 1 / γ₀ ^ p + 2 * ((2 * (m : ℝ) + 1) / γ₀ ^ p + 2) =
      (4 * (m : ℝ) + 3) / γ₀ ^ p + 4 := by ring
  linarith

/-! ### Part 3: Two-Step Integration by Parts Kernel and `lem_2_2_poisson_proof` -/

/-- The exact two-step IBP residual integrand `g₂(t, ξ, k)` from Lemma 2.2. -/
noncomputable def ibpG2 (φ : ℝ → ℝ) (k : ℤ) (ξ t : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) *
    (ξ * iteratedDeriv 3 φ t / (ξ * deriv φ t - (k : ℝ)) ^ 3 -
     3 * ξ ^ 2 * (iteratedDeriv 2 φ t) ^ 2 / (ξ * deriv φ t - (k : ℝ)) ^ 4)

/-- The exact two-step IBP primitive `U_{k,ξ}(t)` from Lemma 2.2. -/
noncomputable def ibpU (φ : ℝ → ℝ) (k : ℤ) (ξ t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ t - (k : ℝ) * t : ℝ) : ℂ)) *
    (Complex.I / (2 * Real.pi * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ)) -
     ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ) /
       (4 * Real.pi ^ 2 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 3))

/-- Exact derivative identity: `d/dt U_{k,ξ}(t) = e^{-2πi(ξ φ(t) - k t)} (1 - g₂(t, ξ, k))`. -/
lemma hasDerivAt_ibpU {φ : ℝ → ℝ} (hφCD : ContDiff ℝ (⊤ : ℕ∞) φ) (k : ℤ) (ξ t : ℝ)
    (hPhi' : ξ * deriv φ t - (k : ℝ) ≠ 0) :
    HasDerivAt (ibpU φ k ξ)
      (Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ t - (k : ℝ) * t : ℝ) : ℂ)) *
        (1 - (ibpG2 φ k ξ t : ℂ))) t := by
  have hd1 : HasDerivAt φ (deriv φ t) t := (hφCD.differentiable (by simp) t).hasDerivAt
  have hd2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
    have hD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφCD).2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hD1.differentiable (by simp) t).hasDerivAt
  have hd3 : HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ t) t := by
    have hD2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 φ) := by
      have h1 := (contDiff_infty_iff_deriv.mp hφCD).2
      have h2 := (contDiff_infty_iff_deriv.mp h1).2
      have hEq : iteratedDeriv 2 φ = deriv (deriv φ) := by
        ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [hEq]
    have h := (hD2.differentiable (by simp) t).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hPhi : HasDerivAt (fun s => ξ * φ s - (k : ℝ) * s) (ξ * deriv φ t - (k : ℝ)) t := by
    simpa using (hd1.const_mul ξ).fun_sub ((hasDerivAt_id' t).const_mul (k : ℝ))
  have hPhiC : HasDerivAt (fun s => -2 * Real.pi * Complex.I * ((ξ * φ s - (k : ℝ) * s : ℝ) : ℂ))
      (-2 * Real.pi * Complex.I * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ)) t :=
    hPhi.ofReal_comp.const_mul (-2 * Real.pi * Complex.I)
  have hExp : HasDerivAt
      (fun s => Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ s - (k : ℝ) * s : ℝ) : ℂ)))
      (Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ t - (k : ℝ) * t : ℝ) : ℂ)) *
        (-2 * Real.pi * Complex.I * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ))) t := hPhiC.cexp
  have hDPhi' : HasDerivAt (fun s => ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ))
      ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ) t :=
    ((hd2.const_mul ξ).sub_const (k : ℝ)).ofReal_comp
  have hDPhi'' : HasDerivAt (fun s => ((ξ * iteratedDeriv 2 φ s : ℝ) : ℂ))
      ((ξ * iteratedDeriv 3 φ t : ℝ) : ℂ) t :=
    (hd3.const_mul ξ).ofReal_comp
  have hPhi'C : ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPhi'
  have hPiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hTerm1 : HasDerivAt
      (fun s => Complex.I / (2 * Real.pi * ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ)))
      (-Complex.I * (2 * Real.pi * ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ)) /
        (2 * Real.pi * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ)) ^ 2) t := by
    have hDen := hDPhi'.const_mul (2 * (Real.pi : ℂ))
    have hq := (hasDerivAt_const t Complex.I).fun_div hDen
      (mul_ne_zero (mul_ne_zero (by norm_num) hPiC) hPhi'C)
    simpa using hq
  have hTerm2 : HasDerivAt
      (fun s => ((ξ * iteratedDeriv 2 φ s : ℝ) : ℂ) /
        (4 * Real.pi ^ 2 * ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ) ^ 3))
      ((((ξ * iteratedDeriv 3 φ t : ℝ) : ℂ) * (4 * Real.pi ^ 2 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 3) -
        ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ) *
          (4 * Real.pi ^ 2 * (3 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 2 * ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ)))) /
        (4 * Real.pi ^ 2 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 3) ^ 2) t := by
    have hPow : HasDerivAt (fun s => ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ) ^ 3)
        (3 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 2 * ((ξ * iteratedDeriv 2 φ t : ℝ) : ℂ)) t := by
      simpa [Nat.cast_ofNat] using hDPhi'.fun_pow 3
    have hDen := hPow.const_mul (4 * (Real.pi : ℂ) ^ 2)
    have hDenNe : (4 * (Real.pi : ℂ) ^ 2 * ((ξ * deriv φ t - (k : ℝ) : ℝ) : ℂ) ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hPiC)) (pow_ne_zero 3 hPhi'C)
    exact hDPhi''.fun_div hDen hDenNe
  have hFull := hExp.fun_mul (hTerm1.fun_sub hTerm2)
  change HasDerivAt (fun s =>
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ s - (k : ℝ) * s : ℝ) : ℂ)) *
        (Complex.I / (2 * Real.pi * ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ)) -
         ((ξ * iteratedDeriv 2 φ s : ℝ) : ℂ) /
           (4 * Real.pi ^ 2 * ((ξ * deriv φ s - (k : ℝ) : ℝ) : ℂ) ^ 3))) _ t
  convert hFull using 1
  unfold ibpG2
  push_cast at hPhi'C ⊢
  field_simp [hPhi'C, hPiC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The `k`-th spectral residual component `F_k(ξ) = ∫ t, e^{-2πi(ξ φ(t) - k t)} g₂(t, ξ, k) dt`. -/
noncomputable def residualFk (φ : ℝ → ℝ) (k : ℤ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ t - (k : ℝ) * t : ℝ) : ℂ)) *
    (ibpG2 φ k ξ t : ℂ)

/-- **Lemma 2.2 (100% Unconditional Proof):** Two-step non-stationary Poisson summation yielding
the continuous Hermitian `O(1/C₀)` spectral residual `F` with explicit `poissonK0 / C₀` bounds. -/
theorem lem_2_2_poisson_proof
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
        2 * (b - a) * (poissonK0 a b m Dmin Dmax / C₀) ^ 2 := by
  classical
  have hDmax : 0 < Dmax := by linarith
  have hDle : Dmin ≤ Dmax := by linarith
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb0 : 0 < b := lt_trans ha0 hab
  set J := symBand a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hCompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
  have hVolJ : (volume J).toReal = 2 * (b - a) := by
    have hDisj : Disjoint (Icc (-b) (-a)) (Icc a b) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    rw [show J = Icc (-b) (-a) ∪ Icc a b from rfl, measure_union hDisj measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hFinVol : volume J < ⊤ := by
    have hDisj : Disjoint (Icc (-b) (-a)) (Icc a b) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    rw [show J = Icc (-b) (-a) ∪ Icc a b from rfl, measure_union hDisj measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  set Δ := 1 / Dmin - 1 / Dmax
  set γ₀ := min (a / Dmax - (m : ℝ)) (((m : ℝ) + 1) - b / Dmin)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (one_div_le_one_div_of_le hDmin hDle)
  have hγpos : 0 < γ₀ := lt_min (by rw [sub_pos, lt_div_iff₀ hDmax]; linarith)
    (by rw [sub_pos, div_lt_iff₀ hDmin]; linarith)
  have hΔM2 : 0 ≤ Δ * bumpMr 2 := by
    have hInt := φ.int_deriv3.2
    have h0 : 0 ≤ ∫ t : ℝ, |iteratedDeriv 3 φ.φ t| := integral_nonneg fun _ => abs_nonneg _
    have h1 : 0 ≤ 2 * Δ * bumpMr 2 / C₀ := le_trans h0 hInt
    have hCpos : 0 < C₀ := by linarith
    have h2 : 0 ≤ 2 * Δ * bumpMr 2 := by
      have := mul_nonneg h1 (le_of_lt hCpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hCpos)] at this
    linarith
  have hPhi'Ge : ∀ (k : ℤ) (ξ : ℝ), ξ ∈ J → ∀ t : ℝ,
      phaseFloor m γ₀ k ≤ |ξ * deriv φ.φ t - (k : ℝ)| := fun k ξ hξ t =>
    phaseFloor_le_abs_deriv hDmin hDle ha hab hb hξ (φ.deriv_bounds t) k
  have hAbsξ : ∀ ξ ∈ J, a ≤ |ξ| ∧ |ξ| ≤ b := fun ξ hξ => by
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hg2Bound : ∀ (k : ℤ) (ξ : ℝ), ξ ∈ J → ∀ t : ℝ,
      |ibpG2 φ.φ k ξ t| ≤
        (1 / (4 * Real.pi ^ 2)) *
          (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
           3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4) := by
    intro k ξ hξ t
    unfold ibpG2
    have hdk := phaseFloor_pos m hγpos k
    have hP' := hPhi'Ge k ξ hξ t
    have hξb := (hAbsξ ξ hξ).2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi ^ 2))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |ξ * iteratedDeriv 3 φ.φ t / (ξ * deriv φ.φ t - ↑k) ^ 3 -
            3 * ξ ^ 2 * iteratedDeriv 2 φ.φ t ^ 2 / (ξ * deriv φ.φ t - ↑k) ^ 4|
        ≤ |ξ * iteratedDeriv 3 φ.φ t / (ξ * deriv φ.φ t - ↑k) ^ 3| +
          |3 * ξ ^ 2 * iteratedDeriv 2 φ.φ t ^ 2 / (ξ * deriv φ.φ t - ↑k) ^ 4| := abs_sub _ _
      _ ≤ b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
          3 * b ^ 2 * iteratedDeriv 2 φ.φ t ^ 2 / (phaseFloor m γ₀ k) ^ 4 := by
          apply add_le_add
          · rw [abs_div, abs_mul, abs_pow]
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hξb (abs_nonneg _))
              (by positivity) (pow_le_pow_left₀ (le_of_lt hdk) hP' 3)
          · have hsq2 : 0 ≤ (iteratedDeriv 2 φ.φ t) ^ 2 := sq_nonneg _
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
              abs_of_nonneg hsq2, abs_pow]
            have hξ2 : |ξ| ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hξb 2
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by norm_num)) hsq2)
              (by positivity) (pow_le_pow_left₀ (le_of_lt hdk) hP' 4)
  let Mk : ℤ → ℝ := fun k =>
    (1 / (2 * Real.pi ^ 2 * C₀)) *
      (b * Δ * bumpMr 2 / (phaseFloor m γ₀ k) ^ 3 +
       3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 / (phaseFloor m γ₀ k) ^ 4)
  have hDomInt : ∀ k : ℤ, Integrable (fun t : ℝ =>
      (1 / (4 * Real.pi ^ 2)) *
        (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
         3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) := fun k => by
    refine Integrable.const_mul ?_ _
    exact ((φ.int_deriv3.1.const_mul b).div_const _).add
      ((φ.int_deriv2_sq.1.const_mul (3 * b ^ 2)).div_const _)
  have hDomIntLe : ∀ k : ℤ,
      (∫ t : ℝ, (1 / (4 * Real.pi ^ 2)) *
        (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
         3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) ≤ Mk k := by
    intro k
    have hdk := phaseFloor_pos m hγpos k
    rw [integral_const_mul, integral_add ((φ.int_deriv3.1.const_mul b).div_const _)
      ((φ.int_deriv2_sq.1.const_mul (3 * b ^ 2)).div_const _),
      integral_div, integral_div, integral_const_mul, integral_const_mul]
    have h1 := φ.int_deriv3.2
    have h2 := φ.int_deriv2_sq.2
    dsimp only [Mk]
    calc (1 / (4 * Real.pi ^ 2)) *
          (b * (∫ t, |iteratedDeriv 3 φ.φ t|) / (phaseFloor m γ₀ k) ^ 3 +
           3 * b ^ 2 * (∫ t, (iteratedDeriv 2 φ.φ t) ^ 2) / (phaseFloor m γ₀ k) ^ 4)
        ≤ (1 / (4 * Real.pi ^ 2)) *
          (b * (2 * Δ * bumpMr 2 / C₀) / (phaseFloor m γ₀ k) ^ 3 +
           3 * b ^ 2 * (2 * Δ ^ 2 * (bumpMr 1) ^ 2 / C₀) / (phaseFloor m γ₀ k) ^ 4) := by
          gcongr
      _ = (1 / (2 * Real.pi ^ 2 * C₀)) *
          (b * Δ * bumpMr 2 / (phaseFloor m γ₀ k) ^ 3 +
           3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 / (phaseFloor m γ₀ k) ^ 4) := by ring
  have hFkNorm : ∀ (k : ℤ) (ξ : ℝ), ξ ∈ J → ‖residualFk φ.φ k ξ‖ ≤ Mk k := by
    intro k ξ hξ
    unfold residualFk
    have hNormLe : ∀ t : ℝ,
        ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
          (ibpG2 φ.φ k ξ t : ℂ)‖ ≤
        (1 / (4 * Real.pi ^ 2)) *
          (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
           3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4) := fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hExp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
        have hEq : -2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
            (((-2 * Real.pi * (ξ * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hEq, Complex.norm_exp_ofReal_mul_I]
      rw [hExp1, one_mul]
      exact hg2Bound k ξ hξ t
    exact le_trans (norm_integral_le_of_norm_le (hDomInt k) (Filter.Eventually.of_forall hNormLe))
      (hDomIntLe k)
  have hFkCont : ∀ k : ℤ, ContinuousOn (residualFk φ.φ k) J := by
    intro k
    have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
    have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
    have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
    have hIntegrandCont : ∀ t : ℝ, ContinuousOn (fun ξ =>
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
          (ibpG2 φ.φ k ξ t : ℂ)) J := by
      intro t
      have hPhi'Ne : ∀ ξ ∈ J, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun ξ hξ =>
        abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
      have hExpC : ContinuousOn (fun ξ =>
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) J := by
        apply Continuous.continuousOn
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).sub continuous_const)))
      have hg2C : ContinuousOn (fun ξ => ibpG2 φ.φ k ξ t) J := by
        unfold ibpG2
        refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact (continuousOn_id.mul continuousOn_const).div
            (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow 3)
            (fun ξ hξ => pow_ne_zero 3 (hPhi'Ne ξ hξ))
        · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const).div
            (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow 4)
            (fun ξ hξ => pow_ne_zero 4 (hPhi'Ne ξ hξ))
      exact hExpC.mul (Complex.continuous_ofReal.comp_continuousOn hg2C)
    have hMeas : ∀ ξ ∈ J, AEStronglyMeasurable (fun t =>
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
          (ibpG2 φ.φ k ξ t : ℂ)) volume := by
      intro ξ hξ
      have hPhi'Ne : ∀ t : ℝ, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
        abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
      have hC : Continuous (fun t =>
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k ξ t : ℂ)) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))).mul ?_
        apply Complex.continuous_ofReal.comp
        unfold ibpG2
        refine continuous_const.mul (Continuous.sub ?_ ?_)
        · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
            (fun t => pow_ne_zero 3 (hPhi'Ne t))
        · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
            (fun t => pow_ne_zero 4 (hPhi'Ne t))
      exact hC.aestronglyMeasurable
    refine continuousOn_of_dominated (bound := fun t =>
      (1 / (4 * Real.pi ^ 2)) *
        (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
         3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4))
      hMeas ?_ (hDomInt k) (Filter.Eventually.of_forall hIntegrandCont)
    intro ξ hξ
    refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hExp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
      have hEq : -2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
          (((-2 * Real.pi * (ξ * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hExp1, one_mul]
    exact hg2Bound k ξ hξ t
  obtain ⟨hSum3, hLe3⟩ := tsum_inv_phaseFloor_pow m hγpos (p := 3) (Or.inl rfl)
  obtain ⟨hSum4, hLe4⟩ := tsum_inv_phaseFloor_pow m hγpos (p := 4) (Or.inr rfl)
  have hMkSum : Summable Mk ∧ (∑' k : ℤ, Mk k) ≤ poissonK0 a b m Dmin Dmax / C₀ := by
    have hEqMk : Mk = fun k =>
        ((1 / (2 * Real.pi ^ 2 * C₀)) * (b * Δ * bumpMr 2)) * (1 / (phaseFloor m γ₀ k) ^ 3) +
        ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * (1 / (phaseFloor m γ₀ k) ^ 4) := by
      ext k; dsimp only [Mk]; ring
    rw [hEqMk]
    have hS1 := hSum3.mul_left ((1 / (2 * Real.pi ^ 2 * C₀)) * (b * Δ * bumpMr 2))
    have hS2 := hSum4.mul_left ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2))
    refine ⟨hS1.add hS2, ?_⟩
    rw [hS1.tsum_add hS2, tsum_mul_left, tsum_mul_left]
    have hC1 : 0 ≤ (1 / (2 * Real.pi ^ 2 * C₀)) * (b * Δ * bumpMr 2) := by
      have : b * Δ * bumpMr 2 = b * (Δ * bumpMr 2) := by ring
      rw [this]; exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt hb0) hΔM2)
    have hC2 : 0 ≤ (1 / (2 * Real.pi ^ 2 * C₀)) * (3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2) := by positivity
    calc ((1 / (2 * Real.pi ^ 2 * C₀)) * (b * Δ * bumpMr 2)) * (∑' k : ℤ, 1 / phaseFloor m γ₀ k ^ 3) +
         ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * (∑' k : ℤ, 1 / phaseFloor m γ₀ k ^ 4)
        ≤ ((1 / (2 * Real.pi ^ 2 * C₀)) * (b * Δ * bumpMr 2)) * ((4 * (m : ℝ) + 3) / γ₀ ^ 3 + 4) +
          ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * b ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * ((4 * (m : ℝ) + 3) / γ₀ ^ 4 + 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hLe3 hC1) (mul_le_mul_of_nonneg_left hLe4 hC2)
      _ = poissonK0 a b m Dmin Dmax / C₀ := by
          unfold poissonK0; dsimp only [Δ, γ₀]; ring
  let F : ℝ → ℂ := fun ξ => ∑' k : ℤ, residualFk φ.φ k ξ
  have hFCont : ContinuousOn F J := by
    have hUnif : TendstoUniformlyOn (fun s : Finset ℤ => fun ξ => ∑ k ∈ s, residualFk φ.φ k ξ) F atTop J :=
      tendstoUniformlyOn_tsum hMkSum.1 (fun k ξ hξ => hFkNorm k ξ hξ)
    have hEv : ∀ᶠ (s : Finset ℤ) in atTop, ContinuousOn (fun ξ => ∑ k ∈ s, residualFk φ.φ k ξ) J :=
      Filter.Eventually.of_forall fun s => continuousOn_finsetSum s fun k _ => hFkCont k
    exact hUnif.continuousOn hEv.frequently
  have hFHerm : ∀ ξ ∈ J, F (-ξ) = starRingEnd ℂ (F ξ) := by
    intro ξ hξ
    have hFkSym : ∀ k : ℤ, residualFk φ.φ (-k) (-ξ) = starRingEnd ℂ (residualFk φ.φ k ξ) := by
      intro k
      unfold residualFk
      rw [← integral_conj]
      congr 1; ext t
      have hG2Sym : ibpG2 φ.φ (-k) (-ξ) t = ibpG2 φ.φ k ξ t := by
        unfold ibpG2
        push_cast
        have h3 : (-ξ * deriv φ.φ t - -(k : ℝ)) ^ 3 = -((ξ * deriv φ.φ t - (k : ℝ)) ^ 3) := by ring
        have h4 : (-ξ * deriv φ.φ t - -(k : ℝ)) ^ 4 = (ξ * deriv φ.φ t - (k : ℝ)) ^ 4 := by ring
        have hNum1 : -ξ * iteratedDeriv 3 φ.φ t = -(ξ * iteratedDeriv 3 φ.φ t) := by ring
        have hNum2 : 3 * (-ξ) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 =
            3 * ξ ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 := by ring
        rw [h3, h4, hNum1, neg_div_neg_eq, hNum2]
      rw [hG2Sym, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    dsimp only [F]
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    simp only [Equiv.neg_apply, hFkSym]
    exact (Complex.conjCLE.map_tsum).symm
  have hFNorm : ∀ ξ ∈ J, ‖F ξ‖ ≤ poissonK0 a b m Dmin Dmax / C₀ := by
    intro ξ hξ
    have hSumξ : Summable (fun k : ℤ => residualFk φ.φ k ξ) :=
      Summable.of_norm_bounded hMkSum.1 (fun k => hFkNorm k ξ hξ)
    calc ‖F ξ‖ ≤ ∑' k : ℤ, ‖residualFk φ.φ k ξ‖ := norm_tsum_le_tsum_norm hSumξ.norm
      _ ≤ ∑' k : ℤ, Mk k := hSumξ.norm.tsum_le_tsum (fun k => hFkNorm k ξ hξ) hMkSum.1
      _ ≤ poissonK0 a b m Dmin Dmax / C₀ := hMkSum.2
  have hFL2 : (∫ ξ in J, ‖F ξ‖ ^ 2) ≤ 2 * (b - a) * (poissonK0 a b m Dmin Dmax / C₀) ^ 2 := by
    have hIntF2 : IntegrableOn (fun ξ => ‖F ξ‖ ^ 2) J :=
      (hFCont.norm.pow 2).integrableOn_compact hCompJ
    have hMono := setIntegral_mono_on hIntF2 (integrableOn_const (hs := hFinVol.ne))
      hMeasJ (fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hFNorm ξ hξ) 2)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hVolJ] at hMono
    exact hMono
  have hDistRep : ∀ ψ : ℝ → ℂ, IsSmoothCompactSupportIn (symBandOpen a b) ψ →
      deltaHatEval1D (Set.range (fun n : ℤ => φ.φ n)) ψ = ∫ ξ in J, ψ ξ * F ξ := by
    intro ψ ⟨hψCD, hψSupp, hψSub⟩
    let h : ℝ → ℂ := fun t => 𝓕 ψ (φ.φ t)
    have hψInt : Integrable ψ := hψCD.continuous.integrable_of_hasCompactSupport hψSupp
    have hContFψ : Continuous (𝓕 ψ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hψInt
    have hContH : Continuous h := hContFψ.comp φ.smooth.continuous
    obtain ⟨Cψ, hCψ0, hFψDecay⟩ := fourier_decay_sq_of_smooth_compact hψCD hψSupp
    have hPhiLin : ∀ t : ℝ, (1 / Dmax) * |t| ≤ |φ.φ t| := by
      intro t
      rcases le_or_gt 0 t with ht | ht
      · have hDiff : φ.φ t - φ.φ 0 = ∫ τ in (0 : ℝ)..t, deriv φ.φ τ := by
          symm
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ => (φ.smooth.differentiable (by simp) τ).hasDerivAt)
            ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 t)
        have hLo := intervalIntegral.integral_mono_on ht intervalIntegrable_const
          ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 t)
          (fun τ _ => (φ.deriv_bounds τ).1)
        rw [φ.zero_eq, sub_zero] at hDiff
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hLo
        have hpos : 0 ≤ φ.φ t := by linarith [show 0 ≤ t * (1 / Dmax) by positivity]
        rw [abs_of_nonneg ht, abs_of_nonneg hpos]; linarith
      · have hDiff : φ.φ (-t) - φ.φ 0 = ∫ τ in (0 : ℝ)..(-t), deriv φ.φ τ := by
          symm
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ => (φ.smooth.differentiable (by simp) τ).hasDerivAt)
            ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (-t))
        have hLo := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ -t) intervalIntegrable_const
          ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (-t))
          (fun τ _ => (φ.deriv_bounds τ).1)
        rw [φ.zero_eq, sub_zero, φ.odd] at hDiff
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hLo
        have hneg : φ.φ t ≤ 0 := by
          have hnn : 0 ≤ (-t) * (1 / Dmax) := mul_nonneg (by linarith) (by positivity)
          linarith
        rw [abs_of_neg ht, abs_of_nonpos hneg]; linarith
    have hMaxPos : 0 < max (1 : ℝ) (Dmax ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hDecayH : ∀ t : ℝ, ‖h t‖ ≤ (Cψ * max (1 : ℝ) (Dmax ^ 2)) / (1 + t ^ 2) := by
      intro t
      have h1 := hFψDecay (φ.φ t)
      have h2 := hPhiLin t
      have hSq : (1 / Dmax) ^ 2 * t ^ 2 ≤ (φ.φ t) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, sq_abs, sq_abs] at this; exact this
      have hDen : (1 + t ^ 2) / max (1 : ℝ) (Dmax ^ 2) ≤ 1 + (φ.φ t) ^ 2 := by
        rw [div_le_iff₀ hMaxPos]
        have hA : (1 : ℝ) ≤ max 1 (Dmax ^ 2) := le_max_left _ _
        have hB : Dmax ^ 2 ≤ max 1 (Dmax ^ 2) := le_max_right _ _
        have hC : t ^ 2 ≤ Dmax ^ 2 * (φ.φ t) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hSq (show 0 ≤ Dmax ^ 2 by positivity)
          have hEq : Dmax ^ 2 * ((1 / Dmax) ^ 2 * t ^ 2) = t ^ 2 := by field_simp [ne_of_gt hDmax]
          linarith
        nlinarith
      calc ‖h t‖ ≤ Cψ / (1 + (φ.φ t) ^ 2) := h1
        _ ≤ Cψ / ((1 + t ^ 2) / max (1 : ℝ) (Dmax ^ 2)) :=
            div_le_div_of_nonneg_left hCψ0 (by positivity) hDen
        _ = (Cψ * max (1 : ℝ) (Dmax ^ 2)) / (1 + t ^ 2) := by
            rw [div_div_eq_mul_div]
    have hBigOH : h =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨Cψ * max (1 : ℝ) (Dmax ^ 2), ?_⟩
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨(Metric.closedBall (0 : ℝ) 1)ᶜ, closedBall_compl_mem_cocompact 1, fun t ht => ?_⟩
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
      have htpos : 0 < |t| := lt_trans zero_lt_one ht
      have ht2pos : 0 < t ^ 2 := by rw [← sq_abs t]; positivity
      have hRpow : ‖|t| ^ (-(2 : ℝ))‖ = 1 / t ^ 2 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), Real.rpow_neg (abs_nonneg t),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, one_div]
      rw [hRpow, mul_one_div]
      exact le_trans (hDecayH t) (div_le_div_of_nonneg_left (mul_nonneg hCψ0 (le_of_lt hMaxPos)) ht2pos (by linarith))
    have hIntH : Integrable h := by
      have hIntInv : Integrable (fun t : ℝ => (Cψ * max (1 : ℝ) (Dmax ^ 2)) * (1 + t ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.const_mul _
      exact hIntInv.mono' hContH.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
        simpa [div_eq_mul_inv] using hDecayH t)
    have hModeEq : ∀ k : ℤ, 𝓕 h (-(k : ℝ)) = ∫ ξ in J, ψ ξ * residualFk φ.φ k ξ := by
      intro k
      obtain ⟨Rseq, hRtop, hRmid⟩ := φ.midpoint_seq
      have hψSuppJ : tsupport ψ ⊆ J := Subset.trans hψSub (by
        intro x hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
        · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩)
      have hFψOnJ : ∀ y : ℝ, 𝓕 ψ y = ∫ ξ in J, ψ ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * y : ℝ) : ℂ)) := by
        intro y
        rw [Real.fourier_real_eq_integral_exp_smul]
        symm
        rw [← MeasureTheory.integral_indicator hMeasJ]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        by_cases hmem : ξ ∈ J
        · rw [Set.indicator_of_mem hmem]; simp only [smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring
        · rw [Set.indicator_of_notMem hmem]
          have hz : ψ ξ = 0 := by
            by_contra hne; exact hmem (hψSuppJ (subset_tsupport ψ hne))
          simp [hz]
      have hLimLHS : Tendsto (fun j : ℕ =>
          ∫ t in (-(Rseq j))..(Rseq j),
            h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ)))
          atTop (𝓝 (𝓕 h (-(k : ℝ)))) := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        have hEqIntegrand : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * -(k : ℝ)) * Complex.I) • h t) =
            (fun t : ℝ => h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) := by
          ext t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
        rw [hEqIntegrand]
        have hIntProd : Integrable (fun t : ℝ => h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) := by
          refine hIntH.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
          · exact (hContH.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
          · rw [norm_mul]
            have hE1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))‖ = 1 := by
              have hEq : (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ) : ℂ) =
                  (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [hEq, Complex.norm_exp_ofReal_mul_I]
            rw [hE1, mul_one]
        exact intervalIntegral_tendsto_integral hIntProd (tendsto_neg_atTop_atBot.comp hRtop) hRtop
      let χk : ℝ → ℂ := fun ξ =>
        if ξ ∈ J then Complex.I * ψ ξ / (2 * Real.pi * ((ξ * (1 / dmin) - (k : ℝ) : ℝ) : ℂ)) else 0
      have hχkCD : ContDiff ℝ (⊤ : ℕ∞) χk := by
        rw [contDiff_iff_contDiffAt]
        intro ξ₀
        by_cases hmem : ξ₀ ∈ symBandOpen a b
        · have hOpen : IsOpen (symBandOpen a b) := isOpen_Ioo.union isOpen_Ioo
          have hSubJ : symBandOpen a b ⊆ J := fun x hx => by
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
            · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
          have hDenNe : ξ₀ * (1 / dmin) - (k : ℝ) ≠ 0 := by
            have h1 : 1 / Dmax ≤ 1 / dmin := one_div_le_one_div_of_le (by linarith) (le_trans hd₂ hd₃)
            have h2 : 1 / dmin ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin hd₁
            exact abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k)
              (phaseFloor_le_abs_deriv hDmin hDle ha hab hb (hSubJ hmem) ⟨h1, h2⟩ k))
          have hNumCD : ContDiffAt ℝ (⊤ : ℕ∞) (fun ξ => Complex.I * ψ ξ) ξ₀ :=
            contDiffAt_const.mul hψCD.contDiffAt
          have hDenCD : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun ξ => (2 * (Real.pi : ℂ)) * ((ξ * (1 / dmin) - (k : ℝ) : ℝ) : ℂ)) ξ₀ :=
            contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀
              ((contDiffAt_id.mul contDiffAt_const).sub contDiffAt_const))
          have hDenNeC : (2 * (Real.pi : ℂ)) * ((ξ₀ * (1 / dmin) - (k : ℝ) : ℝ) : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
              (Complex.ofReal_ne_zero.mpr hDenNe)
          have hInvCD : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun ξ => ((2 * (Real.pi : ℂ)) * ((ξ * (1 / dmin) - (k : ℝ) : ℝ) : ℂ))⁻¹) ξ₀ :=
            ((contDiffAt_inv ℝ hDenNeC).comp ξ₀ hDenCD)
          have hCD : ContDiffAt ℝ (⊤ : ℕ∞) (fun ξ =>
              Complex.I * ψ ξ / (2 * (Real.pi : ℂ) * ((ξ * (1 / dmin) - (k : ℝ) : ℝ) : ℂ))) ξ₀ := by
            simpa [div_eq_mul_inv] using hNumCD.mul hInvCD
          refine hCD.congr_of_eventuallyEq ?_
          filter_upwards [hOpen.mem_nhds hmem] with ξ hξ
          dsimp only [χk]
          exact ite_eq_left_iff.mpr fun h => (h (hSubJ hξ)).elim
        · have hNotSupp : ξ₀ ∉ tsupport ψ := fun h => hmem (hψSub h)
          have hOpenCompl : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
          refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [hOpenCompl.mem_nhds hNotSupp] with ξ hξ
          have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
          dsimp only [χk]
          split_ifs <;> simp [hψ0]
      have hχkSupp : HasCompactSupport χk := by
        refine HasCompactSupport.of_support_subset_isCompact hψSupp.isCompact ?_
        intro ξ hξ
        by_contra hnot
        have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hξ
        dsimp only [χk]
        split_ifs <;> simp [hψ0]
      have hBdyLim : Tendsto (fun j : ℕ =>
          ∫ ξ in J, ψ ξ * (ibpU φ.φ k ξ (Rseq j) - ibpU φ.φ k ξ (-(Rseq j)))) atTop (𝓝 0) := by
        have hBdyEq : ∀ j : ℕ,
            (∫ ξ in J, ψ ξ * (ibpU φ.φ k ξ (Rseq j) - ibpU φ.φ k ξ (-(Rseq j)))) =
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 χk (φ.φ (Rseq j)) -
            Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 χk (-(φ.φ (Rseq j))) := by
          intro j
          obtain ⟨hdPos, hdNeg, hddPos, hddNeg⟩ := hRmid j
          have hFχ : ∀ y : ℝ, 𝓕 χk y = ∫ ξ in J, χk ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * y : ℝ) : ℂ)) := by
            intro y
            rw [Real.fourier_real_eq_integral_exp_smul]
            symm
            rw [← MeasureTheory.integral_indicator hMeasJ]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            by_cases hmem : ξ ∈ J
            · rw [Set.indicator_of_mem hmem]; simp only [smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring
            · rw [Set.indicator_of_notMem hmem]; dsimp only [χk]; rw [ite_eq_right_iff.mpr fun h => (hmem h).elim]; simp
          rw [hFχ (φ.φ (Rseq j)), hFχ (-(φ.φ (Rseq j)))]
          have hIntχ : ∀ y : ℝ, IntegrableOn (fun ξ => χk ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * y : ℝ) : ℂ))) J :=
            fun y => (hχkCD.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).continuousOn.integrableOn_compact hCompJ
          rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
            ((hIntχ _).const_mul _) ((hIntχ _).const_mul _)]
          refine setIntegral_congr_fun hMeasJ fun ξ hξ => ?_
          unfold ibpU
          rw [hdPos, hdNeg, hddPos, hddNeg, φ.odd (Rseq j)]
          simp only [mul_zero, Complex.ofReal_zero, zero_div, sub_zero]
          dsimp only [χk]; rw [ite_eq_left_iff.mpr fun h => (h hξ).elim]
          have hE1 : Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ (Rseq j) - (k : ℝ) * Rseq j : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ (Rseq j) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hE2 : Complex.exp (-2 * Real.pi * Complex.I * ((ξ * -φ.φ (Rseq j) - (k : ℝ) * -Rseq j : ℝ) : ℂ)) =
              Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * -φ.φ (Rseq j) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hE1, hE2]; ring
        simp_rw [hBdyEq]
        have hPhiTop : Tendsto (fun j => φ.φ (Rseq j)) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun B => ?_
          obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hRtop (max 0 (B * Dmax))
          refine ⟨N, fun j hj => ?_⟩
          have hRj := hN j hj
          have hRj0 : 0 ≤ Rseq j := le_trans (le_max_left _ _) hRj
          have hPhiPos : 0 ≤ φ.φ (Rseq j) := by rw [← φ.zero_eq]; exact φ.strictMono.monotone hRj0
          have hL := hPhiLin (Rseq j)
          rw [abs_of_nonneg hRj0, abs_of_nonneg hPhiPos] at hL
          have hB : B ≤ (1 / Dmax) * Rseq j := by
            have := le_trans (le_max_right 0 (B * Dmax)) hRj
            rw [one_div_mul_eq_div, le_div_iff₀ hDmax]; exact this
          linarith
        have hF0 := fourier_tendsto_zero_of_smooth_compact hχkCD hχkSupp
        have hLim1 : Tendsto (fun j => Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) *
            𝓕 χk (φ.φ (Rseq j))) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun j => ?_)
            (by simpa [norm_zero] using (hF0.comp (tendsto_cocompact_of_tendsto_atTop hPhiTop)).norm)
          rw [norm_mul]
          have hE1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ))‖ = 1 := by
            have hEq : (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ) : ℂ) =
                (((2 * Real.pi * ((k : ℝ) * Rseq j) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hEq, Complex.norm_exp_ofReal_mul_I]
          rw [hE1, one_mul]
        have hLim2 : Tendsto (fun j => Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) *
            𝓕 χk (-(φ.φ (Rseq j)))) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun j => ?_)
            (by simpa [norm_zero] using (hF0.comp (tendsto_cocompact_of_tendsto_atBot
              (tendsto_neg_atTop_atBot.comp hPhiTop))).norm)
          rw [norm_mul]
          have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ))‖ = 1 := by
            have hEq : (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ) : ℂ) =
                (((-2 * Real.pi * ((k : ℝ) * Rseq j) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hEq, Complex.norm_exp_ofReal_mul_I]
          rw [hE1, one_mul]
        simpa [sub_zero] using hLim1.sub hLim2
      -- Helper: continuity on `J` of `ξ ↦ ∫ t in (-R)..R, e^{-2πi Φ} g₂(t, ξ, k)` for any `R ≥ 0`:
      have hTruncCont : ∀ R : ℝ, 0 ≤ R → ContinuousOn (fun ξ =>
          ∫ t in (-R)..R, Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k ξ t : ℂ)) J := by
        intro R hR
        have hEqInt : (fun ξ => ∫ t in (-R)..R,
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k ξ t : ℂ)) =
          (fun ξ => ∫ t in Ioc (-R) R,
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k ξ t : ℂ)) :=
          funext fun ξ => intervalIntegral.integral_of_le (by linarith)
        rw [hEqInt]
        have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
        have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
        have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
        refine continuousOn_of_dominated (bound := fun t =>
          (1 / (4 * Real.pi ^ 2)) *
            (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
             3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) ?_ ?_
          (hDomInt k).integrableOn ?_
        · intro ξ hξ
          have hP'Ne : ∀ t : ℝ, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
            abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
          have hC : Continuous (fun t =>
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k ξ t : ℂ)) := by
            refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))).mul ?_
            apply Complex.continuous_ofReal.comp; unfold ibpG2
            refine continuous_const.mul (Continuous.sub ?_ ?_)
            · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
                (fun t => pow_ne_zero 3 (hP'Ne t))
            · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
                (fun t => pow_ne_zero 4 (hP'Ne t))
          exact hC.aestronglyMeasurable
        · intro ξ hξ
          refine Filter.Eventually.of_forall fun t => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
            have hEq : -2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
                (((-2 * Real.pi * (ξ * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hEq, Complex.norm_exp_ofReal_mul_I]
          rw [hE1, one_mul]; exact hg2Bound k ξ hξ t
        · refine Filter.Eventually.of_forall fun t => ?_
          have hP'Ne : ∀ ξ ∈ J, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun ξ hξ =>
            abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
          refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_id.mul continuous_const).sub continuous_const)))).continuousOn.mul ?_
          apply Complex.continuous_ofReal.comp_continuousOn; unfold ibpG2
          refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
          · exact (continuousOn_id.mul continuousOn_const).div
              (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow 3)
              (fun ξ hξ => pow_ne_zero 3 (hP'Ne ξ hξ))
          · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const).div
              (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow 4)
              (fun ξ hξ => pow_ne_zero 4 (hP'Ne ξ hξ))
      have hResLim : Tendsto (fun j : ℕ =>
          ∫ ξ in J, ψ ξ * ∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k ξ t : ℂ))
          atTop (𝓝 (∫ ξ in J, ψ ξ * residualFk φ.φ k ξ)) := by
        have hBoundInt : IntegrableOn (fun ξ => ‖ψ ξ‖ * Mk k) J :=
          (hψCD.continuous.norm.mul continuous_const).continuousOn.integrableOn_compact hCompJ
        refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖ψ ξ‖ * Mk k)
          ?_ ?_ hBoundInt ?_
        · filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
          exact (hψCD.continuous.continuousOn.mul (hTruncCont (Rseq j) hj)).aestronglyMeasurable hMeasJ
        · filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
          refine (ae_restrict_iff' hMeasJ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
          have hIntDom : IntegrableOn (fun t =>
              (1 / (4 * Real.pi ^ 2)) *
                (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
                 3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) (Ioc (-(Rseq j)) (Rseq j)) :=
            (hDomInt k).integrableOn
          have hLe1 : ‖∫ t in Ioc (-(Rseq j)) (Rseq j),
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k ξ t : ℂ)‖ ≤
              ∫ t in Ioc (-(Rseq j)) (Rseq j),
                (1 / (4 * Real.pi ^ 2)) *
                  (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
                   3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4) := by
            refine norm_integral_le_of_norm_le hIntDom (Filter.Eventually.of_forall fun t => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
              have hEq : -2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
                  (((-2 * Real.pi * (ξ * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [hEq, Complex.norm_exp_ofReal_mul_I]
            rw [hE1, one_mul]; exact hg2Bound k ξ hξ t
          have hLe2 : (∫ t in Ioc (-(Rseq j)) (Rseq j),
              (1 / (4 * Real.pi ^ 2)) *
                (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
                 3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) ≤
              (∫ t : ℝ, (1 / (4 * Real.pi ^ 2)) *
                (b * |iteratedDeriv 3 φ.φ t| / (phaseFloor m γ₀ k) ^ 3 +
                 3 * b ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor m γ₀ k) ^ 4)) :=
            setIntegral_le_integral (hDomInt k) (Filter.Eventually.of_forall fun t => by
              have := phaseFloor_pos m hγpos k; positivity)
          exact le_trans (le_trans hLe1 hLe2) (hDomIntLe k)
        · refine (ae_restrict_iff' hMeasJ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
          refine tendsto_const_nhds.mul ?_
          have hIntG2 : Integrable (fun t =>
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k ξ t : ℂ)) := by
            have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
            have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
            have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
            have hP'Ne : ∀ t : ℝ, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
              abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
            have hC : Continuous (fun t =>
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                  (ibpG2 φ.φ k ξ t : ℂ)) := by
              refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))).mul ?_
              apply Complex.continuous_ofReal.comp; unfold ibpG2
              refine continuous_const.mul (Continuous.sub ?_ ?_)
              · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
                  (fun t => pow_ne_zero 3 (hP'Ne t))
              · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
                  (fun t => pow_ne_zero 4 (hP'Ne t))
            exact (hDomInt k).mono' hC.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
                have hEq : -2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
                    (((-2 * Real.pi * (ξ * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
                rw [hEq, Complex.norm_exp_ofReal_mul_I]
              rw [hE1, one_mul]; exact hg2Bound k ξ hξ t)
          exact intervalIntegral_tendsto_integral hIntG2 (tendsto_neg_atTop_atBot.comp hRtop) hRtop
      have hEvEq : ∀ᶠ j in atTop,
          (∫ t in (-(Rseq j))..(Rseq j),
            h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
          (∫ ξ in J, ψ ξ * (ibpU φ.φ k ξ (Rseq j) - ibpU φ.φ k ξ (-(Rseq j)))) +
          (∫ ξ in J, ψ ξ * ∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k ξ t : ℂ)) := by
        filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
        have hFub : (∫ t in (-(Rseq j))..(Rseq j),
              h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
            ∫ ξ in J, ψ ξ * ∫ t in (-(Rseq j))..(Rseq j),
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
          rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
          simp_rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
          have hSwap : (∫ t in Ioc (-(Rseq j)) (Rseq j),
              ∫ ξ in J, ψ ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) =
            ∫ ξ in J, ∫ t in Ioc (-(Rseq j)) (Rseq j),
              ψ ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
            refine MeasureTheory.integral_integral_swap ?_
            have hCProd : Continuous (fun p : ℝ × ℝ =>
                ψ p.2 * Complex.exp (-2 * Real.pi * Complex.I * ((p.2 * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ))) :=
              (hψCD.continuous.comp continuous_snd).mul
                (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  ((continuous_snd.mul (φ.smooth.continuous.comp continuous_fst)).sub
                    (continuous_const.mul continuous_fst)))))
            have hCompProd : IsCompact (Icc (-(Rseq j)) (Rseq j) ×ˢ J) := isCompact_Icc.prod hCompJ
            have hIntOn : IntegrableOn (fun p : ℝ × ℝ =>
                ψ p.2 * Complex.exp (-2 * Real.pi * Complex.I * ((p.2 * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ)))
                (Icc (-(Rseq j)) (Rseq j) ×ˢ J) (volume.prod volume) :=
              hCProd.continuousOn.integrableOn_compact hCompProd
            have hSub : Ioc (-(Rseq j)) (Rseq j) ×ˢ J ⊆ Icc (-(Rseq j)) (Rseq j) ×ˢ J :=
              prod_mono Ioc_subset_Icc_self Subset.rfl
            have hIntProd : Integrable (fun p : ℝ × ℝ =>
                ψ p.2 * Complex.exp (-2 * Real.pi * Complex.I * ((p.2 * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ)))
                ((volume.prod volume).restrict (Ioc (-(Rseq j)) (Rseq j) ×ˢ J)) :=
              hIntOn.mono_set hSub
            rwa [← Measure.prod_restrict] at hIntProd
          have hLHS_rew : (∫ t in Ioc (-(Rseq j)) (Rseq j),
              h t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
            ∫ t in Ioc (-(Rseq j)) (Rseq j),
              ∫ ξ in J, ψ ξ * Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
            dsimp only [h]
            rw [hFψOnJ (φ.φ t), ← integral_mul_const]
            refine setIntegral_congr_fun hMeasJ fun ξ _ => ?_
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [hLHS_rew, hSwap]
          refine setIntegral_congr_fun hMeasJ fun ξ _ => ?_
          rw [integral_const_mul]
        rw [hFub]
        have hIBP : ∀ ξ ∈ J,
            (∫ t in (-(Rseq j))..(Rseq j),
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) =
            (ibpU φ.φ k ξ (Rseq j) - ibpU φ.φ k ξ (-(Rseq j))) +
            (∫ t in (-(Rseq j))..(Rseq j),
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k ξ t : ℂ)) := by
          intro ξ hξ
          have hP'Ne : ∀ t : ℝ, ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
            abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
          have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
          have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
          have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
          have hC1 : Continuous (fun t =>
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))
          have hC2 : Continuous (fun t =>
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k ξ t : ℂ)) := by
            refine hC1.mul (Complex.continuous_ofReal.comp ?_)
            unfold ibpG2
            refine continuous_const.mul (Continuous.sub ?_ ?_)
            · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
                (fun t => pow_ne_zero 3 (hP'Ne t))
            · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
                (fun t => pow_ne_zero 4 (hP'Ne t))
          have hEqSub : (fun t => Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (1 - (ibpG2 φ.φ k ξ t : ℂ))) =
              (fun t => Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) -
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                  (ibpG2 φ.φ k ξ t : ℂ)) := by ext t; ring
          have hIntSub : IntervalIntegrable (fun t =>
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (1 - (ibpG2 φ.φ k ξ t : ℂ))) volume (-(Rseq j)) (Rseq j) := by
            rw [hEqSub]; exact (hC1.sub hC2).intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j)
          have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hasDerivAt_ibpU φ.smooth k ξ t (hP'Ne t)) hIntSub
          rw [hEqSub, intervalIntegral.integral_sub
            (hC1.intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j))
            (hC2.intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j))] at hFTC
          linear_combination hFTC
        have hIntA : IntegrableOn (fun ξ => ψ ξ * (ibpU φ.φ k ξ (Rseq j) - ibpU φ.φ k ξ (-(Rseq j)))) J := by
          have hP'Ne : ∀ (t : ℝ) (ξ : ℝ), ξ ∈ J → ξ * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t ξ hξ =>
            abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos m hγpos k) (hPhi'Ge k ξ hξ t))
          have hUC : ∀ t : ℝ, ContinuousOn (fun ξ => ibpU φ.φ k ξ t) J := fun t => by
            unfold ibpU
            refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_id.mul continuous_const).sub continuous_const)))).continuousOn.mul (ContinuousOn.sub ?_ ?_)
            · exact continuousOn_const.div (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)))
                (fun ξ hξ => mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
                  (Complex.ofReal_ne_zero.mpr (hP'Ne t ξ hξ)))
            · exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul continuousOn_const)).div
                (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
                  ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)).pow 3))
                (fun ξ hξ => mul_ne_zero (mul_ne_zero (by norm_num)
                  (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))))
                  (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hP'Ne t ξ hξ))))
          exact (hψCD.continuous.continuousOn.mul ((hUC _).sub (hUC _))).integrableOn_compact hCompJ
        have hIntB : IntegrableOn (fun ξ => ψ ξ * ∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k ξ t : ℂ)) J :=
          (hψCD.continuous.continuousOn.mul (hTruncCont (Rseq j) hj)).integrableOn_compact hCompJ
        rw [← integral_add hIntA hIntB]
        refine setIntegral_congr_fun hMeasJ fun ξ hξ => ?_
        rw [hIBP ξ hξ, mul_add]
      have hLimRHS := hBdyLim.add hResLim
      rw [zero_add] at hLimRHS
      exact tendsto_nhds_unique hLimLHS (hLimRHS.congr' (hEvEq.mono fun _ h => h.symm))
    have hψBound : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ ξ ∈ J, ‖ψ ξ‖ ≤ Mψ := by
      obtain ⟨Mψ, hMψ⟩ := hCompJ.exists_bound_of_continuousOn hψCD.continuous.continuousOn
      exact ⟨max Mψ 0, le_max_right _ _, fun ξ hξ => le_trans (hMψ ξ hξ) (le_max_left _ _)⟩
    obtain ⟨Mψ, hMψ0, hψLe⟩ := hψBound
    have hModeNorm : ∀ k : ℤ, ‖∫ ξ in J, ψ ξ * residualFk φ.φ k ξ‖ ≤ 2 * (b - a) * Mψ * Mk k := by
      intro k
      have hIntConst : IntegrableOn (fun _ : ℝ => Mψ * Mk k) J :=
        integrableOn_const (hs := hFinVol.ne)
      have h1 : ‖∫ ξ in J, ψ ξ * residualFk φ.φ k ξ‖ ≤ ∫ _ in J, Mψ * Mk k :=
        norm_integral_le_of_norm_le hIntConst ((ae_restrict_iff' hMeasJ).mpr
          (Filter.Eventually.of_forall fun ξ hξ => by
            calc ‖ψ ξ * residualFk φ.φ k ξ‖ = ‖ψ ξ‖ * ‖residualFk φ.φ k ξ‖ := norm_mul _ _
              _ ≤ Mψ * Mk k := mul_le_mul (hψLe ξ hξ) (hFkNorm k ξ hξ) (norm_nonneg _) hMψ0))
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hVolJ] at h1
      rw [← mul_assoc] at h1
      exact h1
    have hSumFh : Summable (fun k : ℤ => 𝓕 h (k : ℝ)) := by
      rw [← (Equiv.neg ℤ).summable_iff]
      refine Summable.of_norm_bounded (hMkSum.1.mul_left (2 * (b - a) * Mψ)) (fun k => ?_)
      change ‖𝓕 h (↑(-k) : ℝ)‖ ≤ (2 * (b - a) * Mψ) * Mk k
      rw [Int.cast_neg, hModeEq k]
      exact hModeNorm k
    have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hContH one_lt_two hBigOH hSumFh 0
    have hFour0 : ∀ n : ℤ, fourier n (0 : UnitAddCircle) = 1 := fun n => by
      simp [fourier_apply]
    simp only [zero_add, QuotientAddGroup.mk_zero, hFour0, mul_one] at hPoisson
    have hInjφ : Function.Injective (fun n : ℤ => φ.φ n) :=
      fun m n hEq => Int.cast_injective (φ.strictMono.injective hEq)
    have hDeltaEq : deltaHatEval1D (Set.range (fun n : ℤ => φ.φ n)) ψ = ∑' n : ℤ, h n := by
      unfold deltaHatEval1D
      exact (Equiv.ofInjective (fun n : ℤ => φ.φ n) hInjφ).tsum_eq (fun y => 𝓕 ψ (y : ℝ)) |>.symm
    rw [hDeltaEq, hPoisson, ← (Equiv.neg ℤ).tsum_eq]
    have hNegEq : (fun c : ℤ => 𝓕 h (↑(Equiv.neg ℤ c) : ℝ)) =
        fun c : ℤ => ∫ ξ in J, ψ ξ * residualFk φ.φ c ξ := by
      ext c; simp only [Equiv.neg_apply, Int.cast_neg, hModeEq c]
    rw [hNegEq]
    have hSwapSum : (∑' k : ℤ, ∫ ξ in J, ψ ξ * residualFk φ.φ k ξ) =
        ∫ ξ in J, ∑' k : ℤ, ψ ξ * residualFk φ.φ k ξ := by
      refine integral_tsum_of_summable_integral_norm (F := fun k ξ => ψ ξ * residualFk φ.φ k ξ)
        (fun k => (hψCD.continuous.continuousOn.mul (hFkCont k)).integrableOn_compact hCompJ) ?_
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) (hMkSum.1.mul_left (2 * (b - a) * Mψ))
      have hIntConst : IntegrableOn (fun _ : ℝ => Mψ * Mk k) J :=
        integrableOn_const (hs := hFinVol.ne)
      have h1 : (∫ ξ in J, ‖ψ ξ * residualFk φ.φ k ξ‖) ≤ ∫ _ in J, Mψ * Mk k :=
        setIntegral_mono_on
          ((hψCD.continuous.continuousOn.mul (hFkCont k)).norm.integrableOn_compact hCompJ)
          hIntConst hMeasJ
          (fun ξ hξ => by
            calc ‖ψ ξ * residualFk φ.φ k ξ‖ = ‖ψ ξ‖ * ‖residualFk φ.φ k ξ‖ := norm_mul _ _
              _ ≤ Mψ * Mk k := mul_le_mul (hψLe ξ hξ) (hFkNorm k ξ hξ) (norm_nonneg _) hMψ0)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hVolJ] at h1
      rw [← mul_assoc] at h1
      exact h1
    rw [hSwapSum]
    refine setIntegral_congr_fun hMeasJ fun ξ _ => ?_
    dsimp only [F]
    exact tsum_mul_left
  exact ⟨F, hFCont, hFHerm, hDistRep, hFNorm, hFL2⟩

end Lane1
end KLLevelZero
end
