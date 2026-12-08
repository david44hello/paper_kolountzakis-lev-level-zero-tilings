/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import KLLevelZero.Defs.ExternalInputs
public import KLLevelZero.Proofs.Lane2.Basic
public import KLLevelZero.Proofs.Lane2.Lem32
public import KLLevelZero.Proofs.Lane2.Thm2Part1Match

/-!
# Proof of Theorem 2 (Part 1a & 1b: Sharp Universal Spectral-Gap Lower Density Bound)

100% elementary, zero-Paley–Wiener proof of `b - a ≤ D⁻(Λ)` for every nonempty bounded-density
set `Λ ⊂ ℝ` with `0 < D⁻(Λ)` and `δ̂_Λ = 0` on `(a, b)`:
- Elementary partial-fraction expansion of `∏_{λ ∈ S} (x - λ) / (x - q λ)` by `Finset` induction.
- Exact shifted-`sinc` decomposition of `F̃(x) = sinc(π D x) ∏_{λ ∈ S} (x - λ) / (x - k_λ / D)`
  as `𝓕 H₁` for an explicit bounded `L¹` function `H₁` supported on `[-D/2, D/2]`.
- `K`-fold boxcar convolution `H₂` on `[-ε/2, ε/2]` (`𝓕 H₂ = sinc(π (ε/K) ·)^K`) and smooth
  bump `H₃ = ρ * ρ ∈ C_c^∞((-ε, ε))`, giving `φ₀ = H₁ * (H₂ * H₃) ∈ C_c^∞` by pure `L¹` Fubini.
- Block matching `ι : Λ_* → ℤ \ {0}`, elementary product bounds (`eq:Ftilde-lower` and
  `eq:Ftilde-upper`), and positivity contradiction `Re(∑ g(λ)) ≥ F̃(0) / 2 > 0`.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Elementary Partial-Fraction & Shifted-Sinc Fourier Engine (Zero Paley–Wiener!) -/

/-- `L¹` convolution `fun ξ => ∫ t, f t * g (ξ - t)` preserves integrability and turns into
pointwise multiplication under `𝓕`. -/
lemma convL1_integrable_and_fourier {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    let h : ℝ → ℂ := fun ξ => ∫ t : ℝ, f t * g (ξ - t)
    Integrable h volume ∧ ∀ x : ℝ, 𝓕 h x = 𝓕 f x * 𝓕 g x := by
  intro h
  have hconv_eq : h = MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext ξ; rfl
  have hInt : Integrable h volume := by
    rw [hconv_eq]
    exact Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg
  refine ⟨hInt, fun x => ?_⟩
  rw [hconv_eq]
  exact Real.fourier_mul_convolution_eq hf hg x

/-- Elementary partial-fraction expansion by `Finset` induction: for any finite set `S ⊂ ℝ` and
`q : ℝ → ℝ` injective on `S`, there exist weights `c : ℝ → ℝ` such that
`∏_{λ ∈ S} (x - λ) / (x - q λ) = 1 + ∑_{λ ∈ S} c λ / (x - q λ)` for all `x ∉ q '' S`. -/
lemma exists_partial_fraction_prod (S : Finset ℝ) {q : ℝ → ℝ}
    (hq_inj : Set.InjOn q (S : Set ℝ)) :
    ∃ c : ℝ → ℝ, ∀ x : ℝ, (∀ y ∈ S, x ≠ q y) →
      (∏ y ∈ S, (x - y) / (x - q y)) = 1 + ∑ y ∈ S, c y / (x - q y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ _ => by simp⟩
  | @insert a s ha ih =>
    have hs_inj : Set.InjOn q (s : Set ℝ) :=
      hq_inj.mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
    obtain ⟨cs, hcs⟩ := ih hs_inj
    have hq_ne : ∀ y ∈ s, q a ≠ q y := by
      intro y hy hEq
      have ha_eq : a = y := hq_inj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy)) hEq
      exact ha (ha_eq ▸ hy)
    let c' : ℝ → ℝ := fun y =>
      if y = a then (q a - a) * (1 + ∑ z ∈ s, cs z / (q a - q z))
      else cs y * (1 - (q a - a) / (q a - q y))
    refine ⟨c', fun x hx => ?_⟩
    have hxa : x - q a ≠ 0 := sub_ne_zero.mpr (hx a (Finset.mem_insert_self a s))
    have hxs : ∀ y ∈ s, x ≠ q y := fun y hy => hx y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert ha, hcs x hxs, Finset.sum_insert ha]
    have h1 : (x - a) / (x - q a) = 1 + (q a - a) / (x - q a) := by
      field_simp [hxa]; ring
    rw [h1]
    have hpair : ∀ y ∈ s,
        ((q a - a) / (x - q a)) * (cs y / (x - q y)) =
          ((q a - a) * (cs y / (q a - q y))) / (x - q a) -
          (cs y * ((q a - a) / (q a - q y))) / (x - q y) := by
      intro y hy
      have hxy : x - q y ≠ 0 := sub_ne_zero.mpr (hxs y hy)
      have hqy : q a - q y ≠ 0 := sub_ne_zero.mpr (hq_ne y hy)
      field_simp [hxa, hxy, hqy]; ring
    have hsum_pair :
        ∑ y ∈ s, ((q a - a) / (x - q a)) * (cs y / (x - q y)) =
          ((q a - a) * ∑ y ∈ s, cs y / (q a - q y)) / (x - q a) -
          ∑ y ∈ s, (cs y * ((q a - a) / (q a - q y))) / (x - q y) := by
      rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hca : c' a = (q a - a) * (1 + ∑ z ∈ s, cs z / (q a - q z)) := by simp [c']
    have hcs' : ∀ y ∈ s, c' y / (x - q y) =
        cs y / (x - q y) - (cs y * ((q a - a) / (q a - q y))) / (x - q y) := by
      intro y hy
      have hya : y ≠ a := fun h => ha (h ▸ hy)
      simp only [c', hya, ↓reduceIte]
      ring
    rw [hca, Finset.sum_congr rfl hcs', Finset.sum_sub_distrib]
    calc (1 + (q a - a) / (x - q a)) * (1 + ∑ y ∈ s, cs y / (x - q y))
        = 1 + (q a - a) / (x - q a) + (∑ y ∈ s, cs y / (x - q y)) +
            ∑ y ∈ s, ((q a - a) / (x - q a)) * (cs y / (x - q y)) := by
          rw [← Finset.mul_sum]; ring
      _ = 1 + (q a - a) / (x - q a) + (∑ y ∈ s, cs y / (x - q y)) +
            (((q a - a) * ∑ y ∈ s, cs y / (q a - q y)) / (x - q a) -
              ∑ y ∈ s, (cs y * ((q a - a) / (q a - q y))) / (x - q y)) := by
          rw [hsum_pair]
      _ = 1 + ((q a - a) * (1 + ∑ y ∈ s, cs y / (q a - q y)) / (x - q a) +
            ((∑ y ∈ s, cs y / (x - q y)) -
              ∑ y ∈ s, (cs y * ((q a - a) / (q a - q y))) / (x - q y))) := by
          ring

/-- Scaled sinc identity at a lattice pole `k / D` (`k ∈ ℤ \ {0}`, `D > 0`):
`Real.sinc (π D x) / (x - k / D) = (D / k) * ((-1)^|k| * Real.sinc (π D (x - k / D)) - Real.sinc (π D x))`
for all `x ≠ k / D`. -/
lemma sinc_div_sub_lattice {D : ℝ} (hD : 0 < D) {k : ℤ} (hk : k ≠ 0) {x : ℝ}
    (hx : x ≠ (k : ℝ) / D) :
    Real.sinc (Real.pi * D * x) / (x - (k : ℝ) / D) =
      (D / (k : ℝ)) * (((-1 : ℝ) ^ k.natAbs) * Real.sinc (Real.pi * D * (x - (k : ℝ) / D)) -
        Real.sinc (Real.pi * D * x)) := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpiD : Real.pi * D ≠ 0 := mul_ne_zero Real.pi_ne_zero hD.ne'
  have hxk : x - (k : ℝ) / D ≠ 0 := sub_ne_zero.mpr hx
  have hsin_shift : Real.sin (Real.pi * D * (x - (k : ℝ) / D)) =
      ((-1 : ℝ) ^ k.natAbs) * Real.sin (Real.pi * D * x) := by
    have harg : Real.pi * D * (x - (k : ℝ) / D) = Real.pi * D * x - (k : ℝ) * Real.pi := by
      field_simp [hD.ne']
    rw [harg, Real.sin_sub_int_mul_pi]
    have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ k.natAbs := by
      rcases Int.natAbs_eq k with h | h
      · conv_lhs => rw [h]
        rw [zpow_natCast]
      · conv_lhs => rw [h]
        rw [zpow_neg, zpow_natCast, neg_one_pow_eq_pow_mod_two]
        rcases Nat.mod_two_eq_zero_or_one k.natAbs with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
    rw [hpow, mul_comm]
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : Real.sinc (Real.pi * D * 0) = 1 := by simp [Real.sinc]
    have h2 : Real.sinc (Real.pi * D * (0 - (k : ℝ) / D)) = 0 := by
      have harg : Real.pi * D * (0 - (k : ℝ) / D) = (-(k : ℝ)) * Real.pi := by
        field_simp [hD.ne']; ring
      rw [harg, Real.sinc]
      have hne : (-(k : ℝ)) * Real.pi ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hkR) Real.pi_ne_zero
      simp only [hne, ↓reduceIte]
      have hsin0 : Real.sin (-(k : ℝ) * Real.pi) = 0 := by
        rw [neg_mul, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
      rw [hsin0, zero_div]
    rw [h1, h2]
    field_simp [hD.ne', hkR]; ring
  · have hs1 : Real.sinc (Real.pi * D * x) = Real.sin (Real.pi * D * x) / (Real.pi * D * x) :=
      Real.sinc_of_ne_zero (mul_ne_zero hpiD hx0)
    have hs2 : Real.sinc (Real.pi * D * (x - (k : ℝ) / D)) =
        Real.sin (Real.pi * D * (x - (k : ℝ) / D)) / (Real.pi * D * (x - (k : ℝ) / D)) :=
      Real.sinc_of_ne_zero (mul_ne_zero hpiD hxk)
    rw [hs1, hs2, hsin_shift]
    have hsq1 : ((-1 : ℝ) ^ k.natAbs) * ((-1 : ℝ) ^ k.natAbs) = 1 := by
      rw [← mul_pow]; norm_num
    have hnum : ((-1 : ℝ) ^ k.natAbs) * (((-1 : ℝ) ^ k.natAbs * Real.sin (Real.pi * D * x)) /
        (Real.pi * D * (x - (k : ℝ) / D))) =
        Real.sin (Real.pi * D * x) / (Real.pi * D * (x - (k : ℝ) / D)) := by
      rw [← mul_div_assoc, ← mul_assoc, hsq1, one_mul]
    rw [hnum]
    have hDxk : D * x - (k : ℝ) ≠ 0 := by
      intro h; apply hxk
      have h1 : D * x = (k : ℝ) := sub_eq_zero.mp h
      have h2 : x = (k : ℝ) / D := (eq_div_iff hD.ne').mpr (by linarith)
      exact sub_eq_zero.mpr h2
    field_simp [hD.ne', hkR, hx0, hxk, Real.pi_ne_zero, hDxk]
    ring

/-- Explicit Fourier integral of a modulated boxcar on `[-D/2, D/2]`:
`𝓕 ((1 / D) * 1_{[-D/2, D/2]}(ξ) * exp(2πi t ξ)) x = Real.sinc (π D (x - t))`. -/
lemma fourier_modulated_boxcar {D : ℝ} (hD : 0 < D) (t x : ℝ) :
    𝓕 (fun ξ : ℝ => ((1 / D : ℝ) : ℂ) *
        (Icc (-(D / 2)) (D / 2)).indicator
          (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ))) ξ) x =
      (Real.sinc (Real.pi * D * (x - t)) : ℂ) := by
  rw [fourier_eq_integral_cexp]
  have h1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
      (((1 / D : ℝ) : ℂ) * (Icc (-(D / 2)) (D / 2)).indicator
        (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ))) ξ)) =
      fun ξ : ℝ => ((1 / D : ℝ) : ℂ) * (Icc (-(D / 2)) (D / 2)).indicator
        (fun u : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((x - t : ℝ) : ℂ))) ξ := by
    ext ξ
    by_cases hξ : ξ ∈ Icc (-(D / 2)) (D / 2)
    · simp only [Set.indicator_of_mem hξ]
      calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
            (((1 / D : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)))
          = ((1 / D : ℝ) : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) := by ring
        _ = ((1 / D : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    · simp [Set.indicator_of_notMem hξ]
  rw [h1, integral_const_mul, integral_indicator measurableSet_Icc]
  by_cases hxt : x - t = 0
  · rw [hxt]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ D / 2 - -(D / 2)),
      Complex.real_smul, mul_one, Real.sinc_zero]
    have hD_eq : D / 2 - -(D / 2) = D := by ring
    rw [hD_eq, ← Complex.ofReal_mul, one_div_mul_cancel hD.ne', Complex.ofReal_one]
  · have hEq : (∫ ξ in Icc (-(D / 2)) (D / 2), Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ))) =
        ∫ ξ in (-(D / 2))..(D / 2), Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    rw [hEq]
    set c : ℂ := -2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hxt)
    have hderiv : ∀ ξ : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ))) ξ := by
      intro ξ
      have hd : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      have hd2 := hd.cexp.div_const c
      have hsimp : Complex.exp (c * (ξ : ℂ)) * c / c =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ)) := by
        rw [mul_div_cancel_right₀ _ hc_ne]; congr 1; dsimp [c]; ring
      rwa [hsimp] at hd2
    have hcont : Continuous (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x - t : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hderiv ξ) (hcont.intervalIntegrable _ _)]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hD.ne') hxt)]
    have ha : c * ((D / 2 : ℝ) : ℂ) = -((Real.pi * D * (x - t) : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    have hb : c * ((-(D / 2) : ℝ) : ℂ) = ((Real.pi * D * (x - t) : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [ha, hb]
    simp only [Complex.ofReal_div, Complex.ofReal_sin]
    rw [Complex.sin]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hxt_ne : ((x - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt
    dsimp [c]; push_cast
    field_simp [hpi_ne, hD_ne, hxt_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring

/-- Convolution of `H ∈ L¹(ℝ)` with any `η ∈ C_c^∞(ℝ)` is `C^∞(ℝ)` (clean induction on `n`
applying the IH to `deriv η`). -/
lemma contDiff_conv_of_integrable_smooth {H : ℝ → ℂ} (hH : Integrable H volume) :
    ∀ n : ℕ, ∀ η : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      ContDiff ℝ n (fun ξ : ℝ => ∫ t : ℝ, H t * η (ξ - t)) := by
  intro n
  induction n with
  | zero =>
    intro η hη_diff hη_supp
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    obtain ⟨B₀, hB₀⟩ := hη_supp.isCompact.exists_bound_of_continuousOn hη_diff.continuous.continuousOn
    have hB_all : ∀ u : ℝ, ‖η u‖ ≤ max 0 B₀ := fun u => by
      by_cases hu : u ∈ tsupport η
      · exact (hB₀ u hu).trans (le_max_right 0 B₀)
      · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact le_max_left 0 B₀
    refine continuous_iff_continuousAt.mpr fun ξ₀ =>
      continuousAt_of_dominated (bound := fun t => ‖H t‖ * max 0 B₀)
        (Eventually.of_forall fun ξ =>
          hH.aestronglyMeasurable.mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => Eventually.of_forall fun t => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB_all _) (norm_nonneg _))
        (hH.norm.mul_const _)
        (Eventually.of_forall fun t =>
          continuousAt_const.mul (hη_diff.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)))
  | succ k ih =>
    intro η hη_diff hη_supp
    have hderiv_all : ∀ ξ₀ : ℝ,
        HasDerivAt (fun ξ : ℝ => ∫ t : ℝ, H t * η (ξ - t)) (∫ t : ℝ, H t * deriv η (ξ₀ - t)) ξ₀ := by
      intro ξ₀
      have hη'_cont : Continuous (deriv η) := hη_diff.continuous_deriv (by simp)
      have hη'_supp : HasCompactSupport (deriv η) := hη_supp.deriv
      obtain ⟨B₀, hB₀⟩ := hη_supp.isCompact.exists_bound_of_continuousOn hη_diff.continuous.continuousOn
      obtain ⟨B₁, hB₁⟩ := hη'_supp.isCompact.exists_bound_of_continuousOn hη'_cont.continuousOn
      have hB0_all : ∀ u : ℝ, ‖η u‖ ≤ max 0 B₀ := fun u => by
        by_cases hu : u ∈ tsupport η
        · exact (hB₀ u hu).trans (le_max_right 0 B₀)
        · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact le_max_left 0 B₀
      have hB1_all : ∀ u : ℝ, ‖deriv η u‖ ≤ max 0 B₁ := fun u => by
        by_cases hu : u ∈ tsupport (deriv η)
        · exact (hB₁ u hu).trans (le_max_right 0 B₁)
        · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact le_max_left 0 B₁
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ₀ zero_lt_one)
        (F := fun ξ t => H t * η (ξ - t)) (F' := fun ξ t => H t * deriv η (ξ - t))
        (bound := fun t => ‖H t‖ * max 0 B₁) ?_ ?_ ?_ ?_ (hH.norm.mul_const _) ?_).2
      · exact Eventually.of_forall fun ξ =>
          hH.aestronglyMeasurable.mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine Integrable.mono' (hH.norm.mul_const (max 0 B₀))
          (hH.aestronglyMeasurable.mul
            (hη_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB0_all _) (norm_nonneg _))
      · exact hH.aestronglyMeasurable.mul
          (hη'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun t ξ _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB1_all _) (norm_nonneg _)
      · exact Eventually.of_forall fun t ξ _ => by
          have h1 : HasDerivAt (fun s : ℝ => s - t) 1 ξ := (hasDerivAt_id ξ).sub_const t
          have h2 : HasDerivAt η (deriv η (ξ - t)) (ξ - t) :=
            (hη_diff.differentiable (by simp) (ξ - t)).hasDerivAt
          have h3 : HasDerivAt (fun s : ℝ => η (s - t)) ((1 : ℝ) • deriv η (ξ - t)) ξ :=
            HasDerivAt.scomp ξ h2 h1
          simpa using h3.const_mul (H t)
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ξ => (hderiv_all ξ).differentiableAt, fun h => by simp at h, ?_⟩
    have hderiv_eq : deriv (fun ξ : ℝ => ∫ t : ℝ, H t * η (ξ - t)) =
        fun ξ : ℝ => ∫ t : ℝ, H t * deriv η (ξ - t) :=
      funext (fun ξ => (hderiv_all ξ).deriv)
    rw [hderiv_eq]
    have hη'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv η) := by
      rw [contDiff_infty]
      intro m
      exact (contDiff_succ_iff_deriv.mp (hη_diff.of_le (by simp : ((m : WithTop ℕ∞) + 1) ≤ (⊤ : ℕ∞)))).2.2
    exact ih (deriv η) hη'_smooth hη_supp.deriv

/-- Convolution of `H ∈ L¹(ℝ)` supported in `[-R₁, R₁]` with `η ∈ C_c^∞((-R₂, R₂))` belongs to
`C_c^∞((-(R₁ + R₂), R₁ + R₂))` and has Fourier transform `𝓕 H * 𝓕 η`. -/
lemma smooth_compact_convolution_of_integrable
    {H η : ℝ → ℂ} {R₁ R₂ : ℝ} (_hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hH_int : Integrable H volume) (hH_out : ∀ ξ : ℝ, R₁ < |ξ| → H ξ = 0)
    (hη_diff : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_tsupp : tsupport η ⊆ Ioo (-R₂) R₂) :
    let φ : ℝ → ℂ := fun ξ => ∫ t : ℝ, H t * η (ξ - t)
    IsSmoothCompactSupportIn (Ioo (-(R₁ + R₂)) (R₁ + R₂)) φ ∧
    (∀ x : ℝ, 𝓕 φ x = 𝓕 H x * 𝓕 η x) := by
  intro φ
  have hη_r2 : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ < R₂ ∧ ∀ u : ℝ, r₂ < |u| → η u = 0 := by
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := hη_supp.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
      have hu₀_lt : |u₀| < R₂ := abs_lt.mpr (hη_tsupp hu₀)
      set r₂ := (max 0 |u₀| + R₂) / 2
      refine ⟨r₂, by dsimp [r₂]; linarith [le_max_left 0 |u₀|], by dsimp [r₂]; linarith [max_lt hR₂ hu₀_lt], fun u hu => ?_⟩
      have hnot : u ∉ tsupport η := fun hm => by
        have hle : |u| ≤ |u₀| := hmax hm
        have : |u₀| ≤ max 0 |u₀| := le_max_right 0 |u₀|
        dsimp [r₂] at hu; linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨R₂ / 2, by linarith, by linarith, fun u _ => image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty u)⟩
  obtain ⟨r₂, _, hr₂_lt, hη_zero_out⟩ := hη_r2
  have hφ_zero_out : ∀ ξ : ℝ, R₁ + r₂ < |ξ| → φ ξ = 0 := by
    intro ξ hξ
    dsimp [φ]
    have hpt : ∀ t : ℝ, H t * η (ξ - t) = 0 := by
      intro t
      by_cases ht : R₁ < |t|
      · rw [hH_out t ht, zero_mul]
      · push Not at ht
        have hsub : r₂ < |ξ - t| := by
          have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
          linarith
        rw [hη_zero_out (ξ - t) hsub, mul_zero]
    simp [hpt]
  have hφ_tsupp : tsupport φ ⊆ Ioo (-(R₁ + R₂)) (R₁ + R₂) := by
    have hsub : tsupport φ ⊆ Icc (-(R₁ + r₂)) (R₁ + r₂) :=
      closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hgt : R₁ + r₂ < |ξ| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
        exact hξ (hφ_zero_out ξ hgt)) isClosed_Icc
    exact hsub.trans (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport φ).trans (closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hgt : R₁ + r₂ < |ξ| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
        exact hξ (hφ_zero_out ξ hgt)) isClosed_Icc))
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_infty.mpr (fun n => contDiff_conv_of_integrable_smooth hH_int n η hη_diff hη_supp)
  have hη_int : Integrable η volume := hη_diff.continuous.integrable_of_hasCompactSupport hη_supp
  exact ⟨⟨hφ_smooth, hφ_supp, hφ_tsupp⟩, (convL1_integrable_and_fourier hH_int hη_int).2⟩

/-- `K`-fold boxcar convolution (`K ≥ 1`) supported in `[-ε/2, ε/2]` whose Fourier transform is
`Real.sinc (π (ε / K) x) ^ K`. -/
lemma exists_boxcar_power_preimage {ε : ℝ} (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) :
    ∃ H₂ : ℝ → ℂ, Integrable H₂ volume ∧
      (∀ ξ : ℝ, ε / 2 < |ξ| → H₂ ξ = 0) ∧
      ∀ x : ℝ, 𝓕 H₂ x = ((Real.sinc (Real.pi * (ε / (K : ℝ)) * x) ^ K : ℝ) : ℂ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set d : ℝ := ε / (K : ℝ)
  have hd : 0 < d := div_pos hε hKpos
  let u : ℝ → ℂ := fun ξ =>
    ((1 / d : ℝ) : ℂ) * (Icc (-(d / 2)) (d / 2)).indicator (fun _ => (1 : ℂ)) ξ
  have hu_int : Integrable u volume :=
    ((integrableOn_const (C := (1 : ℂ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).const_mul _
  have hu_out : ∀ ξ : ℝ, d / 2 < |ξ| → u ξ = 0 := fun ξ hξ => by
    have hnot : ξ ∉ Icc (-(d / 2)) (d / 2) := fun h => by linarith [abs_le.mpr h]
    simp [u, Set.indicator_of_notMem hnot]
  have hu_F : ∀ x : ℝ, 𝓕 u x = (Real.sinc (Real.pi * d * x) : ℂ) := fun x => by
    simpa [u] using fourier_modulated_boxcar hd 0 x
  -- Induction on m : 1 ≤ m → ∃ H, Integrable H ∧ (m * (d / 2) < |ξ| → H ξ = 0) ∧ 𝓕 H = sinc^m
  have hind : ∀ m : ℕ, 1 ≤ m →
      ∃ H : ℝ → ℂ, Integrable H volume ∧
        (∀ ξ : ℝ, (m : ℝ) * (d / 2) < |ξ| → H ξ = 0) ∧
        ∀ x : ℝ, 𝓕 H x = ((Real.sinc (Real.pi * d * x) ^ m : ℝ) : ℂ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨u, hu_int, fun ξ hξ => hu_out ξ (by simpa using hξ), fun x => by simpa using hu_F x⟩
    | succ j hj ih =>
      obtain ⟨Hj, hHj_int, hHj_out, hHj_F⟩ := ih
      obtain ⟨Hnext_int, Hnext_F⟩ := convL1_integrable_and_fourier hHj_int hu_int
      refine ⟨fun ξ => ∫ t : ℝ, Hj t * u (ξ - t), Hnext_int, fun ξ hξ => ?_, fun x => ?_⟩
      · have hpt : ∀ t : ℝ, Hj t * u (ξ - t) = 0 := by
          intro t
          by_cases ht : (j : ℝ) * (d / 2) < |t|
          · rw [hHj_out t ht, zero_mul]
          · push Not at ht
            have hsub : d / 2 < |ξ - t| := by
              have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
              push_cast at hξ; linarith
            rw [hu_out (ξ - t) hsub, mul_zero]
        simp [hpt]
      · rw [Hnext_F x, hHj_F x, hu_F x, pow_succ, Complex.ofReal_mul]
  obtain ⟨H₂, hH₂_int, hH₂_out, hH₂_F⟩ := hind K hK
  refine ⟨H₂, hH₂_int, fun ξ hξ => hH₂_out ξ ?_, hH₂_F⟩
  have heq : (K : ℝ) * (d / 2) = ε / 2 := by dsimp [d]; field_simp [hKpos.ne']
  linarith


end KLLevelZero.Lane2
end
