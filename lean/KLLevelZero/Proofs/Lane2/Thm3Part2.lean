/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import KLLevelZero.Proofs.Lane2.Basic
public import KLLevelZero.Proofs.Lane2.Prop35
public import KLLevelZero.Proofs.Lane2.Thm2Part1

/-!
# Proof of Theorem 3 (Part 2: Every Stretched-Exponential Rate Refutes Uniform Density)

100% unconditional Mathlib proof (parameterized by Theorem 1):
For every `p ∈ (0, 1)`, `0 < Dmin < Dmax`, and `[a, b] ⊂ (0, Dmin/2)`:
1. Build the infinite sinc product `h(x) = ∏_{j≥0} sinc(2π r_j x)` with `r_j = A (j + 1)^{-1/p}`
   and `R = ∑ r_j = (b - a) / 8`, showing `h` is continuous, even, `h 0 = 1`, and
   `|h x| ≤ 2 exp(-c |x|^p)` with `c = (log 2) (π A)^p > 0`.
2. Express each partial product `h_m` (`m ≥ 2`) as `𝓕 μ_m` where `μ_m` is the continuous `m`-fold
   boxcar convolution supported in `[-R, R]`, deduce `g₀ := 𝓕 hC` vanishes outside `[-R, R]` via
   Fourier inversion + DCT, and `ContDiff ℝ ⊤ g₀` via `Real.contDiff_fourier`.
3. Set `g_shift(ξ) = g₀(ξ - (a + b)/2) + g₀(ξ + (a + b)/2) ∈ C_c^∞(symBandOpen a b)` and
   `f := 𝓕 g_shift ∈ 𝓢(ℝ, ℂ)` so `f(x) = 2 cos(π (a + b) x) h(x)` satisfies all conclusions.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Elementary `Real.sinc` Bounds & Product Telescoping -/

lemma abs_sinc_le_one (t : ℝ) : |Real.sinc t| ≤ 1 := by
  by_cases ht : t = 0
  · subst ht; simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero ht, abs_div, div_le_one (abs_pos.mpr ht)]
    exact Real.abs_sin_le_abs

lemma abs_sinc_le_half_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : |Real.sinc t| ≤ 1 / 2 := by
  have ht_ne : t ≠ 0 := by intro h; subst h; norm_num at ht
  rw [Real.sinc_of_ne_zero ht_ne, abs_div]
  calc |Real.sin t| / |t|
      ≤ 1 / |t| := div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg t)
    _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht

/-- Elementary Lipschitz bound `|Real.sinc t - 1| ≤ |t|` for all `t : ℝ`. -/
lemma abs_sinc_sub_one_le_abs (t : ℝ) : |Real.sinc t - 1| ≤ |t| := by
  by_cases ht : t = 0
  · subst ht; simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero ht]
    have hsin : |Real.sin t - t| ≤ t ^ 2 := by
      -- First: |cos u - 1| ≤ |u| by MVT on cos
      have hcos : ∀ u : ℝ, |Real.cos u - 1| ≤ |u| := fun u => by
        have hconv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
        have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
          (f := Real.cos) (fun x _ => Real.differentiable_cos x)
          (fun x _ => by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
          (mem_univ 0) (mem_univ u)
        simpa [Real.cos_zero, Real.norm_eq_abs] using hmvt
      -- Second: MVT on g(u) = sin u - u on [-|t|, |t|], where |g'(u)| = |cos u - 1| ≤ |u| ≤ |t|
      have hconv : Convex ℝ (Icc (-|t|) |t|) := convex_Icc (-|t|) |t|
      have h0 : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
      have ht_mem : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
      have hdiff : ∀ u ∈ Icc (-|t|) |t|, DifferentiableAt ℝ (fun s => Real.sin s - s) u :=
        fun u _ => (Real.differentiable_sin.sub differentiable_id) u
      have hbd : ∀ u ∈ Icc (-|t|) |t|, ‖deriv (fun s => Real.sin s - s) u‖ ≤ |t| := by
        intro u hu
        have hd : deriv (fun s => Real.sin s - s) u = Real.cos u - 1 := by
          exact ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).deriv
        rw [hd, Real.norm_eq_abs]
        exact (hcos u).trans (abs_le.mpr hu)
      have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbd h0 ht_mem
      have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      simpa [Real.sin_zero, Real.norm_eq_abs, hsq] using hmvt
    have heq : Real.sin t / t - 1 = (Real.sin t - t) / t := by field_simp [ht]
    rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    have : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    linarith

/-- Telescoping product bound: if `|a j| ≤ 1` for all `j`, then for `m ≤ n`,
`|(∏ j ∈ range n, a j) - (∏ j ∈ range m, a j)| ≤ ∑ j ∈ Ico m n, |a j - 1|`. -/
lemma abs_prod_range_sub_le {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    |(∏ j ∈ Finset.range n, a j) - (∏ j ∈ Finset.range m, a j)| ≤
      ∑ j ∈ Finset.Ico m n, |a j - 1| := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.prod_range_succ, Finset.sum_Ico_succ_top hmk]
    have hprod_le1 : |∏ j ∈ Finset.range k, a j| ≤ 1 := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ Finset.range k, |a j|
          ≤ ∏ _j ∈ Finset.range k, (1 : ℝ) :=
            finset_prod_le_prod_real (fun _ _ => abs_nonneg _) (fun j _ => ha j)
        _ = 1 := by simp
    calc |(∏ j ∈ Finset.range k, a j) * a k - (∏ j ∈ Finset.range m, a j)|
        = |(∏ j ∈ Finset.range k, a j) * (a k - 1) +
            ((∏ j ∈ Finset.range k, a j) - (∏ j ∈ Finset.range m, a j))| := by ring_nf
      _ ≤ |(∏ j ∈ Finset.range k, a j) * (a k - 1)| +
            |(∏ j ∈ Finset.range k, a j) - (∏ j ∈ Finset.range m, a j)| := abs_add_le _ _
      _ = |∏ j ∈ Finset.range k, a j| * |a k - 1| +
            |(∏ j ∈ Finset.range k, a j) - (∏ j ∈ Finset.range m, a j)| := by rw [abs_mul]
      _ ≤ 1 * |a k - 1| + ∑ j ∈ Finset.Ico m k, |a j - 1| :=
            add_le_add (mul_le_mul_of_nonneg_right hprod_le1 (abs_nonneg _)) ih
      _ = ∑ j ∈ Finset.Ico m k, |a j - 1| + |a k - 1| := by ring

/-- Stretched-exponential dominance over polynomials: for `c > 0`, `p > 0`, and any `k : ℕ`,
there exists `C ≥ 0` such that `|x|^k * exp(-c |x|^p) ≤ C / (1 + x^2)` for all `x : ℝ`. -/
lemma rpow_mul_exp_neg_rpow_le_inv_sq {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ k * Real.exp (-c * |x| ^ p) ≤ C / (1 + x ^ 2) := by
  set m : ℕ := Nat.ceil (((k : ℝ) + 2) / p)
  have hm_ge : ((k : ℝ) + 2) / p ≤ (m : ℝ) := Nat.le_ceil _
  have hmp : (k : ℝ) + 2 ≤ (m : ℝ) * p := (div_le_iff₀ hp).mp hm_ge
  have hexp_pow : ∀ u : ℝ, 0 ≤ u → u ^ m / (m.factorial : ℝ) ≤ Real.exp u := fun u hu =>
    Real.pow_div_factorial_le_exp u hu m
  set C₀ : ℝ := (m.factorial : ℝ) / c ^ m
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨2 * (1 + C₀), by positivity, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  by_cases hx1 : |x| ≤ 1
  · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have h2 : Real.exp (-c * |x| ^ p) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      nlinarith
    have h3 : 1 + x ^ 2 ≤ 2 := by
      have : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
    have hprod : |x| ^ k * Real.exp (-c * |x| ^ p) ≤ 1 :=
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  · push Not at hx1
    have hx_pos : 0 < |x| := by linarith
    have h1x : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by
      rw [← sq_abs]; nlinarith
    have hpow_le : |x| ^ ((k : ℝ) + 2) ≤ |x| ^ ((m : ℝ) * p) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le hmp
    have hlhs_rpow : |x| ^ k * |x| ^ 2 = |x| ^ ((k : ℝ) + 2) := by
      rw [← pow_add, ← Real.rpow_natCast]; push_cast; rfl
    have hrhs_rpow : |x| ^ ((m : ℝ) * p) = (|x| ^ p) ^ m := by
      rw [mul_comm, Real.rpow_mul (abs_nonneg x), Real.rpow_natCast]
    have hexp_bd : (c * |x| ^ p) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * |x| ^ p) :=
      hexp_pow (c * |x| ^ p) (by positivity)
    have hinv_exp : (|x| ^ p) ^ m * Real.exp (-c * |x| ^ p) ≤ C₀ := by
      have hmul : (c * |x| ^ p) ^ m * Real.exp (-c * |x| ^ p) ≤ (m.factorial : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hexp_bd (Real.exp_pos (-c * |x| ^ p)).le
        have h2 : Real.exp (c * |x| ^ p) * Real.exp (-c * |x| ^ p) = 1 := by
          rw [← Real.exp_add]; simp
        rw [h2, div_mul_eq_mul_div] at h1
        exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (one_mul _)
      rw [mul_pow] at hmul
      dsimp [C₀]
      rw [le_div_iff₀ (pow_pos hc m)]
      linarith
    calc |x| ^ k * Real.exp (-c * |x| ^ p) * (1 + x ^ 2)
        ≤ |x| ^ k * Real.exp (-c * |x| ^ p) * (2 * |x| ^ 2) :=
          mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 2 * ((|x| ^ k * |x| ^ 2) * Real.exp (-c * |x| ^ p)) := by ring
      _ ≤ 2 * ((|x| ^ p) ^ m * Real.exp (-c * |x| ^ p)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hlhs_rpow, ← hrhs_rpow]; exact hpow_le
      _ ≤ 2 * C₀ := by linarith
      _ ≤ 2 * (1 + C₀) := by linarith

/-! ### Boxcar Convolution Continuity Helpers -/

/-- Continuity of the convolution of two boxcar indicators `u₀ * u₁` via exact interval overlap. -/
lemma continuous_boxcar_conv {r₀ r₁ : ℝ} (_hr₀ : 0 < r₀) (_hr₁ : 0 < r₁) :
    Continuous (fun ξ : ℝ => ∫ t : ℝ,
      (((1 / (2 * r₀) : ℝ) : ℂ) * (Icc (-r₀) r₀).indicator (fun _ => (1 : ℂ)) t) *
      (((1 / (2 * r₁) : ℝ) : ℂ) * (Icc (-r₁) r₁).indicator (fun _ => (1 : ℂ)) (ξ - t))) := by
  have heq : (fun ξ : ℝ => ∫ t : ℝ,
      (((1 / (2 * r₀) : ℝ) : ℂ) * (Icc (-r₀) r₀).indicator (fun _ => (1 : ℂ)) t) *
      (((1 / (2 * r₁) : ℝ) : ℂ) * (Icc (-r₁) r₁).indicator (fun _ => (1 : ℂ)) (ξ - t))) =
      fun ξ : ℝ => (((1 / (2 * r₀) : ℝ) * (1 / (2 * r₁) : ℝ) : ℝ) : ℂ) *
        ((max 0 (min r₀ (ξ + r₁) - max (-r₀) (ξ - r₁)) : ℝ) : ℂ) := by
    ext ξ
    have hfun : (fun t : ℝ =>
        (((1 / (2 * r₀) : ℝ) : ℂ) * (Icc (-r₀) r₀).indicator (fun _ => (1 : ℂ)) t) *
        (((1 / (2 * r₁) : ℝ) : ℂ) * (Icc (-r₁) r₁).indicator (fun _ => (1 : ℂ)) (ξ - t))) =
        fun t : ℝ => (((1 / (2 * r₀) : ℝ) * (1 / (2 * r₁) : ℝ) : ℝ) : ℂ) *
          (Icc (max (-r₀) (ξ - r₁)) (min r₀ (ξ + r₁))).indicator (fun _ => (1 : ℂ)) t := by
      ext t
      have hmem : (t ∈ Icc (-r₀) r₀ ∧ ξ - t ∈ Icc (-r₁) r₁) ↔
          t ∈ Icc (max (-r₀) (ξ - r₁)) (min r₀ (ξ + r₁)) := by
        simp only [mem_Icc, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
      by_cases ht : t ∈ Icc (max (-r₀) (ξ - r₁)) (min r₀ (ξ + r₁))
      · obtain ⟨ht1, ht2⟩ := hmem.mpr ht
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
      · rw [Set.indicator_of_notMem ht, mul_zero]
        by_cases ht1 : t ∈ Icc (-r₀) r₀
        · have ht2 : ξ - t ∉ Icc (-r₁) r₁ := fun h => ht (hmem.mp ⟨ht1, h⟩)
          simp [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2]
        · simp [Set.indicator_of_notMem ht1]
    rw [hfun, integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, Complex.real_smul, mul_one]
    congr 1
    by_cases hle : max (-r₀) (ξ - r₁) ≤ min r₀ (ξ + r₁)
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
    · push Not at hle
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle.le), ENNReal.toReal_zero,
        max_eq_left (sub_nonpos.mpr hle.le)]
  rw [heq]
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  exact continuous_const.max
    ((continuous_const.min (continuous_id.add continuous_const)).sub
      (continuous_const.max (continuous_id.sub continuous_const)))

/-- Continuity of `ξ ↦ ∫ t, μ t * u (ξ - t)` when `μ` is continuous with compact support and `u ∈ L¹`. -/
lemma continuous_conv_of_continuous_compact {μ u : ℝ → ℂ}
    (hμ_cont : Continuous μ) (hμ_supp : HasCompactSupport μ) (hu_int : Integrable u volume) :
    Continuous (fun ξ : ℝ => ∫ t : ℝ, μ t * u (ξ - t)) := by
  have heq : (fun ξ : ℝ => ∫ t : ℝ, μ t * u (ξ - t)) = fun ξ : ℝ => ∫ s : ℝ, μ (ξ - s) * u s := by
    ext ξ
    have h1 := Measure.integral_comp_mul_left (fun s : ℝ => μ (ξ - s) * u s) (-1)
    have h2 := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun t : ℝ => μ (ξ + t) * u (-t)) (-ξ)
    -- Simply substitute s = ξ - t via t ↦ -(s - ξ) = ξ - s!
    calc (∫ t : ℝ, μ t * u (ξ - t))
        = ∫ t : ℝ, μ (-t) * u (ξ + t) := by
          have := Measure.integral_comp_mul_left (fun t : ℝ => μ t * u (ξ - t)) (-1)
          simpa [sub_neg_eq_add] using this.symm
      _ = ∫ s : ℝ, μ (ξ - s) * u s := by
          have := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun t : ℝ => μ (-t) * u (ξ + t)) ξ
          have hsimp : (fun s : ℝ => μ (-(s - ξ)) * u (ξ + (s - ξ))) = fun s : ℝ => μ (ξ - s) * u s := by
            ext s; congr 2 <;> ring
          rw [← this, hsimp]
  rw [heq]
  obtain ⟨B, hB⟩ := hμ_supp.isCompact.exists_bound_of_continuousOn hμ_cont.continuousOn
  have hB_all : ∀ y : ℝ, ‖μ y‖ ≤ max 0 B := fun y => by
    by_cases hy : y ∈ tsupport μ
    · exact (hB y hy).trans (le_max_right 0 B)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_left 0 B
  refine continuous_iff_continuousAt.mpr fun ξ₀ =>
    continuousAt_of_dominated (bound := fun s => max 0 B * ‖u s‖)
      (Eventually.of_forall fun ξ =>
        (hμ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => Eventually.of_forall fun s => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB_all _) (norm_nonneg _))
      (hu_int.norm.const_mul _)
      (Eventually.of_forall fun s =>
        (hμ_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul continuousAt_const)

/-! ### Helper for Theorem 3 (Part 2): Modulated Shift Tile from Base `g₀` -/

private lemma stretched_exp_tile_from_base_g0
    {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {a b p c R : ℝ} (hab : a < b) (hR_eq : R = (b - a) / 8)
    (hVanish : FourierVanishesOn1D Λ (symBandOpen a b))
    {h : ℝ → ℝ} (hh_zero : h 0 = 1) (hh_even : ∀ x, h (-x) = h x)
    (hh_decay : ∀ x, |h x| ≤ 2 * Real.exp (-c * |x| ^ p))
    {g₀ : ℝ → ℂ} (hg₀_smooth : ContDiff ℝ (⊤ : ℕ∞) g₀) (hg₀_supp : HasCompactSupport g₀)
    (hg₀_zero_out : ∀ ξ : ℝ, R < |ξ| → g₀ ξ = 0)
    (hFg₀_eq : ∀ x : ℝ, 𝓕 g₀ x = (h x : ℂ)) :
    ∃ fS : 𝓢(ℝ, ℂ),
      IsRealEvenSchwartz1D fS ∧
      (∀ x : ℝ, ‖fS x‖ ≤ 4 * Real.exp (-c * |x| ^ p)) ∧
      TilesEverywhereWithTail1D (fun x => fS x) Λ 0 := by
  set mid : ℝ := (a + b) / 2
  let gShift : ℝ → ℂ := fun ξ => g₀ (ξ - mid) + g₀ (ξ + mid)
  have hgShift_diff : ContDiff ℝ (⊤ : ℕ∞) gShift :=
    (hg₀_smooth.comp (contDiff_id.sub contDiff_const)).add
      (hg₀_smooth.comp (contDiff_id.add contDiff_const))
  have hgShift_supp : HasCompactSupport gShift :=
    (hg₀_supp.comp_homeomorph (Homeomorph.subRight mid)).add
      (hg₀_supp.comp_homeomorph (Homeomorph.addRight mid))
  have hgShift_tsupp : tsupport gShift ⊆ symBandOpen a b := by
    have hsub1 : tsupport (fun ξ => g₀ (ξ - mid)) ⊆ Icc (mid - R) (mid + R) :=
      closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hgt : R < |ξ - mid| := by
          by_contra hle; push Not at hle
          have := abs_le.mp hle; exact hnot ⟨by linarith, by linarith⟩
        exact hξ (hg₀_zero_out (ξ - mid) hgt)) isClosed_Icc
    have hsub2 : tsupport (fun ξ => g₀ (ξ + mid)) ⊆ Icc (-mid - R) (-mid + R) :=
      closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hgt : R < |ξ + mid| := by
          by_contra hle; push Not at hle
          have := abs_le.mp hle; exact hnot ⟨by linarith, by linarith⟩
        exact hξ (hg₀_zero_out (ξ + mid) hgt)) isClosed_Icc
    refine (tsupport_add _ _).trans (union_subset ?_ ?_)
    · exact hsub1.trans (fun ξ hξ => Or.inr ⟨by dsimp [mid] at hξ ⊢; linarith [hξ.1, hR_eq],
        by dsimp [mid] at hξ ⊢; linarith [hξ.2, hR_eq]⟩)
    · exact hsub2.trans (fun ξ hξ => Or.inl ⟨by dsimp [mid] at hξ ⊢; linarith [hξ.1, hR_eq],
        by dsimp [mid] at hξ ⊢; linarith [hξ.2, hR_eq]⟩)
  let gS : 𝓢(ℝ, ℂ) := hgShift_supp.toSchwartzMap hgShift_diff
  let fS : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ gS
  have hfS_eq : ∀ x : ℝ, fS x = ((2 * Real.cos (Real.pi * (a + b) * x) * h x : ℝ) : ℂ) := by
    intro x
    have hf_F : fS x = 𝓕 gShift x := rfl
    rw [hf_F]
    have hg1_int : Integrable (fun ξ => g₀ (ξ - mid)) volume :=
      (hg₀_smooth.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (hg₀_supp.comp_homeomorph (Homeomorph.subRight mid))
    have hg2_int : Integrable (fun ξ => g₀ (ξ + mid)) volume :=
      (hg₀_smooth.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (hg₀_supp.comp_homeomorph (Homeomorph.addRight mid))
    rw [fourier_add_apply hg1_int hg2_int]
    have hF1 : 𝓕 (fun ξ => g₀ (ξ - mid)) x =
        Complex.exp (-2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) * (h x : ℂ) := by
      rw [← hFg₀_eq x, fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_const_mul]
      rw [← MeasureTheory.integral_add_right_eq_self (μ := volume) _ mid]
      congr 1; ext u
      simp only [add_sub_cancel_right]
      calc Complex.exp (-2 * Real.pi * Complex.I * ((u + mid : ℝ) : ℂ) * (x : ℂ)) * g₀ u
          = (Complex.exp (-2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))) * g₀ u := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by ring
    have hF2 : 𝓕 (fun ξ => g₀ (ξ + mid)) x =
        Complex.exp (2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) * (h x : ℂ) := by
      rw [← hFg₀_eq x, fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_const_mul]
      rw [← MeasureTheory.integral_sub_right_eq_self (μ := volume) _ mid]
      congr 1; ext u
      simp only [sub_add_cancel]
      calc Complex.exp (-2 * Real.pi * Complex.I * ((u - mid : ℝ) : ℂ) * (x : ℂ)) * g₀ u
          = (Complex.exp (2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))) * g₀ u := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by ring
    rw [hF1, hF2, ← add_mul]
    have hcos_eq : Complex.exp (-2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ)) =
        ((2 * Real.cos (Real.pi * (a + b) * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have ha1 : 2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ) =
          ((Real.pi * (a + b) * x : ℝ) : ℂ) * Complex.I := by dsimp [mid]; push_cast; ring
      have ha2 : -2 * Real.pi * Complex.I * (mid : ℂ) * (x : ℂ) =
          -((Real.pi * (a + b) * x : ℝ) : ℂ) * Complex.I := by dsimp [mid]; push_cast; ring
      rw [ha1, ha2]; ring
    rw [hcos_eq]; push_cast; ring
  have hRE : IsRealEvenSchwartz1D fS := by
    refine ⟨⟨0, ?_⟩, fun x => ?_, fun x => ?_⟩
    · rw [hfS_eq 0]; simp [hh_zero]
    · rw [hfS_eq x]; exact Complex.ofReal_im _
    · rw [hfS_eq (-x), hfS_eq x, hh_even x]
      have : Real.pi * (a + b) * (-x) = -(Real.pi * (a + b) * x) := by ring
      rw [this, Real.cos_neg]
  have hfS_decay : ∀ x : ℝ, ‖fS x‖ ≤ 4 * Real.exp (-c * |x| ^ p) := by
    intro x
    rw [hfS_eq x, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Real.cos (Real.pi * (a + b) * x)| * |h x|
        ≤ 2 * 1 * (2 * Real.exp (-c * |x| ^ p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num))
            (hh_decay x) (abs_nonneg _) (by norm_num)
      _ = 4 * Real.exp (-c * |x| ^ p) := by ring
  have hsum_zero : ∀ x : ℝ, (∑' y : Λ, fS (x - (y : ℝ))) = 0 := by
    intro x
    let φx : ℝ → ℂ := fun ξ => gShift ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
    have hφx : IsSmoothCompactSupportIn (symBandOpen a b) φx :=
      ⟨hgShift_diff.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
        hgShift_supp.mul_right, Subset.trans (tsupport_mul_subset_left (f := gShift) (g := _)) hgShift_tsupp⟩
    have hFφx : ∀ y : ℝ, 𝓕 φx y = fS (x - y) := fun y => by
      rw [← hRE.2.2 (x - y), neg_sub]
      have hfy : fS (y - x) = 𝓕 gShift (y - x) := rfl
      rw [hfy, fourier_eq_integral_cexp, fourier_eq_integral_cexp]
      congr 1; ext ξ; dsimp [φx]
      calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
            (gShift ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))
          = (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) * gShift ξ := by ring
        _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((y - x : ℝ) : ℂ)) * gShift ξ := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have h0 := hVanish φx hφx
    unfold deltaHatEval1D at h0
    simpa only [hFφx] using h0
  exact ⟨fS, hRE, hfS_decay, BoundedDensity1D.tilesEverywhereWithTail_of_schwartz hBD fS 0 hsum_zero⟩

/-! ### Proof of Theorem 3 (Part 2) -/

/-- **Theorem 3 (Part 2, parameterized by Theorem 1):** Every stretched-exponential decay rate
`p ∈ (0, 1)` admits a uniformly discrete non-uniform level-zero Schwartz tiling `f + Λ = 0`
with `‖f x‖ ≤ 4 exp(-c |x|^p)`. -/
theorem thm_3_part2_of_thm1
    (hThm1 : ∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
      0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → 0 < a →
      InHalfWindow m Dmin Dmax a b →
      ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧ IsRealEvenSchwartz1D f ∧
        tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
        FourierVanishesOn1D Λ (symBandOpen a b) ∧
        beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧ symSpectrum1D Λ = Set.Icc dmin dmax)
    (p Dmin Dmax a b : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hDmin : 0 < Dmin) (hD : Dmin < Dmax)
    (ha : 0 < a) (hab : a < b) (hb : b < Dmin / 2) :
    ∃ (c : ℝ) (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      0 < c ∧ UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧
      lowerBeurlingDensity1D Λ = Dmin ∧ upperBeurlingDensity1D Λ = Dmax ∧
      IsRealEvenSchwartz1D f ∧ (∀ x : ℝ, ‖f x‖ ≤ 4 * Real.exp (-c * |x| ^ p)) ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 := by
  have hWin : InHalfWindow 0 Dmin Dmax a b :=
    Or.inl ⟨by simp [ha], hab, by simp; linarith⟩
  obtain ⟨Λ, _, hUD, hBD, _, _, _, hVanish, hBeur, _⟩ :=
    hThm1 0 Dmin Dmin Dmax Dmax a b hDmin le_rfl hD.le le_rfl ha hWin
  -- Step 1: Define r_j = A (j + 1)^{-1/p} with ∑ r_j = R = (b - a) / 8 < (b - a) / 4
  set s : ℝ := 1 / p
  have hs_gt1 : 1 < s := (one_lt_div hp0).mpr hp1
  have hsum_base : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs_gt1
    have h1 : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ s)⁻¹) := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun j => ?_
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]; push_cast; rfl
  set Sbase : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s)
  have hSbase_pos : 0 < Sbase := by
    have h0 : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
    have hle := hsum_base.le_tsum 0 (fun j _ => Real.rpow_nonneg (by positivity) (-s))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos h0 (-s)) hle
  set R : ℝ := (b - a) / 8
  have hR_pos : 0 < R := by dsimp [R]; linarith
  set A : ℝ := R / Sbase
  have hA_pos : 0 < A := div_pos hR_pos hSbase_pos
  let r : ℕ → ℝ := fun j => A * ((j : ℝ) + 1) ^ (-s)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j => mul_pos hA_pos (Real.rpow_pos_of_pos (by positivity) (-s))
  have hr_summ : Summable r := hsum_base.mul_left A
  have hr_tsum : ∑' j : ℕ, r j = R := by
    dsimp [r]; rw [tsum_mul_left]; dsimp [A]; exact div_mul_cancel₀ R hSbase_pos.ne'
  have hr_partial_le : ∀ m : ℕ, ∑ j ∈ Finset.range m, r j ≤ R := fun m =>
    (hr_summ.sum_le_tsum (Finset.range m) (fun j _ => (hr_pos j).le)).trans_eq hr_tsum
  -- Step 2: Partial products h_m(x) and infinite product limit h(x)
  let hm : ℕ → ℝ → ℝ := fun m x => ∏ j ∈ Finset.range m, Real.sinc (2 * Real.pi * r j * x)
  have hhm_cauchy : ∀ x : ℝ, CauchySeq (fun m => hm m x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail := (hr_summ.hasSum.tendsto_sum_nat).cauchySeq
    rw [Metric.cauchySeq_iff] at htail
    set δ : ℝ := ε / (2 * Real.pi * (|x| + 1))
    obtain ⟨N, hN⟩ := htail δ (by positivity)
    refine ⟨N, fun m hmN n hnN => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hnN m hmN (le_of_not_ge hmn)
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := abs_prod_range_sub_le (a := fun j => Real.sinc (2 * Real.pi * r j * x))
      (fun j => abs_sinc_le_one _) hmn
    have h2 : ∑ j ∈ Finset.Ico m n, |Real.sinc (2 * Real.pi * r j * x) - 1| ≤
        (2 * Real.pi * |x|) * ∑ j ∈ Finset.Ico m n, r j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 := abs_sinc_sub_one_le_abs (2 * Real.pi * r j * x)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos (hr_pos j)] at h3
      linarith
    have hsum_diff : ∑ j ∈ Finset.Ico m n, r j =
        (∑ j ∈ Finset.range n, r j) - (∑ j ∈ Finset.range m, r j) := by
      have := Finset.sum_range_add_sum_Ico r hmn
      linarith
    have h3 : ∑ j ∈ Finset.Ico m n, r j < δ := by
      rw [hsum_diff]
      have hdist := hN n hnN m hmN
      rw [Real.dist_eq] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    calc |hm n x - hm m x|
        ≤ (2 * Real.pi * |x|) * ∑ j ∈ Finset.Ico m n, r j := h1.trans h2
      _ ≤ (2 * Real.pi * (|x| + 1)) * ∑ j ∈ Finset.Ico m n, r j := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun j _ => (hr_pos j).le)
          nlinarith [Real.pi_pos]
      _ < (2 * Real.pi * (|x| + 1)) * δ := mul_lt_mul_of_pos_left h3 (by positivity)
      _ = ε := by dsimp [δ]; field_simp [show 2 * Real.pi * (|x| + 1) ≠ 0 by positivity]
  let h : ℝ → ℝ := fun x => limUnder atTop (fun m => hm m x)
  have hhm_tendsto : ∀ x : ℝ, Tendsto (fun m => hm m x) atTop (nhds (h x)) := fun x =>
    (cauchySeq_tendsto_of_complete (hhm_cauchy x)).choose_spec |> fun hlim => by
      have heq : h x = (cauchySeq_tendsto_of_complete (hhm_cauchy x)).choose := hlim.limUnder_eq
      rwa [heq]
  have hh_zero : h 0 = 1 := by
    have h1 : (fun m => hm m 0) = fun _ => (1 : ℝ) := by ext m; simp [hm, Real.sinc_zero]
    have hlim := hhm_tendsto 0
    rw [h1] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hh_even : ∀ x : ℝ, h (-x) = h x := by
    intro x
    have heq : (fun m => hm m (-x)) = fun m => hm m x := by
      ext m; dsimp [hm]; congr 1; ext j
      have hneg : 2 * Real.pi * r j * (-x) = -(2 * Real.pi * r j * x) := by ring
      rw [hneg, Real.sinc_neg]
    have h1 := hhm_tendsto (-x)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 (hhm_tendsto x)
  -- Continuity of h (uniform convergence on every bounded ball [-K, K])
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hbound_unif : ∀ m : ℕ, ∀ x : ℝ, |x - x₀| ≤ 1 →
        |h x - hm m x| ≤ (2 * Real.pi * (|x₀| + 1)) * (R - ∑ j ∈ Finset.range m, r j) := by
      intro m x hx
      have hlim_sub : Tendsto (fun n => |hm n x - hm m x|) atTop (nhds |h x - hm m x|) :=
        ((hhm_tendsto x).sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim_sub ?_
      filter_upwards [eventually_ge_atTop m] with n hmn
      have h1 := abs_prod_range_sub_le (a := fun j => Real.sinc (2 * Real.pi * r j * x))
        (fun j => abs_sinc_le_one _) hmn
      have h2 : ∑ j ∈ Finset.Ico m n, |Real.sinc (2 * Real.pi * r j * x) - 1| ≤
          (2 * Real.pi * |x|) * ∑ j ∈ Finset.Ico m n, r j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h3 := abs_sinc_sub_one_le_abs (2 * Real.pi * r j * x)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos (hr_pos j)] at h3
        linarith
      have hsum_le : ∑ j ∈ Finset.Ico m n, r j ≤ R - ∑ j ∈ Finset.range m, r j := by
        have hadd := Finset.sum_range_add_sum_Ico r hmn
        linarith [hr_partial_le n]
      have hx_le : |x| ≤ |x₀| + 1 := by
        have htri : |x| ≤ |x - x₀| + |x₀| := by simpa [sub_add_cancel] using abs_add_le (x - x₀) x₀
        linarith
      calc |hm n x - hm m x|
          ≤ (2 * Real.pi * |x|) * ∑ j ∈ Finset.Ico m n, r j := h1.trans h2
        _ ≤ (2 * Real.pi * (|x₀| + 1)) * (R - ∑ j ∈ Finset.range m, r j) :=
            mul_le_mul (by nlinarith [Real.pi_pos]) hsum_le
              (Finset.sum_nonneg fun j _ => (hr_pos j).le) (by positivity)
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htail_lim : Tendsto (fun m => R - ∑ j ∈ Finset.range m, r j) atTop (nhds 0) := by
      have := tendsto_const_nhds (x := R) |>.sub hr_summ.hasSum.tendsto_sum_nat
      simpa [hr_tsum] using this
    obtain ⟨m, hm_small⟩ := (htail_lim.eventually
      (Iio_mem_nhds (show 0 < ε / (3 * (2 * Real.pi * (|x₀| + 1))) by positivity))).exists
    have hhm_cont : Continuous (hm m) :=
      continuous_finsetProd _ fun j _ =>
        Real.continuous_sinc.comp (continuous_const.mul continuous_id)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hhm_cont.continuousAt (x := x₀)) (ε / 3) (by linarith)
    refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx1 : |x - x₀| ≤ 1 := (lt_of_lt_of_le hx (min_le_left _ _)).le
    have hxδ : |x - x₀| < δ := lt_of_lt_of_le hx (min_le_right _ _)
    have hmid : |hm m x - hm m x₀| < ε / 3 := by
      have := hδ (by simpa [Real.dist_eq] using hxδ); simpa [Real.dist_eq] using this
    have hb1 : |h x - hm m x| < ε / 3 := by
      have h1 := hbound_unif m x hx1
      have h2 : (2 * Real.pi * (|x₀| + 1)) * (R - ∑ j ∈ Finset.range m, r j) < ε / 3 := by
        have hpos : 0 < 2 * Real.pi * (|x₀| + 1) := by positivity
        have := (lt_div_iff₀' (show 0 < 3 * (2 * Real.pi * (|x₀| + 1)) by positivity)).mp hm_small
        linarith
      exact lt_of_le_of_lt h1 h2
    have hb2 : |h x₀ - hm m x₀| < ε / 3 := by
      have h1 := hbound_unif m x₀ (by simp)
      have h2 : (2 * Real.pi * (|x₀| + 1)) * (R - ∑ j ∈ Finset.range m, r j) < ε / 3 := by
        have := (lt_div_iff₀' (show 0 < 3 * (2 * Real.pi * (|x₀| + 1)) by positivity)).mp hm_small
        linarith
      exact lt_of_le_of_lt h1 h2
    calc |h x - h x₀|
        = |(h x - hm m x) + (hm m x - hm m x₀) - (h x₀ - hm m x₀)| := by ring_nf
      _ ≤ |(h x - hm m x) + (hm m x - hm m x₀)| + |h x₀ - hm m x₀| := abs_sub _ _
      _ ≤ |h x - hm m x| + |hm m x - hm m x₀| + |h x₀ - hm m x₀| := add_le_add (abs_add_le _ _) le_rfl
      _ < ε := by linarith
  -- Step 3: Stretched-exponential decay bound |h x| ≤ 2 exp(-c |x|^p)
  set c : ℝ := Real.log 2 * (Real.pi * A) ^ p
  have hc_pos : 0 < c := mul_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hA_pos) p)
  have hh_decay : ∀ x : ℝ, |h x| ≤ 2 * Real.exp (-c * |x| ^ p) := by
    intro x
    set N : ℕ := Nat.floor ((Real.pi * A * |x|) ^ p)
    have hfactor : ∀ j : ℕ, j < N → |Real.sinc (2 * Real.pi * r j * x)| ≤ 1 / 2 := by
      intro j hj
      apply abs_sinc_le_half_of_two_le
      have hj1 : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hN_le : (N : ℝ) ≤ (Real.pi * A * |x|) ^ p :=
        Nat.floor_le (Real.rpow_nonneg (by positivity) p)
      have hbase_le : ((j : ℝ) + 1) ≤ (Real.pi * A * |x|) ^ p := hj1.trans hN_le
      have hpow_s : ((j : ℝ) + 1) ^ s ≤ Real.pi * A * |x| := by
        have h1 := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : (0 : ℝ) ≤ s)
        rwa [← Real.rpow_mul (by positivity), show p * s = 1 by dsimp [s]; field_simp [hp0.ne'],
          Real.rpow_one] at h1
      have h2_le : 2 ≤ 2 * Real.pi * r j * |x| := by
        dsimp [r]
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
        have hpos_j : 0 < ((j : ℝ) + 1) ^ s := Real.rpow_pos_of_pos (by positivity) s
        have heq : 2 * Real.pi * (A * (((j : ℝ) + 1) ^ s)⁻¹) * |x| =
            2 * (Real.pi * A * |x| / ((j : ℝ) + 1) ^ s) := by ring
        rw [heq]
        have hdiv : 1 ≤ Real.pi * A * |x| / ((j : ℝ) + 1) ^ s := (one_le_div hpos_j).mpr hpow_s
        linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos (hr_pos j)]
      exact h2_le
    have hhm_le : ∀ m : ℕ, N ≤ m → |hm m x| ≤ (1 / 2 : ℝ) ^ N := by
      intro m hNm
      dsimp [hm]
      rw [Finset.abs_prod, ← Finset.prod_range_mul_prod_Ico _ hNm]
      have h1 : ∏ j ∈ Finset.range N, |Real.sinc (2 * Real.pi * r j * x)| ≤ (1 / 2 : ℝ) ^ N := by
        calc _ ≤ ∏ _j ∈ Finset.range N, (1 / 2 : ℝ) :=
              finset_prod_le_prod_real (fun _ _ => abs_nonneg _) (fun j hj => hfactor j (Finset.mem_range.mp hj))
          _ = (1 / 2 : ℝ) ^ N := by simp
      have h2 : ∏ j ∈ Finset.Ico N m, |Real.sinc (2 * Real.pi * r j * x)| ≤ 1 := by
        calc _ ≤ ∏ _j ∈ Finset.Ico N m, (1 : ℝ) :=
              finset_prod_le_prod_real (fun _ _ => abs_nonneg _) (fun j _ => abs_sinc_le_one _)
          _ = 1 := by simp
      calc _ ≤ (1 / 2 : ℝ) ^ N * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ N := mul_one _
    have hh_le_pow : |h x| ≤ (1 / 2 : ℝ) ^ N :=
      le_of_tendsto (hhm_tendsto x).abs (eventually_ge_atTop N |>.mono hhm_le)
    have hN_gt : (Real.pi * A * |x|) ^ p - 1 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one ((Real.pi * A * |x|) ^ p); linarith
    have hpow_exp : (1 / 2 : ℝ) ^ N = Real.exp (-(Real.log 2) * (N : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hmul_rpow : (Real.pi * A * |x|) ^ p = (Real.pi * A) ^ p * |x| ^ p :=
      Real.mul_rpow (by positivity) (abs_nonneg x)
    calc |h x| ≤ Real.exp (-(Real.log 2) * (N : ℝ)) := hpow_exp ▸ hh_le_pow
      _ ≤ Real.exp (-(Real.log 2) * ((Real.pi * A * |x|) ^ p - 1)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      _ = Real.exp (Real.log 2) * Real.exp (-c * |x| ^ p) := by
          rw [← Real.exp_add]; congr 1; dsimp [c]; rw [hmul_rpow]; ring
      _ = 2 * Real.exp (-c * |x| ^ p) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  -- Step 4: m-fold boxcar convolutions μ_m (m ≥ 2) and compact support of g₀ = 𝓕 hC ⊆ [-R, R]
  let u : ℕ → ℝ → ℂ := fun j ξ =>
    ((1 / (2 * r j) : ℝ) : ℂ) * (Icc (-r j) (r j)).indicator (fun _ => (1 : ℂ)) ξ
  have hu_int : ∀ j : ℕ, Integrable (u j) volume := fun j =>
    ((integrableOn_const (C := (1 : ℂ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).const_mul _
  have hu_fourier : ∀ j : ℕ, ∀ x : ℝ, 𝓕 (u j) x = (Real.sinc (2 * Real.pi * r j * x) : ℂ) := fun j x => by
    have h1 := fourier_modulated_boxcar (D := 2 * r j) (by positivity) 0 x
    have harg : Real.pi * (2 * r j) * (x - 0) = 2 * Real.pi * r j * x := by ring
    have hIcc : Icc (-(2 * r j / 2)) (2 * r j / 2) = Icc (-r j) (r j) := by congr 1 <;> ring
    rw [harg, hIcc] at h1
    simpa [u] using h1
  let μ : ℕ → ℝ → ℂ := Nat.rec (u 0) (fun m prev ξ => ∫ t : ℝ, prev t * u (m + 1) (ξ - t))
  have hμ_zero : μ 0 = u 0 := rfl
  have hμ_succ : ∀ m ξ, μ (m + 1) ξ = ∫ t : ℝ, μ m t * u (m + 1) (ξ - t) := fun _ _ => rfl
  have hμ_props : ∀ m : ℕ,
      Integrable (μ m) volume ∧
      (∀ ξ : ℝ, (∑ j ∈ Finset.range (m + 1), r j) < |ξ| → μ m ξ = 0) ∧
      (∀ x : ℝ, 𝓕 (μ m) x = (hm (m + 1) x : ℂ)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨hu_int 0, fun ξ hξ => ?_, fun x => ?_⟩
      · simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hξ
        have hnot : ξ ∉ Icc (-r 0) (r 0) := fun h => by linarith [abs_le.mpr h]
        rw [hμ_zero]; simp [u, Set.indicator_of_notMem hnot]
      · rw [hμ_zero, hu_fourier 0 x]
        simp only [hm, zero_add, Finset.range_one, Finset.prod_singleton]
    | succ k ih =>
      obtain ⟨hInt, hF⟩ := convL1_integrable_and_fourier ih.1 (hu_int (k + 1))
      refine ⟨hInt, fun ξ hξ => ?_, fun x => ?_⟩
      · rw [hμ_succ k ξ]
        have hpt : ∀ t : ℝ, μ k t * u (k + 1) (ξ - t) = 0 := by
          intro t
          by_cases ht : (∑ j ∈ Finset.range (k + 1), r j) < |t|
          · rw [ih.2.1 t ht, zero_mul]
          · push Not at ht
            rw [Finset.sum_range_succ] at hξ
            have hsub : r (k + 1) < |ξ - t| := by
              have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
              linarith
            have hnot : ξ - t ∉ Icc (-r (k + 1)) (r (k + 1)) := fun h => by linarith [abs_le.mpr h]
            simp [u, Set.indicator_of_notMem hnot]
        simp only [hpt, integral_zero]
      · change 𝓕 (fun ξ => ∫ t : ℝ, μ k t * u (k + 1) (ξ - t)) x = (hm (k + 1 + 1) x : ℂ)
        rw [hF x, ih.2.2 x, hu_fourier (k + 1) x]
        simp only [hm, Finset.prod_range_succ, Complex.ofReal_mul]
  have hμ_cont : ∀ m : ℕ, 1 ≤ m → Continuous (μ m) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      exact continuous_boxcar_conv (hr_pos 0) (hr_pos 1)
    | succ k hk ih =>
      have hsupp : HasCompactSupport (μ k) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ξ hξ => by
          by_contra hnot
          have hgt : R < |ξ| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
          exact hξ ((hμ_props k).2.1 ξ (lt_of_le_of_lt (hr_partial_le (k + 1)) hgt)))
      exact continuous_conv_of_continuous_compact ih hsupp (hu_int (k + 1))
  -- Uniform L¹ dominator for hm (m + 1) (m ≥ 1): min 1 (2π r 0 |x|)⁻¹ * min 1 (2π r 1 |x|)⁻¹ ≤ C_dom / (1 + x^2)
  set C_dom : ℝ := 2 * (1 + (2 * Real.pi * r 0)⁻¹ * (2 * Real.pi * r 1)⁻¹)
  have hhm_dom : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |hm (m + 1) x| ≤ C_dom / (1 + x ^ 2) := by
    intro m hm1 x
    have h2le : 2 ≤ m + 1 := by omega
    dsimp [hm]
    rw [Finset.abs_prod, ← Finset.prod_range_mul_prod_Ico _ h2le]
    have htail_le : ∏ j ∈ Finset.Ico 2 (m + 1), |Real.sinc (2 * Real.pi * r j * x)| ≤ 1 := by
      calc _ ≤ ∏ _j ∈ Finset.Ico 2 (m + 1), (1 : ℝ) :=
            finset_prod_le_prod_real (fun _ _ => abs_nonneg _) (fun j _ => abs_sinc_le_one _)
        _ = 1 := by simp
    have h01 : ∏ j ∈ Finset.range 2, |Real.sinc (2 * Real.pi * r j * x)| =
        |Real.sinc (2 * Real.pi * r 0 * x)| * |Real.sinc (2 * Real.pi * r 1 * x)| := by
      simp [Finset.prod_range_succ]
    have hle01 : |Real.sinc (2 * Real.pi * r 0 * x)| * |Real.sinc (2 * Real.pi * r 1 * x)| ≤
        C_dom / (1 + x ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
      by_cases hx1 : |x| ≤ 1
      · have hxsq : 1 + x ^ 2 ≤ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        have hp1 : |Real.sinc (2 * Real.pi * r 0 * x)| * |Real.sinc (2 * Real.pi * r 1 * x)| ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul (abs_sinc_le_one _) (abs_sinc_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hCd : 2 ≤ C_dom := by
          dsimp [C_dom]
          have : 0 ≤ (2 * Real.pi * r 0)⁻¹ * (2 * Real.pi * r 1)⁻¹ := by positivity
          linarith
        nlinarith
      · push Not at hx1
        have hx_ne : x ≠ 0 := by intro h; subst h; norm_num at hx1
        have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by rw [← sq_abs]; nlinarith
        have hs0 : |Real.sinc (2 * Real.pi * r 0 * x)| ≤ (2 * Real.pi * r 0)⁻¹ / |x| := by
          rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx_ne), abs_div, abs_mul,
            abs_of_pos (by positivity : 0 < 2 * Real.pi * r 0)]
          calc |Real.sin (2 * Real.pi * r 0 * x)| / (2 * Real.pi * r 0 * |x|)
              ≤ 1 / (2 * Real.pi * r 0 * |x|) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
            _ = (2 * Real.pi * r 0)⁻¹ / |x| := by rw [div_eq_mul_inv, mul_inv, one_mul, div_eq_mul_inv]
        have hs1 : |Real.sinc (2 * Real.pi * r 1 * x)| ≤ (2 * Real.pi * r 1)⁻¹ / |x| := by
          rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx_ne), abs_div, abs_mul,
            abs_of_pos (by positivity : 0 < 2 * Real.pi * r 1)]
          calc |Real.sin (2 * Real.pi * r 1 * x)| / (2 * Real.pi * r 1 * |x|)
              ≤ 1 / (2 * Real.pi * r 1 * |x|) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
            _ = (2 * Real.pi * r 1)⁻¹ / |x| := by rw [div_eq_mul_inv, mul_inv, one_mul, div_eq_mul_inv]
        have hprod := mul_le_mul hs0 hs1 (abs_nonneg _) (by positivity)
        have heq_x : ((2 * Real.pi * r 0)⁻¹ / |x|) * ((2 * Real.pi * r 1)⁻¹ / |x|) * (2 * x ^ 2) =
            2 * ((2 * Real.pi * r 0)⁻¹ * (2 * Real.pi * r 1)⁻¹) := by
          have hx2 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
          field_simp [abs_pos.mpr hx_ne |>.ne']
          rw [← hx2]; ring
        calc _ ≤ ((2 * Real.pi * r 0)⁻¹ / |x|) * ((2 * Real.pi * r 1)⁻¹ / |x|) * (2 * x ^ 2) :=
              mul_le_mul hprod h1x (by positivity) (by positivity)
          _ = 2 * ((2 * Real.pi * r 0)⁻¹ * (2 * Real.pi * r 1)⁻¹) := heq_x
          _ ≤ C_dom := by dsimp [C_dom]; linarith
    calc _ ≤ (∏ j ∈ Finset.range 2, |Real.sinc (2 * Real.pi * r j * x)|) * 1 :=
          mul_le_mul le_rfl htail_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by rw [mul_one, h01]
      _ ≤ C_dom / (1 + x ^ 2) := hle01
  -- Fourier inversion on μ_m (m ≥ 1) + DCT gives g₀ := 𝓕 hC vanishes outside [-R, R]!
  let hC : ℝ → ℂ := fun x => (h x : ℂ)
  let g₀ : ℝ → ℂ := 𝓕 hC
  have hg₀_eq_inv : ∀ ξ : ℝ, g₀ ξ = 𝓕⁻ hC ξ := fun ξ => by
    dsimp [g₀]
    rw [fourier_eq_integral_cexp, fourierInv_eq_integral_cexp]
    have h1 : (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * hC x) =
        fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * (ξ : ℂ)) * hC (-x) := by
      ext x; simp only [hC, hh_even x]; congr 2; push_cast; ring
    rw [h1]
    simpa using Measure.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * hC x) (-1)
  have hg₀_zero_out : ∀ ξ : ℝ, R < |ξ| → g₀ ξ = 0 := by
    intro ξ hξ
    rw [hg₀_eq_inv ξ]
    have hdom_int : Integrable (fun x : ℝ => C_dom / (1 + x ^ 2)) volume := by
      have : (fun x : ℝ => C_dom / (1 + x ^ 2)) = fun x => C_dom * (1 + x ^ 2)⁻¹ := by
        ext x; rw [div_eq_mul_inv]
      rw [this]; exact integrable_inv_one_add_sq.const_mul C_dom
    have hμ_inv : ∀ m : ℕ, 1 ≤ m → μ m ξ = 𝓕⁻ (fun x : ℝ => (hm (m + 1) x : ℂ)) ξ := by
      intro m hm1
      have hF_int : Integrable (𝓕 (μ m)) volume := by
        have hF_eq : 𝓕 (μ m) = fun x : ℝ => (hm (m + 1) x : ℂ) := funext (hμ_props m).2.2
        rw [hF_eq]
        refine Integrable.mono' hdom_int ?_ (Eventually.of_forall fun x => ?_)
        · exact (Complex.continuous_ofReal.comp
            (continuous_finsetProd _ fun j _ =>
              Real.continuous_sinc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · rw [Complex.norm_real, Real.norm_eq_abs]; exact hhm_dom m hm1 x
      have hinv := (hμ_cont m hm1).fourierInv_fourier_eq (hμ_props m).1 hF_int
      have hpt := congrFun hinv ξ
      have hF_eq : 𝓕 (μ m) = fun x : ℝ => (hm (m + 1) x : ℂ) := funext (hμ_props m).2.2
      rw [hF_eq] at hpt
      exact hpt.symm
    have hlim_inv : Tendsto (fun m : ℕ => 𝓕⁻ (fun x : ℝ => (hm (m + 2) x : ℂ)) ξ) atTop (nhds (𝓕⁻ hC ξ)) := by
      simp_rw [fourierInv_eq_integral_cexp]
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ => C_dom / (1 + x ^ 2)) ?_ hdom_int ?_ ?_
      · intro m
        exact (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            (continuous_finsetProd _ fun j _ =>
              Real.continuous_sinc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun x => ?_
        rw [norm_mul]
        have harg : 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) = ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hhm_dom (m + 1) (Nat.succ_pos m) x
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_const_nhds.mul ?_
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((hhm_tendsto x).comp (tendsto_add_atTop_nat 2))
    have hzero_seq : (fun m : ℕ => 𝓕⁻ (fun x : ℝ => (hm (m + 2) x : ℂ)) ξ) = fun _ => (0 : ℂ) := by
      ext m
      rw [← hμ_inv (m + 1) (Nat.succ_pos m)]
      exact (hμ_props (m + 1)).2.1 ξ (lt_of_le_of_lt (hr_partial_le (m + 2)) hξ)
    rw [hzero_seq] at hlim_inv
    exact tendsto_nhds_unique hlim_inv tendsto_const_nhds
  -- Step 5: Smoothness of g₀ = 𝓕 hC via Real.contDiff_fourier
  have hg₀_smooth : ContDiff ℝ (⊤ : ℕ∞) g₀ := by
    refine Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ => ?_
    obtain ⟨Ck, hCk_nn, hCk⟩ := rpow_mul_exp_neg_rpow_le_inv_sq hc_pos hp0 k
    have hdom_k : Integrable (fun x : ℝ => (2 * Ck) * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul (2 * Ck)
    refine Integrable.mono' hdom_k ?_ (Eventually.of_forall fun x => ?_)
    · exact ((continuous_norm.pow k).mul (Complex.continuous_ofReal.comp hh_cont).norm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      calc |x| ^ k * |h x|
          ≤ |x| ^ k * (2 * Real.exp (-c * |x| ^ p)) :=
            mul_le_mul_of_nonneg_left (hh_decay x) (pow_nonneg (abs_nonneg x) k)
        _ = 2 * (|x| ^ k * Real.exp (-c * |x| ^ p)) := by ring
        _ ≤ 2 * (Ck / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hCk x) (by norm_num)
        _ = (2 * Ck) * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  have hg₀_supp : HasCompactSupport g₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ξ hξ => by
      by_contra hnot
      have hgt : R < |ξ| := by by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
      exact hξ (hg₀_zero_out ξ hgt))
  have hhC_int : Integrable hC volume := by
    obtain ⟨C0, _, hC0⟩ := rpow_mul_exp_neg_rpow_le_inv_sq hc_pos hp0 0
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * C0))
      (Complex.continuous_ofReal.comp hh_cont).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h0 := hC0 x; simp only [pow_zero, one_mul] at h0
    calc |h x| ≤ 2 * Real.exp (-c * |x| ^ p) := hh_decay x
      _ ≤ 2 * (C0 / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left h0 (by norm_num)
      _ = (2 * C0) * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  have hFg₀_eq_hC : ∀ x : ℝ, 𝓕 g₀ x = hC x := by
    intro x
    have hg₀_int : Integrable g₀ volume := hg₀_smooth.continuous.integrable_of_hasCompactSupport hg₀_supp
    have hhC_cont : Continuous hC := Complex.continuous_ofReal.comp hh_cont
    have hinv := hhC_cont.fourierInv_fourier_eq hhC_int hg₀_int
    have hpt := congrFun hinv (-x)
    have h1 : 𝓕 g₀ x = 𝓕⁻ (𝓕 hC) (-x) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h1, hpt]; simp [hC, hh_even x]
  -- Step 6: Build modulated shift tile fS via helper lemma!
  obtain ⟨fS, hRE, hfS_decay, hTile⟩ :=
    stretched_exp_tile_from_base_g0 hBD hab rfl hVanish hh_zero hh_even hh_decay
      hg₀_smooth hg₀_supp hg₀_zero_out hFg₀_eq_hC
  refine ⟨c, Λ, fS, hc_pos, hUD, hBD, ?_, ?_, hRE, hfS_decay, hTile⟩
  · simp [lowerBeurlingDensity1D, hBeur, csInf_Icc hD.le]
  · simp [upperBeurlingDensity1D, hBeur, csSup_Icc hD.le]

end KLLevelZero.Lane2
end