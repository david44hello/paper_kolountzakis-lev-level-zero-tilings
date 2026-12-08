/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import KLLevelZero.Defs.SpectralObjects
public import KLLevelZero.Proofs.Lane1.BumpAndCycle
public import KLLevelZero.Proofs.Lane1.DiffeoAndSpectra
public import KLLevelZero.Proofs.Lane1.PoissonResidual
public import KLLevelZero.Proofs.Lane1.FrameBounds
public import KLLevelZero.Proofs.Lane1.FrameWirtingerInverse

/-!
# Quadratic Remainder, Banach Contraction, Theorem 1, and Corollary 1.1

100%-unconditional proofs of:
- Lemma 2.4 (`lem_2_4_contraction_proof`): quadratic remainder `Q` Lipschitz bound and Banach
  `1/2`-contraction in the Hermitian Hilbert space `H_J`;
- Theorem 1 (`thm_1_level_zero_spectra_proof`): negative resolution of [KL21] with prescribed
  simultaneous Beurling and symmetric density spectra and a real even Schwartz level-zero tile;
- Corollary 1.1 (`cor_1_1_ordinary_vs_uniform_proof`): separation of ordinary and uniform density.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set
open scoped FourierTransform SchwartzMap

/-! ### Part 1: Quadratic Kernel `q(t) = exp(-it) - 1 + it` and Operator `Q(α)` -/

lemma hasDerivAt_quadKernel (t : ℝ) :
    HasDerivAt quadKernel (-Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)) t := by
  unfold quadKernel
  have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I)
  have hExp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)))
      (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I)) t := h1.cexp
  have hLin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul Complex.I
  convert (hExp.sub_const 1).add hLin using 1; ring

lemma norm_deriv_quadKernel_le (t : ℝ) :
    ‖-Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)‖ ≤ |t| := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  -- exp(-it) - 1 = ∫_0^t (-I) exp(-iu) du
  have hInt : Complex.exp (-Complex.I * (t : ℂ)) - 1 =
      ∫ u in (0 : ℝ)..t, (-Complex.I) * Complex.exp (-Complex.I * (u : ℂ)) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := fun u : ℝ => Complex.exp (-Complex.I * (u : ℂ)))
      (f' := fun u : ℝ => (-Complex.I) * Complex.exp (-Complex.I * (u : ℂ)))
      (fun u _ => by
        have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) u := by
          simpa using (hasDerivAt_id' u).ofReal_comp.const_mul (-Complex.I)
        simpa [mul_comm] using h1.cexp)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t)
    simpa using hFTC.symm
  rw [hInt]
  have hLe := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (f := fun u : ℝ =>
      (-Complex.I) * Complex.exp (-Complex.I * (u : ℂ))) (a := (0 : ℝ)) (b := t)
    (fun u _ => by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hEq : -Complex.I * (u : ℂ) = (((-u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I])
  simpa using hLe

/-- Exact quadratic Lipschitz estimate: `‖q(t) - q(s)‖ ≤ ((|t| + |s|) / 2) * |t - s|`. -/
lemma norm_quadKernel_sub_le (t s : ℝ) :
    ‖quadKernel t - quadKernel s‖ ≤ ((|t| + |s|) / 2) * |t - s| := by
  -- Parametrize γ(u) = s + u * (t - s) for u ∈ [0, 1]
  have hFTC : quadKernel t - quadKernel s =
      ∫ u in (0 : ℝ)..(1 : ℝ),
        (-Complex.I * (Complex.exp (-Complex.I * ((s + u * (t - s) : ℝ) : ℂ)) - 1)) * ((t - s : ℝ) : ℂ) := by
    have hD : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => quadKernel (s + x * (t - s)))
          ((-Complex.I * (Complex.exp (-Complex.I * ((s + u * (t - s) : ℝ) : ℂ)) - 1)) * ((t - s : ℝ) : ℂ)) u := by
      intro u _
      have hLin : HasDerivAt (fun x : ℝ => s + x * (t - s)) (t - s) u := by
        simpa using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
      have hComp := HasDerivAt.scomp u (hasDerivAt_quadKernel (s + u * (t - s))) hLin
      change HasDerivAt (fun x : ℝ => quadKernel (s + x * (t - s))) _ u at hComp
      convert hComp using 1
      rw [Complex.real_smul]; ring
    have hC : Continuous (fun u : ℝ =>
        (-Complex.I * (Complex.exp (-Complex.I * ((s + u * (t - s) : ℝ) : ℂ)) - 1)) * ((t - s : ℝ) : ℂ)) :=
      (continuous_const.mul ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.mul continuous_const))))).sub continuous_const)).mul
        continuous_const
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable 0 1)
    simpa [show s + 1 * (t - s) = t by ring, show s + 0 * (t - s) = s by ring] using h1.symm
  rw [hFTC]
  have hLe : ‖∫ u in (0 : ℝ)..(1 : ℝ),
        (-Complex.I * (Complex.exp (-Complex.I * ((s + u * (t - s) : ℝ) : ℂ)) - 1)) * ((t - s : ℝ) : ℂ)‖ ≤
      ∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) * |s| + u * |t|) * |t - s| := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine norm_integral_le_of_norm_le
      ((((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := norm_deriv_quadKernel_le (s + u * (t - s))
    have hConv : s + u * (t - s) = (1 - u) * s + u * t := by ring
    have h2 : |s + u * (t - s)| ≤ (1 - u) * |s| + u * |t| := by
      rw [hConv]
      calc |(1 - u) * s + u * t| ≤ |(1 - u) * s| + |u * t| := abs_add_le _ _
        _ = (1 - u) * |s| + u * |t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1.le]
    exact le_trans h1 h2
  have hEval : (∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) * |s| + u * |t|) * |t - s|) =
      ((|t| + |s|) / 2) * |t - s| := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hEq : (fun u : ℝ => (1 - u) * |s| + u * |t|) = fun u => |s| + (|t| - |s|) * u := by
      ext u; ring
    have hAdd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun _ : ℝ => |s|) (g := fun u : ℝ => (|t| - |s|) * u)
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hEq, hAdd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  linarith

lemma norm_quadKernel_le (t : ℝ) : ‖quadKernel t‖ ≤ t ^ 2 / 2 := by
  have h := norm_quadKernel_sub_le t 0
  have h0 : quadKernel 0 = 0 := by unfold quadKernel; simp
  rw [h0, sub_zero, abs_zero, add_zero, sub_zero] at h
  have hEq : |t| / 2 * |t| = t ^ 2 / 2 := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
  rwa [hEq] at h

lemma quadKernel_neg (t : ℝ) : quadKernel (-t) = starRingEnd ℂ (quadKernel t) := by
  unfold quadKernel
  rw [map_add, map_sub, map_one, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_neg]

/-- Pointwise coordinate bound for `Ell2Z`: `|α n| ≤ ‖α‖`. -/
lemma abs_apply_le_norm_ell2 (α : Ell2Z) (n : ℤ) : |α n| ≤ ‖α‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) α n

/-- Cauchy–Schwarz for `Ell2Z`: `∑' n, |α n * β n| ≤ ‖α‖ * ‖β‖`. -/
lemma summable_abs_mul_ell2 (α β : Ell2Z) :
    Summable (fun n : ℤ => |α n| * |β n|) ∧
    (∑' n : ℤ, |α n| * |β n|) ≤ ‖α‖ * ‖β‖ := by
  have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
  have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA hB
  have hFin : ∀ s : Finset ℤ, ∑ n ∈ s, |α n| * |β n| ≤ ‖α‖ * ‖β‖ := by
    intro s
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => |α n|) (fun n => |β n|)
    have hLeA : ∑ n ∈ s, |α n| ^ 2 ≤ ‖α‖ ^ 2 := by
      rw [← hA.tsum_eq]; exact hA.summable.sum_le_tsum s fun _ _ => sq_nonneg _
    have hLeB : ∑ n ∈ s, |β n| ^ 2 ≤ ‖β‖ ^ 2 := by
      rw [← hB.tsum_eq]; exact hB.summable.sum_le_tsum s fun _ _ => sq_nonneg _
    have hSq : (∑ n ∈ s, |α n| * |β n|) ^ 2 ≤ (‖α‖ * ‖β‖) ^ 2 := by
      calc (∑ n ∈ s, |α n| * |β n|) ^ 2
          ≤ (∑ n ∈ s, |α n| ^ 2) * (∑ n ∈ s, |β n| ^ 2) := hCS
        _ ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := mul_le_mul hLeA hLeB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (‖α‖ * ‖β‖) ^ 2 := by ring
    have hNN : 0 ≤ ∑ n ∈ s, |α n| * |β n| := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg α) (norm_nonneg β)]
  exact ⟨summable_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hFin,
    Real.tsum_le_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hFin⟩

/-- Pointwise Lipschitz bound on `quadOp`:
`‖quadOp lam α ξ - quadOp lam β ξ‖ ≤ 2 * π² * b² * (‖α‖ + ‖β‖) * ‖α - β‖` for `|ξ| ≤ b`. -/
lemma norm_quadOp_sub_le {b : ℝ} (_hb : 0 ≤ b) (lam : ℤ → ℝ) (α β : Ell2Z)
    {ξ : ℝ} (hξ : |ξ| ≤ b) :
    ‖quadOp lam α ξ - quadOp lam β ξ‖ ≤
      2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ + ‖β‖) * ‖α - β‖ := by
  have hSumA : Summable (fun n : ℤ => quadKernel (2 * Real.pi * ξ * α n) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))) := by
    have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
    refine Summable.of_norm_bounded (hA.summable.mul_left (2 * Real.pi ^ 2 * b ^ 2)) fun n => ?_
    rw [norm_mul]
    have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
      have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
          (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE1, mul_one]
    calc ‖quadKernel (2 * Real.pi * ξ * α n)‖
        ≤ (2 * Real.pi * ξ * α n) ^ 2 / 2 := norm_quadKernel_le _
      _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
      _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2 := by
          have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
  have hSumB : Summable (fun n : ℤ => quadKernel (2 * Real.pi * ξ * β n) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))) := by
    have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hB
    refine Summable.of_norm_bounded (hB.summable.mul_left (2 * Real.pi ^ 2 * b ^ 2)) fun n => ?_
    rw [norm_mul]
    have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
      have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
          (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE1, mul_one]
    calc ‖quadKernel (2 * Real.pi * ξ * β n)‖
        ≤ (2 * Real.pi * ξ * β n) ^ 2 / 2 := norm_quadKernel_le _
      _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |β n| ^ 2 := by rw [sq_abs]; ring
      _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |β n| ^ 2 := by
          have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
  unfold quadOp
  rw [← hSumA.tsum_sub hSumB]
  obtain ⟨hCS1, hLe1⟩ := summable_abs_mul_ell2 α (α - β)
  obtain ⟨hCS2, hLe2⟩ := summable_abs_mul_ell2 β (α - β)
  have hMaj : Summable (fun n : ℤ => 2 * Real.pi ^ 2 * b ^ 2 * (|α n| * |(α - β) n| + |β n| * |(α - β) n|)) :=
    (hCS1.add hCS2).mul_left _
  have hTermLe : ∀ n : ℤ,
      ‖quadKernel (2 * Real.pi * ξ * α n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) -
        quadKernel (2 * Real.pi * ξ * β n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ ≤
      2 * Real.pi ^ 2 * b ^ 2 * (|α n| * |(α - β) n| + |β n| * |(α - β) n|) := by
    intro n
    rw [← sub_mul, norm_mul]
    have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
      have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
          (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE1, mul_one]
    have hQ := norm_quadKernel_sub_le (2 * Real.pi * ξ * α n) (2 * Real.pi * ξ * β n)
    have hRHS : ((|2 * Real.pi * ξ * α n| + |2 * Real.pi * ξ * β n|) / 2) *
          |2 * Real.pi * ξ * α n - 2 * Real.pi * ξ * β n| =
        2 * Real.pi ^ 2 * ξ ^ 2 * (|α n| * |(α - β) n| + |β n| * |(α - β) n|) := by
      have h1 : |2 * Real.pi * ξ * α n| = 2 * Real.pi * |ξ| * |α n| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h2 : |2 * Real.pi * ξ * β n| = 2 * Real.pi * |ξ| * |β n| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h3 : |2 * Real.pi * ξ * α n - 2 * Real.pi * ξ * β n| = 2 * Real.pi * |ξ| * |(α - β) n| := by
        rw [show 2 * Real.pi * ξ * α n - 2 * Real.pi * ξ * β n = 2 * Real.pi * ξ * (α n - β n) by ring,
          abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; rfl
      rw [h1, h2, h3]
      have hsq : |ξ| * |ξ| = ξ ^ 2 := by rw [← sq, sq_abs]
      calc (2 * Real.pi * |ξ| * |α n| + 2 * Real.pi * |ξ| * |β n|) / 2 *
            (2 * Real.pi * |ξ| * |(α - β) n|)
          = 2 * Real.pi ^ 2 * (|ξ| * |ξ|) * (|α n| * |(α - β) n| + |β n| * |(α - β) n|) := by ring
        _ = 2 * Real.pi ^ 2 * ξ ^ 2 * (|α n| * |(α - β) n| + |β n| * |(α - β) n|) := by rw [hsq]
    rw [hRHS] at hQ
    have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
    have hNN : 0 ≤ |α n| * |(α - β) n| + |β n| * |(α - β) n| := by positivity
    exact le_trans hQ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) hNN)
  have hSumNorm : Summable (fun n : ℤ =>
      ‖quadKernel (2 * Real.pi * ξ * α n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) -
        quadKernel (2 * Real.pi * ξ * β n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTermLe hMaj
  calc ‖∑' n : ℤ, (quadKernel (2 * Real.pi * ξ * α n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) -
          quadKernel (2 * Real.pi * ξ * β n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))‖
      ≤ ∑' n : ℤ, ‖quadKernel (2 * Real.pi * ξ * α n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) -
          quadKernel (2 * Real.pi * ξ * β n) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ :=
        norm_tsum_le_tsum_norm hSumNorm
    _ ≤ ∑' n : ℤ, 2 * Real.pi ^ 2 * b ^ 2 * (|α n| * |(α - β) n| + |β n| * |(α - β) n|) :=
        hSumNorm.tsum_le_tsum hTermLe hMaj
    _ = 2 * Real.pi ^ 2 * b ^ 2 * ((∑' n : ℤ, |α n| * |(α - β) n|) + (∑' n : ℤ, |β n| * |(α - β) n|)) := by
        rw [tsum_mul_left, hCS1.tsum_add hCS2]
    _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ * ‖α - β‖ + ‖β‖ * ‖α - β‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hLe1 hLe2) (by positivity)
    _ = 2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ + ‖β‖) * ‖α - β‖ := by ring

/-- **Lemma 2.4(1):** Continuity, Hermitian symmetry, zero value, and `L²(J)` Lipschitz bound for `quadOp`. -/
lemma lem_2_4_part1 (a b : ℝ) (lam : ℤ → ℝ) (ha : 0 < a) (hab : a < b) :
    (∀ ξ ∈ symBand a b, quadOp lam 0 ξ = 0) ∧
    (∀ α : Ell2Z, ContinuousOn (quadOp lam α) (symBand a b) ∧
      ∀ ξ ∈ symBand a b, quadOp lam α (-ξ) = starRingEnd ℂ (quadOp lam α ξ)) ∧
    (∀ α β : Ell2Z,
      let KQ := 2 * Real.pi ^ 2 * b ^ 2 * Real.sqrt (2 * (b - a))
      (∫ ξ in symBand a b, ‖quadOp lam α ξ - quadOp lam β ξ‖ ^ 2) ≤
        (KQ * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2) := by
  have hb0 : 0 < b := lt_trans ha hab
  set J := symBand a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hVolJ : (volume J).toReal = 2 * (b - a) := by
    have hDisj : Disjoint (Icc (-b) (-a)) (Icc a b) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    rw [show J = Icc (-b) (-a) ∪ Icc a b from rfl, measure_union hDisj measurableSet_Icc,
      ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
      Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hFinVol : volume J < ⊤ := (isCompact_Icc.union isCompact_Icc).measure_lt_top
  refine ⟨?_, ?_, ?_⟩
  · intro ξ _
    unfold quadOp
    simp [quadKernel]
  · intro α
    constructor
    · -- ContinuousOn via Weierstrass M-test
      have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
      have hUnif : TendstoUniformlyOn
          (fun (s : Finset ℤ) (ξ : ℝ) => ∑ n ∈ s, quadKernel (2 * Real.pi * ξ * α n) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))
          (quadOp lam α) atTop J := by
        refine tendstoUniformlyOn_tsum (u := fun n : ℤ => 2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2)
          (hA.summable.mul_left _) fun n ξ hξ => ?_
        have hξb : |ξ| ≤ b := by
          rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [norm_mul]
        have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
          have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
              (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE1, mul_one]
        calc ‖quadKernel (2 * Real.pi * ξ * α n)‖
            ≤ (2 * Real.pi * ξ * α n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2 := by
              have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξb 2
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
      refine hUnif.continuousOn (Filter.Eventually.of_forall (fun s =>
        continuousOn_finsetSum s fun n _ => ?_)).frequently
      refine (Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)
      · unfold quadKernel
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).sub continuous_const).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)))
      · exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    · -- Hermitian symmetry
      intro ξ _
      unfold quadOp
      have hC : starRingEnd ℂ (∑' n : ℤ, quadKernel (2 * Real.pi * ξ * α n) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))) =
          ∑' n : ℤ, starRingEnd ℂ (quadKernel (2 * Real.pi * ξ * α n) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))) := Complex.conj_tsum _
      refine (tsum_congr fun n => ?_).trans hC.symm
      rw [map_mul, ← quadKernel_neg, ← Complex.exp_conj]
      congr 2
      · ring
      · simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg]; ring
  · intro α β
    dsimp only
    set C := 2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ + ‖β‖) * ‖α - β‖
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    have hLe : ∀ ξ ∈ J, ‖quadOp lam α ξ - quadOp lam β ξ‖ ^ 2 ≤ C ^ 2 := fun ξ hξ => by
      have hξb : |ξ| ≤ b := by
        rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_quadOp_sub_le hb0.le lam α β hξb) 2
    have hContDiff : ContinuousOn (fun ξ => ‖quadOp lam α ξ - quadOp lam β ξ‖ ^ 2) J := by
      have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
      have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA hB
      have hContQ : ∀ γ : Ell2Z, ContinuousOn (quadOp lam γ) J := fun γ => by
        have hG := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) γ
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hG
        have hUnif : TendstoUniformlyOn
            (fun (s : Finset ℤ) (ξ : ℝ) => ∑ n ∈ s, quadKernel (2 * Real.pi * ξ * γ n) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))
            (quadOp lam γ) atTop J := by
          refine tendstoUniformlyOn_tsum (u := fun n : ℤ => 2 * Real.pi ^ 2 * b ^ 2 * |γ n| ^ 2)
            (hG.summable.mul_left _) fun n ξ hξ => ?_
          have hξb : |ξ| ≤ b := by
            rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [norm_mul]
          have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
            have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
                (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hEq, Complex.norm_exp_ofReal_mul_I]
          rw [hE1, mul_one]
          calc ‖quadKernel (2 * Real.pi * ξ * γ n)‖
              ≤ (2 * Real.pi * ξ * γ n) ^ 2 / 2 := norm_quadKernel_le _
            _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |γ n| ^ 2 := by rw [sq_abs]; ring
            _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |γ n| ^ 2 := by
                have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξb 2
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
        refine hUnif.continuousOn (Filter.Eventually.of_forall (fun s =>
          continuousOn_finsetSum s fun n _ => ?_)).frequently
        refine (Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)
        · unfold quadKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)))).sub continuous_const).add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_id).mul continuous_const)))
        · exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact (((hContQ α).sub (hContQ β)).norm).pow 2
    have hInt : (∫ ξ in J, ‖quadOp lam α ξ - quadOp lam β ξ‖ ^ 2) ≤ ∫ _ in J, C ^ 2 :=
      setIntegral_mono_on (hContDiff.integrableOn_compact (isCompact_Icc.union isCompact_Icc))
        (integrableOn_const (hs := hFinVol.ne)) hMeasJ hLe
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hVolJ] at hInt
    have hEq : 2 * (b - a) * C ^ 2 =
        (2 * Real.pi ^ 2 * b ^ 2 * Real.sqrt (2 * (b - a)) * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2 := by
      dsimp only [C]
      have hSq : (Real.sqrt (2 * (b - a))) ^ 2 = 2 * (b - a) := Real.sq_sqrt (by linarith)
      calc 2 * (b - a) * (2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2
          = (Real.sqrt (2 * (b - a))) ^ 2 * (2 * Real.pi ^ 2 * b ^ 2 * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2 := by
            rw [hSq]
        _ = (2 * Real.pi ^ 2 * b ^ 2 * Real.sqrt (2 * (b - a)) * (‖α‖ + ‖β‖) * ‖α - β‖) ^ 2 := by ring
    linarith

/-! ### Part 2: Lemma 2.4(2) — Banach Contraction in `H_J` -/

private lemma memLp_of_continuousOn_isCompact {s : Set ℝ} (hs : IsCompact s)
    {f : ℝ → ℂ} (hf : ContinuousOn f s) : MemLp f 2 (volume.restrict s) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs.measure_lt_top]⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable hs.measurableSet) (max M 0)
    ((ae_restrict_iff' hs.measurableSet).mpr (Filter.Eventually.of_forall fun x hx =>
      le_trans (hM x hx) (le_max_left _ _)))

/-- Parameterized Lemma 2.4(2) allowing an arbitrary target perturbation bound `δTarget > 0`
(used both for Theorem 1 with `δTarget = 1 / (8 Dmax)` and for Theorem 4 Part (2)). -/
theorem lem_2_4_contraction_small
    (m : ℕ) (Dmin dmin dmax Dmax a b δTarget : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hWin : InHalfWindow m Dmin Dmax a b) (hδTarget : 0 < δTarget) :
    ∃ (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
      (F : ℝ → ℂ)
      (Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)))
      (α : Ell2Z),
      φ.φ = cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ ∧
      (∀ ψ : ℝ → ℂ, IsSmoothCompactSupportIn (symBandOpen a b) ψ →
        deltaHatEval1D (Set.range (fun n : ℤ => φ.φ n)) ψ =
          ∫ ξ in symBand a b, ψ ξ * F ξ) ∧
      (∀ (β : Ell2Z) (h : Lp ℂ 2 (volume.restrict (symBand a b))),
        h ∈ HermL2 (symBand a b) →
        (∫ ξ in symBand a b, (Aadj β : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
          ∑' n : ℤ, (β n : ℂ) * starRingEnd ℂ (sampleCoord (symBand a b) (fun k => φ.φ k) h n)) ∧
      (∀ n : ℤ, |α n| ≤ ‖α‖) ∧
      ‖α‖ ≤ min (1 / (8 * Dmax)) δTarget ∧
      (∀ᵐ (ξ : ℝ) ∂(volume.restrict (symBand a b)),
        (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ +
          quadOp (fun k => φ.φ k) α ξ = -F ξ) := by
  have hDmax : 0 < Dmax := by linarith
  have ha0 : 0 < a := by
    rcases hWin with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hab : a < b := by rcases hWin with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> exact h2
  have hb0 : 0 < b := lt_trans ha0 hab
  have haM : (m : ℝ) * Dmax < a := by
    rcases hWin with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact h1
    · linarith [show ((m : ℝ) + 1 / 2) * Dmax = (m : ℝ) * Dmax + Dmax / 2 by ring]
  have hbM : b < ((m : ℝ) + 1) * Dmin := by
    rcases hWin with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · linarith [show ((m : ℝ) + 1) * Dmin = ((m : ℝ) + 1 / 2) * Dmin + Dmin / 2 by ring]
    · exact h3
  set J := symBand a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hCompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
  -- Step 1: get Kfr from Lemma 2.3(1)
  obtain ⟨Kfr, hKfr0, hFrame1⟩ := lem_2_3_part1 m Dmin dmin dmax Dmax a b hDmin hd₁ hd₂ hd₃ hWin
  -- Step 2: choose explicit constants Afr, Bfr, CR, KQ, ρ, C₀
  set Afr : ℝ := Dmin / 2
  set Bfr : ℝ := 2 * Dmax
  have hAfr : 0 < Afr := by dsimp only [Afr]; linarith
  have hAB : Afr ≤ Bfr := by dsimp only [Afr, Bfr]; linarith
  set CR : ℝ := 1 / (2 * Real.pi * a * Real.sqrt Afr)
  have hCR : 0 < CR := by dsimp only [CR]; positivity
  set KQ : ℝ := 2 * Real.pi ^ 2 * b ^ 2 * Real.sqrt (2 * (b - a))
  have hKQ : 0 < KQ := by dsimp only [KQ]; positivity
  set δEff : ℝ := min (1 / (8 * Dmax)) δTarget
  have hδEff : 0 < δEff := lt_min (by positivity) hδTarget
  set ρ : ℝ := min (1 / (4 * KQ * CR ^ 2)) (δEff / CR)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  set K0 : ℝ := max (poissonK0 a b m Dmin Dmax) 0
  set C₀ : ℝ := max (max 1 (2 * Kfr / Dmin)) (max (Kfr / Dmax) (2 * Real.sqrt (2 * (b - a)) * K0 / ρ))
  have hC₀1 : 1 ≤ C₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hC₀_lo : 2 * Kfr / Dmin ≤ C₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₀_hi : Kfr / Dmax ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀_F : 2 * Real.sqrt (2 * (b - a)) * K0 / ρ ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 3: instantiate Lemma 2.1, Lemma 2.2, and Lemma 2.3(3)
  obtain ⟨φ, hφEq⟩ := lem_2_1_diffeo_cyclePhi Dmin dmin dmax Dmax C₀ hDmin hd₁ hd₂ hd₃ hC₀1
  obtain ⟨F, hFCont, hFHerm, hFDist, hFNorm, hFL2⟩ :=
    lem_2_2_poisson_proof m Dmin dmin dmax Dmax C₀ a b hDmin hd₁ hd₂ hd₃ hC₀1 haM hab hbM φ
  have hFrameAB : ∀ g : Lp ℂ 2 (volume.restrict J), g ∈ HermL2 J →
      Summable (fun n : ℤ => ‖sampleCoord J (fun k => φ.φ k) g n‖ ^ 2) ∧
      Afr * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord J (fun k => φ.φ k) g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord J (fun k => φ.φ k) g n‖ ^ 2) ≤ Bfr * ‖g‖ ^ 2 := by
    intro g hg
    obtain ⟨hS, hLo, hHi⟩ := hFrame1 C₀ hC₀1 φ g hg
    have hKlo : Kfr / C₀ ≤ Dmin / 2 := by
      rw [div_le_iff₀ hC₀_pos]
      have h1 := (div_le_iff₀ hDmin).mp hC₀_lo
      linarith
    have hKhi : Kfr / C₀ ≤ Dmax := by
      rw [div_le_iff₀ hC₀_pos]
      have h1 := (div_le_iff₀ hDmax).mp hC₀_hi
      linarith
    refine ⟨hS, ?_, ?_⟩
    · calc Afr * ‖g‖ ^ 2 = (Dmin - Dmin / 2) * ‖g‖ ^ 2 := by dsimp only [Afr]; ring
        _ ≤ (Dmin - Kfr / C₀) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ _ := hLo
    · calc _ ≤ (Dmax + Kfr / C₀) * ‖g‖ ^ 2 := hHi
        _ ≤ (Dmax + Dmax) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Bfr * ‖g‖ ^ 2 := by dsimp only [Bfr]; ring
  obtain ⟨Aadj, R, hAadjMem, _, hAadjInner, hRProp⟩ :=
    lem_2_3_part3 a b Afr Bfr (fun k => φ.φ k) ha0 hab hAfr hAB hFrameAB
  -- Step 4: lift F and Q(α) into the complete real subspace H = hermL2Submodule a b
  let H := hermL2Submodule a b
  have : CompleteSpace H := (isClosed_hermL2Submodule a b).completeSpace_coe
  have hFMemLp : MemLp F 2 (volume.restrict J) := memLp_of_continuousOn_isCompact hCompJ hFCont
  have hFInH : hFMemLp.toLp F ∈ H := by
    rw [mem_hermL2Submodule_iff]
    have hMP := measurePreserving_neg_symBand a b
    filter_upwards [hFMemLp.coeFn_toLp, hMP.quasiMeasurePreserving.ae hFMemLp.coeFn_toLp,
      ae_restrict_mem hMeasJ] with ξ h1 h2 hξJ
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1]
    change (hFMemLp.toLp F : ℝ → ℂ) (-ξ) = starRingEnd ℂ (F ξ)
    rw [h2, hFHerm ξ hξJ]
  let FLp : H := ⟨hFMemLp.toLp F, hFInH⟩
  have hFLpNorm : ‖FLp‖ ≤ ρ / 2 := by
    have hSq : ‖FLp‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
      have h1 : ‖FLp‖ ^ 2 = ∫ ξ in J, ‖F ξ‖ ^ 2 := memLp_toLp_norm_sq_eq_integral hFMemLp
      rw [h1]
      have hK0ge : poissonK0 a b m Dmin Dmax ≤ K0 := le_max_left _ _
      have hK0nonneg : 0 ≤ poissonK0 a b m Dmin Dmax := by
        have hF0 := hFNorm a (Or.inr ⟨le_refl a, hab.le⟩)
        have h1 : 0 ≤ poissonK0 a b m Dmin Dmax / C₀ := le_trans (norm_nonneg _) hF0
        by_contra h
        push Not at h
        have : poissonK0 a b m Dmin Dmax / C₀ < 0 := div_neg_of_neg_of_pos h hC₀_pos
        linarith
      have hBnd1 : 2 * (b - a) * (poissonK0 a b m Dmin Dmax / C₀) ^ 2 ≤
          2 * (b - a) * (K0 / C₀) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hK0ge hC₀_pos.le) 2) (by linarith)
      have hBnd2 : 2 * (b - a) * (K0 / C₀) ^ 2 ≤ (ρ / 2) ^ 2 := by
        have hC := (div_le_iff₀ hρ).mp hC₀_F
        have hRt : Real.sqrt (2 * (b - a)) * (K0 / C₀) ≤ ρ / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hC₀_pos]; linarith
        have hSq' := pow_le_pow_left₀ (by positivity) hRt 2
        rw [mul_pow, Real.sq_sqrt (by linarith)] at hSq'
        exact hSq'
      exact le_trans hFL2 (le_trans hBnd1 hBnd2)
    nlinarith [norm_nonneg FLp]
  obtain ⟨hQ0, hQContHerm, hQLip⟩ := lem_2_4_part1 a b (fun k => φ.φ k) ha0 hab
  have hQMemLp : ∀ β : Ell2Z, MemLp (quadOp (fun k => φ.φ k) β) 2 (volume.restrict J) :=
    fun β => memLp_of_continuousOn_isCompact hCompJ (hQContHerm β).1
  have hQInH : ∀ β : Ell2Z, (hQMemLp β).toLp (quadOp (fun k => φ.φ k) β) ∈ H := by
    intro β
    rw [mem_hermL2Submodule_iff]
    have hMP := measurePreserving_neg_symBand a b
    filter_upwards [(hQMemLp β).coeFn_toLp, hMP.quasiMeasurePreserving.ae (hQMemLp β).coeFn_toLp,
      ae_restrict_mem hMeasJ] with ξ h1 h2 hξJ
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1]
    change ((hQMemLp β).toLp _ : ℝ → ℂ) (-ξ) = starRingEnd ℂ (quadOp (fun k => φ.φ k) β ξ)
    rw [h2, (hQContHerm β).2 ξ hξJ]
  let QLp : Ell2Z → H := fun β => ⟨(hQMemLp β).toLp (quadOp (fun k => φ.φ k) β), hQInH β⟩
  have hQLp0 : QLp 0 = 0 := by
    apply Subtype.ext
    change ((hQMemLp 0).toLp (quadOp (fun k => φ.φ k) 0) : Lp ℂ 2 (volume.restrict J)) = 0
    rw [Lp.ext_iff]
    filter_upwards [(hQMemLp 0).coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict J),
      ae_restrict_mem hMeasJ] with ξ h1 h2 hξJ
    rw [h1, h2, Pi.zero_apply, hQ0 ξ hξJ]
  have hQLpLip : ∀ β₁ β₂ : Ell2Z, ‖QLp β₁ - QLp β₂‖ ≤ KQ * (‖β₁‖ + ‖β₂‖) * ‖β₁ - β₂‖ := by
    intro β₁ β₂
    have hSq : ‖QLp β₁ - QLp β₂‖ ^ 2 ≤ (KQ * (‖β₁‖ + ‖β₂‖) * ‖β₁ - β₂‖) ^ 2 := by
      have hEq : ‖QLp β₁ - QLp β₂‖ ^ 2 =
          ∫ ξ in J, ‖quadOp (fun k => φ.φ k) β₁ ξ - quadOp (fun k => φ.φ k) β₂ ξ‖ ^ 2 := by
        change ‖(hQMemLp β₁).toLp _ - (hQMemLp β₂).toLp _‖ ^ 2 = _
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hQMemLp β₁).toLp _) ((hQMemLp β₂).toLp _),
          (hQMemLp β₁).coeFn_toLp, (hQMemLp β₂).coeFn_toLp] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [hEq]
      exact hQLip β₁ β₂
    nlinarith [norm_nonneg (QLp β₁ - QLp β₂),
      mul_nonneg (mul_nonneg hKQ.le (add_nonneg (norm_nonneg β₁) (norm_nonneg β₂))) (norm_nonneg (β₁ - β₂))]
  -- Step 5: Banach contraction T(y) = -FLp - QLp (R y.1) on closedBall 0 ρ ⊆ H
  let T : H → H := fun y => -FLp - QLp (R y.1)
  have hRBound : ∀ y : H, ‖R y.1‖ ≤ CR * ‖y‖ := fun y =>
    (hRProp y.1 ((mem_hermL2Submodule_iff a b _).mp y.2)).2
  have hTLip : ∀ y z : H, y ∈ Metric.closedBall (0 : H) ρ → z ∈ Metric.closedBall (0 : H) ρ →
      ‖T y - T z‖ ≤ (1 / 2 : ℝ) * ‖y - z‖ := by
    intro y z hy hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hy hz
    have hSub : T y - T z = -(QLp (R y.1) - QLp (R z.1)) := by dsimp only [T]; abel
    rw [hSub, norm_neg]
    have hDiff : R y.1 - R z.1 = R (y - z).1 := (map_sub R y.1 z.1).symm
    calc ‖QLp (R y.1) - QLp (R z.1)‖
        ≤ KQ * (‖R y.1‖ + ‖R z.1‖) * ‖R y.1 - R z.1‖ := hQLpLip _ _
      _ ≤ KQ * (CR * ρ + CR * ρ) * (CR * ‖y - z‖) := by
          have h1 : ‖R y.1‖ ≤ CR * ρ := le_trans (hRBound y) (mul_le_mul_of_nonneg_left hy hCR.le)
          have h2 : ‖R z.1‖ ≤ CR * ρ := le_trans (hRBound z) (mul_le_mul_of_nonneg_left hz hCR.le)
          have h3 : ‖R y.1 - R z.1‖ ≤ CR * ‖y - z‖ := by rw [hDiff]; exact hRBound (y - z)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hKQ.le) h3 (norm_nonneg _) (by positivity)
      _ = (2 * KQ * CR ^ 2 * ρ) * ‖y - z‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖y - z‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hρ1 : ρ ≤ 1 / (4 * KQ * CR ^ 2) := min_le_left _ _
          have hMul := mul_le_mul_of_nonneg_left hρ1 (by positivity : 0 ≤ 2 * KQ * CR ^ 2)
          have hAlg : 2 * KQ * CR ^ 2 * (1 / (4 * KQ * CR ^ 2)) = 1 / 2 := by
            field_simp [ne_of_gt hKQ, ne_of_gt hCR]; ring
          linarith
  have hTMaps : MapsTo T (Metric.closedBall (0 : H) ρ) (Metric.closedBall (0 : H) ρ) := by
    intro y hy
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hT0 : T 0 = -FLp := by
      dsimp only [T]
      have hR0 : R (0 : H).1 = 0 := map_zero R
      rw [hR0, hQLp0, sub_zero]
    have hT0Norm : ‖T 0‖ = ‖FLp‖ := by rw [hT0, norm_neg]
    have hStep : ‖T y - T 0‖ ≤ (1 / 2 : ℝ) * ‖y - 0‖ :=
      hTLip y 0 (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        (by simp [Metric.mem_closedBall, hρ.le])
    rw [sub_zero] at hStep
    calc ‖T y‖ = ‖(T y - T 0) + T 0‖ := by congr 1; abel
      _ ≤ ‖T y - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖y‖ + ‖FLp‖ := by linarith
      _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by linarith
      _ = ρ := by ring
  let B := Metric.closedBall (0 : H) ρ
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, by simp [B, Metric.mem_closedBall, hρ.le]⟩⟩
  let TB : B → B := fun y => ⟨T y.1, hTMaps y.2⟩
  have hContr : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    change dist (T y.1) (T z.1) ≤ (1 / 2 : ℝ) * dist y.1 z.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hTLip y.1 z.1 y.2 z.2
  let yStarB : B := ContractingWith.fixedPoint TB hContr
  let yStar : H := yStarB.1
  have hyMem : yStar ∈ Metric.closedBall (0 : H) ρ := yStarB.2
  have hyFix : T yStar = yStar := congrArg Subtype.val hContr.fixedPoint_isFixedPt
  -- Step 6: set α = R yStar and verify all conclusions
  let α : Ell2Z := R yStar.1
  have hαNorm : ‖α‖ ≤ min (1 / (8 * Dmax)) δTarget := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hyMem
    have hρ2 : ρ ≤ δEff / CR := min_le_right _ _
    calc ‖α‖ ≤ CR * ‖yStar‖ := hRBound yStar
      _ ≤ CR * ρ := mul_le_mul_of_nonneg_left hyMem hCR.le
      _ ≤ CR * (δEff / CR) := mul_le_mul_of_nonneg_left hρ2 hCR.le
      _ = δEff := by field_simp [ne_of_gt hCR]
  refine ⟨C₀, hC₀1, φ, F, Aadj, α, hφEq, hFDist, hAadjInner, abs_apply_le_norm_ell2 α, hαNorm, ?_⟩
  have hLα : ∀ᵐ (ξ : ℝ) ∂(volume.restrict J),
      (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ = (yStar.1 : ℝ → ℂ) ξ :=
    (hRProp yStar.1 ((mem_hermL2Submodule_iff a b _).mp yStar.2)).1
  have hEqLp : yStar.1 + (QLp α).1 = -FLp.1 := by
    have h1 : yStar + QLp α = -FLp := by
      have hF : -FLp - QLp α = yStar := hyFix
      calc yStar + QLp α = (-FLp - QLp α) + QLp α := by rw [hF]
        _ = -FLp := by abel
    exact congrArg Subtype.val h1
  have hAeEq : ∀ᵐ ξ ∂(volume.restrict J),
      (yStar.1 : ℝ → ℂ) ξ + quadOp (fun k => φ.φ k) α ξ = -F ξ := by
    filter_upwards [Lp.ext_iff.mp hEqLp, Lp.coeFn_add yStar.1 (QLp α).1,
      (hQMemLp α).coeFn_toLp, Lp.coeFn_neg FLp.1, hFMemLp.coeFn_toLp] with ξ h1 h2 h3 h4 h5
    have hLHS : ((yStar.1 + (QLp α).1 : Lp ℂ 2 _) : ℝ → ℂ) ξ =
        (yStar.1 : ℝ → ℂ) ξ + quadOp (fun k => φ.φ k) α ξ := by
      rw [h2, Pi.add_apply]; change _ + ((hQMemLp α).toLp _ : ℝ → ℂ) ξ = _; rw [h3]
    have hRHS : ((-FLp.1 : Lp ℂ 2 _) : ℝ → ℂ) ξ = -F ξ := by
      rw [h4, Pi.neg_apply]; change -((hFMemLp.toLp F : ℝ → ℂ) ξ) = _; rw [h5]
    rw [← hLHS, ← hRHS, h1]
  filter_upwards [hLα, hAeEq] with ξ h1 h2
  rw [h1, h2]

/-- **Lemma 2.4 (100% Unconditional Proof):** Quadratic Lipschitz bound and Banach `1/2`-contraction. -/
theorem lem_2_4_contraction_proof :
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
            quadOp (fun k => φ.φ k) α ξ = -F ξ)) := by
  refine ⟨lem_2_4_part1, fun m Dmin dmin dmax Dmax a b hDmin hd₁ hd₂ hd₃ hWin => ?_⟩
  have hDmax : 0 < Dmax := by linarith
  obtain ⟨C₀, hC₀, φ, F, Aadj, α, _, hFDist, hAadjInner, hαCoord, hαNorm, hEqAe⟩ :=
    lem_2_4_contraction_small m Dmin dmin dmax Dmax a b (1 / (8 * Dmax)) hDmin hd₁ hd₂ hd₃ hWin
      (by positivity)
  exact ⟨C₀, hC₀, φ, F, Aadj, α, hFDist, hAadjInner, hαCoord, le_trans hαNorm (min_le_left _ _), hEqAe⟩

/-! ### Part 3: Centered Tail Decay for Bounded-Density Sets and Schwartz Tiles -/

/-- For a bounded-density set `Λ ⊂ ℝ` and `f : ℝ → ℂ` with `‖f u‖ ≤ C / (1 + u²)`,
we have global centered tail decay and absolute convergence everywhere. -/
lemma tiles_tail_of_boundedDensity_sq_decay {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ u : ℝ, ‖f u‖ ≤ C / (1 + u ^ 2)) :
    (∀ x : ℝ, Summable (fun y : Λ => ‖f (x - (y : ℝ))‖)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ,
      (∑' y : {z : Λ // T < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖) < ε) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
      (∑' y : {z : Λ // R < |(z : ℝ)|}, ‖f (x - (y.1 : ℝ))‖) < ε) := by
  obtain ⟨M, hM⟩ := hBD
  -- Decompose ℝ into unit shells [x + k, x + k + 1) around x for N ≥ 1
  have hShellBoundPos : ∀ (x : ℝ) (N : ℕ), 1 ≤ N →
      ∀ s : Finset Λ, (∀ y ∈ s, (N : ℝ) < |(y : ℝ) - x|) →
      ∑ y ∈ s, ‖f (x - (y : ℝ))‖ ≤ 3 * (M : ℝ) * C * (∑' k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2) := by
    intro x N hN s hs
    -- Map each y ∈ s to its integer shell k = ⌊|y - x|⌋ ≥ N
    let shell : Λ → ℕ := fun y => Nat.floor |(y : ℝ) - x|
    have hShellGe : ∀ y ∈ s, N ≤ shell y := fun y hy =>
      Nat.le_floor (le_of_lt (hs y hy))
    let Kfin : Finset ℕ := s.image shell
    have hFiberCard : ∀ k : ℕ, (s.filter (fun y => shell y = k)).card ≤ 3 * M := by
      intro k
      -- Any y with shell y = k satisfies y ∈ [x + k, x + k + 1) ∪ [x - k - 1, x - k) ∪ [x - k, x - k + 1)
      have hSub : ((s.filter (fun y => shell y = k) : Set Λ).image Subtype.val) ⊆
          (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)) ∪
          (Λ ∩ Ico (x - (k : ℝ) - 1) (x - (k : ℝ) - 1 + 1)) ∪
          (Λ ∩ Ico (x - (k : ℝ)) (x - (k : ℝ) + 1)) := by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter] at hy
        have hfl : (k : ℝ) ≤ |(y : ℝ) - x| ∧ |(y : ℝ) - x| < (k : ℝ) + 1 := by
          rw [← hy.2]
          exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
        rcases le_or_gt 0 ((y : ℝ) - x) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hfl
          exact Or.inl (Or.inl ⟨y.2, by linarith, by linarith⟩)
        · rw [abs_of_neg hneg] at hfl
          rcases lt_or_eq_of_le (show (y : ℝ) ≤ x - (k : ℝ) by linarith) with hlt | heq
          · exact Or.inl (Or.inr ⟨y.2, by linarith, by linarith⟩)
          · exact Or.inr ⟨y.2, by linarith, by linarith⟩
      have hFinU : ((Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)) ∪
          (Λ ∩ Ico (x - (k : ℝ) - 1) (x - (k : ℝ) - 1 + 1)) ∪
          (Λ ∩ Ico (x - (k : ℝ)) (x - (k : ℝ) + 1))).Finite :=
        ((hM _).1.union (hM _).1).union (hM _).1
      have hCardEq : (s.filter (fun y => shell y = k)).card =
          ((s.filter (fun y => shell y = k) : Set Λ).image Subtype.val).ncard := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      rw [hCardEq]
      calc ((s.filter (fun y => shell y = k) : Set Λ).image Subtype.val).ncard
          ≤ ((Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)) ∪
              (Λ ∩ Ico (x - (k : ℝ) - 1) (x - (k : ℝ) - 1 + 1)) ∪
              (Λ ∩ Ico (x - (k : ℝ)) (x - (k : ℝ) + 1))).ncard :=
            Set.ncard_le_ncard hSub hFinU
        _ ≤ ((Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)) ∪
              (Λ ∩ Ico (x - (k : ℝ) - 1) (x - (k : ℝ) - 1 + 1))).ncard +
            (Λ ∩ Ico (x - (k : ℝ)) (x - (k : ℝ) + 1)).ncard :=
            Set.ncard_union_le _ _
        _ ≤ ((Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)).ncard +
              (Λ ∩ Ico (x - (k : ℝ) - 1) (x - (k : ℝ) - 1 + 1)).ncard) +
            (Λ ∩ Ico (x - (k : ℝ)) (x - (k : ℝ) + 1)).ncard :=
            add_le_add (Set.ncard_union_le _ _) le_rfl
        _ ≤ M + M + M := add_le_add (add_le_add (hM _).2 (hM _).2) (hM _).2
        _ = 3 * M := by omega
    have hFiberSum : ∀ k ∈ Kfin,
        ∑ y ∈ s.filter (fun y => shell y = k), ‖f (x - (y : ℝ))‖ ≤
          3 * (M : ℝ) * C * (1 / (k : ℝ) ^ 2) := by
      intro k hk
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hk
      have hkPos : 0 < (shell y₀ : ℝ) := by
        have : 1 ≤ shell y₀ := le_trans hN (hShellGe y₀ hy₀)
        exact_mod_cast this
      have hTerm : ∀ y ∈ s.filter (fun y => shell y = shell y₀),
          ‖f (x - (y : ℝ))‖ ≤ C * (1 / (shell y₀ : ℝ) ^ 2) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hfl : (shell y₀ : ℝ) ≤ |(y : ℝ) - x| := by
          rw [← hy.2]; exact Nat.floor_le (abs_nonneg _)
        have hsq : (shell y₀ : ℝ) ^ 2 ≤ (x - (y : ℝ)) ^ 2 := by
          rw [← sq_abs (x - (y : ℝ)), abs_sub_comm]; exact pow_le_pow_left₀ hkPos.le hfl 2
        calc ‖f (x - (y : ℝ))‖ ≤ C / (1 + (x - (y : ℝ)) ^ 2) := hf _
          _ ≤ C / (shell y₀ : ℝ) ^ 2 := div_le_div_of_nonneg_left hC (by positivity) (by linarith)
          _ = C * (1 / (shell y₀ : ℝ) ^ 2) := by ring
      calc ∑ y ∈ s.filter (fun y => shell y = shell y₀), ‖f (x - (y : ℝ))‖
          ≤ ∑ _ ∈ s.filter (fun y => shell y = shell y₀), (C * (1 / (shell y₀ : ℝ) ^ 2)) :=
            Finset.sum_le_sum hTerm
        _ = ((s.filter (fun y => shell y = shell y₀)).card : ℝ) * (C * (1 / (shell y₀ : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (M : ℝ)) * (C * (1 / (shell y₀ : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hFiberCard (shell y₀)
        _ = 3 * (M : ℝ) * C * (1 / (shell y₀ : ℝ) ^ 2) := by ring
    have hDecomp : ∑ y ∈ s, ‖f (x - (y : ℝ))‖ =
        ∑ k ∈ Kfin, ∑ y ∈ s.filter (fun y => shell y = k), ‖f (x - (y : ℝ))‖ := by
      exact (Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem shell hy) _).symm
    rw [hDecomp]
    have hShiftSum : Summable (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) ^ 2) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact (summable_nat_add_iff N).mpr h1
    let Kshift : Finset ℕ := Kfin.image (fun k => k - N)
    calc ∑ k ∈ Kfin, ∑ y ∈ s.filter (fun y => shell y = k), ‖f (x - (y : ℝ))‖
        ≤ ∑ k ∈ Kfin, 3 * (M : ℝ) * C * (1 / (k : ℝ) ^ 2) := Finset.sum_le_sum hFiberSum
      _ = 3 * (M : ℝ) * C * ∑ k ∈ Kfin, 1 / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ = 3 * (M : ℝ) * C * ∑ j ∈ Kshift, 1 / ((j + N : ℕ) : ℝ) ^ 2 := by
          congr 1
          refine Finset.sum_bij (fun k _ => k - N) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_image_of_mem _ hk
          · intro k₁ hk₁ k₂ hk₂ heq
            obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hk₁
            obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hk₂
            have h1 := hShellGe y₁ hy₁; have h2 := hShellGe y₂ hy₂; omega
          · intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            exact ⟨k, hk, rfl⟩
          · intro k hk
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
            have h1 := hShellGe y hy
            rw [Nat.sub_add_cancel h1]
      _ ≤ 3 * (M : ℝ) * C * ∑' j : ℕ, 1 / ((j + N : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (hShiftSum.sum_le_tsum Kshift fun _ _ => by positivity) (by positivity)
  -- Helper: tail sum ∑' k, 1 / (k + N)^2 ≤ 2 / N for N ≥ 1
  have hTailLe : ∀ N : ℕ, 1 ≤ N → (∑' k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
    intro N hN
    have hBase : ∀ k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2 ≤
        1 / ((N : ℝ) ^ 2) * (if k = 0 then 1 else 0) +
          (if k = 0 then 0 else (1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ))) := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte, mul_zero, zero_add]
        have h1 : (0 : ℝ) < ((k + N - 1 : ℕ) : ℝ) := by
          have : 1 ≤ k + N - 1 := by omega
          exact_mod_cast this
        have h2 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
        have hEq : ((k + N : ℕ) : ℝ) - ((k + N - 1 : ℕ) : ℝ) = 1 := by
          have : k + N - 1 + 1 = k + N := by omega
          have h' : ((k + N - 1 : ℕ) : ℝ) + 1 = ((k + N : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hDiff : 1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ) =
            1 / (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)) := by
          field_simp [ne_of_gt h1, ne_of_gt h2]; linarith
        rw [hDiff]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hle : ((k + N - 1 : ℕ) : ℝ) ≤ ((k + N : ℕ) : ℝ) := by linarith
        nlinarith
    -- Even simpler: direct telescoping on 1 / (k + N)^2 ≤ 2 / (k + N)(k + N + 1) = 2 * (1/(k+N) - 1/(k+N+1))!
    let g : ℕ → ℝ := fun k => 2 * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ))
    have hLeG : ∀ k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2 ≤ g k := by
      intro k
      dsimp only [g]
      have h1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
        have : 1 ≤ k + N := by omega
        exact_mod_cast this
      have h2 : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      have hEq : 2 * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
          2 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
        have hCast : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
        field_simp [ne_of_gt h1, ne_of_gt h2]; linarith
      rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hCast : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
      have hGe1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
        have : 1 ≤ k + N := by omega
        exact_mod_cast this
      nlinarith
    have hHasSumG : HasSum g (2 / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => le_trans (by positivity) (hLeG k))]
      have hPart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k = 2 / (N : ℝ) - 2 / ((K + N : ℕ) : ℝ) := by
        intro K
        induction K with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [g]
          have hEq : ((j + 1 + N : ℕ) : ℝ) = ((j + N + 1 : ℕ) : ℝ) := by congr 1; omega
          rw [hEq]; ring
      simp_rw [hPart]
      have hDen : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop := by
        have : (fun K : ℕ => ((K + N : ℕ) : ℝ)) = fun K : ℕ => (K : ℝ) + (N : ℝ) := by
          ext K; push_cast; ring
        rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [sub_zero] using (tendsto_const_nhds (x := 2 / (N : ℝ))).sub (tendsto_const_nhds.div_atTop hDen)
    have hSum : Summable (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hLeG hHasSumG.summable
    rw [← hHasSumG.tsum_eq]
    exact hSum.tsum_le_tsum hLeG hHasSumG.summable
  -- Now prove all 3 parts cleanly!
  have hTailAll : ∀ (x : ℝ) (N : ℕ), 1 ≤ N →
      (∑' y : {z : Λ // (N : ℝ) < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖) ≤ 6 * (M : ℝ) * C / (N : ℝ) := by
    intro x N hN
    refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun s => ?_
    let sImg : Finset Λ := s.image Subtype.val
    have hEqSum : ∑ y ∈ s, ‖f (x - (y.1 : ℝ))‖ = ∑ z ∈ sImg, ‖f (x - (z : ℝ))‖ :=
      (Finset.sum_image (f := fun z : Λ => ‖f (x - (z : ℝ))‖) (fun a _ b _ hab => Subtype.ext hab)).symm
    rw [hEqSum]
    have hStep := hShellBoundPos x N hN sImg fun z hz => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; exact y.2
    calc ∑ z ∈ sImg, ‖f (x - (z : ℝ))‖
        ≤ 3 * (M : ℝ) * C * (∑' k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2) := hStep
      _ ≤ 3 * (M : ℝ) * C * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hTailLe N hN) (by positivity)
      _ = 6 * (M : ℝ) * C / (N : ℝ) := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Summable everywhere
    intro x
    refine summable_of_sum_le (c := 3 * (M : ℝ) * C + 6 * (M : ℝ) * C) (fun _ => norm_nonneg _) fun s => ?_
    let sIn := s.filter (fun y : Λ => |(y : ℝ) - x| ≤ 1)
    let sOut := s.filter (fun y : Λ => ¬ |(y : ℝ) - x| ≤ 1)
    have hSplit : ∑ y ∈ s, ‖f (x - (y : ℝ))‖ =
        (∑ y ∈ sIn, ‖f (x - (y : ℝ))‖) + (∑ y ∈ sOut, ‖f (x - (y : ℝ))‖) :=
      (Finset.sum_filter_add_sum_filter_not s (fun y : Λ => |(y : ℝ) - x| ≤ 1) _).symm
    rw [hSplit]
    have hInLe : ∑ y ∈ sIn, ‖f (x - (y : ℝ))‖ ≤ 3 * (M : ℝ) * C := by
      have hSub : ((sIn : Set Λ).image Subtype.val) ⊆
          (Λ ∩ Ico (x - 1) (x - 1 + 1)) ∪ (Λ ∩ Ico x (x + 1)) ∪ (Λ ∩ Ico (x + 1) (x + 1 + 1)) := by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Finset.mem_coe, sIn, Finset.mem_filter] at hy
        have habs := abs_le.mp hy.2
        rcases lt_or_ge (y : ℝ) x with h1 | h1
        · exact Or.inl (Or.inl ⟨y.2, by linarith, by linarith⟩)
        · rcases lt_or_ge (y : ℝ) (x + 1) with h2 | h2
          · exact Or.inl (Or.inr ⟨y.2, h1, h2⟩)
          · exact Or.inr ⟨y.2, h2, by linarith⟩
      have hFinU : ((Λ ∩ Ico (x - 1) (x - 1 + 1)) ∪ (Λ ∩ Ico x (x + 1)) ∪
          (Λ ∩ Ico (x + 1) (x + 1 + 1))).Finite :=
        ((hM _).1.union (hM _).1).union (hM _).1
      have hCardLe : sIn.card ≤ 3 * M := by
        have hCardEq : sIn.card = ((sIn : Set Λ).image Subtype.val).ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        rw [hCardEq]
        calc ((sIn : Set Λ).image Subtype.val).ncard
            ≤ ((Λ ∩ Ico (x - 1) (x - 1 + 1)) ∪ (Λ ∩ Ico x (x + 1)) ∪
                (Λ ∩ Ico (x + 1) (x + 1 + 1))).ncard := Set.ncard_le_ncard hSub hFinU
          _ ≤ ((Λ ∩ Ico (x - 1) (x - 1 + 1)) ∪ (Λ ∩ Ico x (x + 1))).ncard +
              (Λ ∩ Ico (x + 1) (x + 1 + 1)).ncard := Set.ncard_union_le _ _
          _ ≤ ((Λ ∩ Ico (x - 1) (x - 1 + 1)).ncard + (Λ ∩ Ico x (x + 1)).ncard) +
              (Λ ∩ Ico (x + 1) (x + 1 + 1)).ncard := add_le_add (Set.ncard_union_le _ _) le_rfl
          _ ≤ M + M + M := add_le_add (add_le_add (hM _).2 (hM _).2) (hM _).2
          _ = 3 * M := by omega
      calc ∑ y ∈ sIn, ‖f (x - (y : ℝ))‖
          ≤ ∑ _ ∈ sIn, C := Finset.sum_le_sum fun y _ =>
            le_trans (hf _) (div_le_self hC (by nlinarith))
        _ = (sIn.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (M : ℝ)) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLe) hC
        _ = 3 * (M : ℝ) * C := by ring
    have hOutLe : ∑ y ∈ sOut, ‖f (x - (y : ℝ))‖ ≤ 6 * (M : ℝ) * C := by
      have h1 := hShellBoundPos x 1 le_rfl sOut fun y hy => by
        simp only [sOut, Finset.mem_filter, not_le] at hy
        simpa using hy.2
      calc ∑ y ∈ sOut, ‖f (x - (y : ℝ))‖
          ≤ 3 * (M : ℝ) * C * (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := h1
        _ ≤ 3 * (M : ℝ) * C * (2 / (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa using hTailLe 1 le_rfl) (by positivity)
        _ = 6 * (M : ℝ) * C := by ring
    linarith
  · -- (2) Global centered tail decay
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (6 * (M : ℝ) * C / ε))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast this.le
    refine ⟨(N : ℝ), by positivity, fun x => ?_⟩
    have h1 := hTailAll x N hN1
    have h2 : 6 * (M : ℝ) * C / (N : ℝ) < ε := by
      have hgt : 6 * (M : ℝ) * C / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hmul : 6 * (M : ℝ) * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      linarith
    exact lt_of_le_of_lt h1 h2
  · -- (3) Uniform convergence on compact K
    intro K hK ε hε
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set B₀ := max B 0
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (6 * (M : ℝ) * C / ε))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast this.le
    refine ⟨B₀ + (N : ℝ), by positivity, fun x hx => ?_⟩
    have hxB : |x| ≤ B₀ := by
      have h1 := hB hx
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact le_trans h1 (le_max_left _ _)
    have hSumR : (∑' y : {z : Λ // B₀ + (N : ℝ) < |(z : ℝ)|}, ‖f (x - (y.1 : ℝ))‖) ≤
        ∑' y : {z : Λ // (N : ℝ) < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖ := by
      have hSub : ∀ y : {z : Λ // B₀ + (N : ℝ) < |(z : ℝ)|}, (N : ℝ) < |(y.1 : ℝ) - x| := fun y => by
        have htri : |(y.1 : ℝ)| - |x| ≤ |(y.1 : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
        linarith [y.2]
      refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun s => ?_
      let emb : {z : Λ // B₀ + (N : ℝ) < |(z : ℝ)|} → {z : Λ // (N : ℝ) < |(z : ℝ) - x|} :=
        fun y => ⟨y.1, hSub y⟩
      have hInj : Function.Injective emb := fun a b hab =>
        Subtype.ext (congrArg (fun u : {z : Λ // (N : ℝ) < |(z : ℝ) - x|} => u.1) hab)
      have hSumAll : Summable (fun y : {z : Λ // (N : ℝ) < |(z : ℝ) - x|} => ‖f (x - (y.1 : ℝ))‖) :=
        summable_of_sum_le (fun _ => norm_nonneg _) fun t => by
          let tImg : Finset Λ := t.image Subtype.val
          have hEq : ∑ y ∈ t, ‖f (x - (y.1 : ℝ))‖ = ∑ z ∈ tImg, ‖f (x - (z : ℝ))‖ :=
            (Finset.sum_image (f := fun z : Λ => ‖f (x - (z : ℝ))‖) (fun a _ b _ hab => Subtype.ext hab)).symm
          rw [hEq]
          exact le_trans (hShellBoundPos x N hN1 tImg fun z hz => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; exact y.2)
            (mul_le_mul_of_nonneg_left (hTailLe N hN1) (by positivity))
      calc ∑ y ∈ s, ‖f (x - (y.1 : ℝ))‖
          = ∑ z ∈ s.image emb, ‖f (x - (z.1 : ℝ))‖ :=
            (Finset.sum_image (f := fun z : {z : Λ // (N : ℝ) < |(z : ℝ) - x|} => ‖f (x - (z.1 : ℝ))‖)
              (fun a _ b _ hab => hInj hab)).symm
        _ ≤ ∑' z : {z : Λ // (N : ℝ) < |(z : ℝ) - x|}, ‖f (x - (z.1 : ℝ))‖ :=
            hSumAll.sum_le_tsum _ fun _ _ => norm_nonneg _
    have h2 : 6 * (M : ℝ) * C / (N : ℝ) < ε := by
      have hgt : 6 * (M : ℝ) * C / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hmul : 6 * (M : ℝ) * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      linarith
    exact lt_of_le_of_lt (le_trans hSumR (hTailAll x N hN1)) h2

/-! ### Part 4: Theorem 1 and Corollary 1.1 -/

/-- Parameterized Theorem 1 returning the explicit strictly increasing sequence `lamP : ℤ → ℝ`
with gap control `1 / (2 Dmax) ≤ lamP (n + 1) - lamP n ≤ 1 / Dmin + 2 * δTarget` (used for Theorem 4 Part (2)). -/
theorem thm_1_level_zero_spectra_small
    (m : ℕ) (Dmin dmin dmax Dmax a b δTarget : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha : 0 < a) (hWin : InHalfWindow m Dmin Dmax a b) (hδTarget : 0 < δTarget) :
    ∃ (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (lamP : ℤ → ℝ) (f : 𝓢(ℝ, ℂ)),
      (∀ n : ℤ, |lamP n - cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ (n : ℝ)| ≤ 1 / (8 * Dmax)) ∧
      StrictMono lamP ∧
      (∀ n : ℤ, 1 / (2 * Dmax) ≤ lamP (n + 1) - lamP n ∧
        lamP (n + 1) - lamP n ≤ 1 / Dmin + 2 * min (1 / (8 * Dmax)) δTarget) ∧
      UniformlyDiscrete1D (Set.range lamP) ∧
      BoundedDensity1D (Set.range lamP) ∧
      IsRealEvenSchwartz1D f ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
      TilesEverywhereWithTail1D (fun x => f x) (Set.range lamP) 0 ∧
      FourierVanishesOn1D (Set.range lamP) (symBandOpen a b) ∧
      beurlingSpectrum1D (Set.range lamP) = Set.Icc Dmin Dmax ∧
      symSpectrum1D (Set.range lamP) = Set.Icc dmin dmax := by
  classical
  have hDmax : 0 < Dmax := by linarith
  have hab : a < b := by rcases hWin with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> exact h2
  have hb0 : 0 < b := lt_trans ha hab
  set J := symBand a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hCompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
  -- Step 1: obtain perturbed set Λ = {φ(n) + α_n} from lem_2_4_contraction_small
  obtain ⟨C₀, hC₀, φ, F, Aadj, α, hφEq, hFDist, hAadjInner, hαCoord, hαNormEff, hEqAe⟩ :=
    lem_2_4_contraction_small m Dmin dmin dmax Dmax a b δTarget hDmin hd₁ hd₂ hd₃ hWin hδTarget
  have hαNorm : ‖α‖ ≤ 1 / (8 * Dmax) := le_trans hαNormEff (min_le_left _ _)
  let lam : ℤ → ℝ := fun n => φ.φ n
  let lamP : ℤ → ℝ := fun n => φ.φ n + α n
  let Λ : Set ℝ := Set.range lamP
  have hδLt : 1 / (8 * Dmax) < 1 / (4 * Dmax) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  obtain ⟨hUD, hGapsP, hBeur, hSym⟩ :=
    φ.perturbed_spectra (fun n => α n) (1 / (8 * Dmax)) (by positivity) hδLt
      (fun n => le_trans (hαCoord n) hαNorm)
  have hGapsTight : ∀ n : ℤ, 1 / (2 * Dmax) ≤ lamP (n + 1) - lamP n ∧
      lamP (n + 1) - lamP n ≤ 1 / Dmin + 2 * min (1 / (8 * Dmax)) δTarget := fun n => by
    have h1 := (hGapsP n).1
    have h2 := (φ.base_gaps n).2
    have hA1 : |α n| ≤ min (1 / (8 * Dmax)) δTarget := le_trans (hαCoord n) hαNormEff
    have hA2 : |α (n + 1)| ≤ min (1 / (8 * Dmax)) δTarget := le_trans (hαCoord (n + 1)) hαNormEff
    dsimp only [lamP]; push_cast
    exact ⟨h1, by linarith [(abs_le.mp hA1).1, (abs_le.mp hA2).2]⟩
  have hMonoP : StrictMono lamP := strictMono_int_of_lt_succ fun n => by
    have := (hGapsP n).1; dsimp only [lamP]; push_cast
    linarith [show (0 : ℝ) < 1 / (2 * Dmax) by positivity]
  have hInjP : Function.Injective lamP := hMonoP.injective
  have hInj0 : Function.Injective lam := fun n₁ n₂ h => Int.cast_injective (φ.strictMono.injective h)
  -- BoundedDensity1D Λ from UniformlyDiscrete1D Λ (gap ≥ 1 / (2 Dmax))
  have hBD : BoundedDensity1D Λ := by
    obtain ⟨δ, hδ, hSep⟩ := hUD
    refine ⟨Nat.ceil (1 / δ) + 1, fun x => ?_⟩
    -- Every two distinct points in Λ ∩ [x, x + 1) are ≥ δ apart
    have hSub : (Λ ∩ Ico x (x + 1)) ⊆ Set.image lamP (Finset.Icc (-(Nat.ceil ((|x| + 1 + |lamP 0|) * (2 * Dmax)) + 1 : ℕ) : ℤ)
        (Nat.ceil ((|x| + 1 + |lamP 0|) * (2 * Dmax)) + 1 : ℕ) : Set ℤ) := by
      rintro y ⟨⟨n, rfl⟩, hx1, hx2⟩
      refine ⟨n, ?_, rfl⟩
      have hGrow : ∀ k : ℤ, (k.natAbs : ℝ) / (2 * Dmax) ≤ |lamP k - lamP 0| := by
        intro k
        have hPos : ∀ j : ℕ, (j : ℝ) / (2 * Dmax) ≤ lamP (j : ℤ) - lamP 0 := by
          intro j; induction j with
          | zero => simp
          | succ r ih =>
            have hg := (hGapsP (r : ℤ)).1
            dsimp only [lamP] at hg ih ⊢; push_cast at hg ih ⊢
            linarith [show ((r : ℝ) + 1) / (2 * Dmax) = (r : ℝ) / (2 * Dmax) + 1 / (2 * Dmax) by ring]
        have hNeg : ∀ j : ℕ, (j : ℝ) / (2 * Dmax) ≤ lamP 0 - lamP (-(j : ℤ)) := by
          intro j; induction j with
          | zero => simp
          | succ r ih =>
            have hg := (hGapsP (-(r : ℤ) - 1)).1
            have hEq : -(r : ℤ) - 1 + 1 = -(r : ℤ) := by ring
            have hEq2 : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 := by push_cast; ring
            rw [hEq] at hg; rw [hEq2]
            dsimp only [lamP] at hg ih ⊢; push_cast at hg ih ⊢
            rw [show (-(r : ℝ) - 1 + 1 : ℝ) = -(r : ℝ) by ring] at hg
            linarith [show ((r : ℝ) + 1) / (2 * Dmax) = (r : ℝ) / (2 * Dmax) + 1 / (2 * Dmax) by ring]
        cases k with
        | ofNat j =>
          have h1 := hPos j
          simpa [Int.natAbs_natCast, abs_of_nonneg (le_trans (by positivity) h1)] using h1
        | negSucc j =>
          have h1 := hNeg (j + 1)
          have hEq : Int.negSucc j = -((j + 1 : ℕ) : ℤ) := by omega
          rw [hEq, Int.natAbs_neg, Int.natAbs_natCast, abs_sub_comm,
            abs_of_nonneg (le_trans (by positivity) h1)]
          exact h1
      have h1 := hGrow n
      have h2 : |lamP n - lamP 0| ≤ |x| + 1 + |lamP 0| := by
        have h3 : |lamP n| ≤ |x| + 1 := by
          have : |lamP n - x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
          calc |lamP n| = |(lamP n - x) + x| := by ring_nf
            _ ≤ |lamP n - x| + |x| := abs_add_le _ _
            _ ≤ |x| + 1 := by linarith
        calc |lamP n - lamP 0| ≤ |lamP n| + |lamP 0| := abs_sub _ _
          _ ≤ |x| + 1 + |lamP 0| := by linarith
      have h3 : (n.natAbs : ℝ) ≤ (|x| + 1 + |lamP 0|) * (2 * Dmax) :=
        (div_le_iff₀ (by positivity)).mp (le_trans h1 h2)
      have h4 : n.natAbs ≤ Nat.ceil ((|x| + 1 + |lamP 0|) * (2 * Dmax)) :=
        Nat.cast_le.mp (le_trans h3 (Nat.le_ceil _))
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    have hFin : (Λ ∩ Ico x (x + 1)).Finite :=
      ((Finset.finite_toSet _).image lamP).subset hSub
    refine ⟨hFin, ?_⟩
    -- Pigeonhole on [x, x + 1) split into ⌈1 / δ⌉ + 1 bins of width δ
    let K := Nat.ceil (1 / δ) + 1
    let bin : ℝ → Fin K := fun y =>
      ⟨min (Nat.floor ((y - x) / δ)) (K - 1), by omega⟩
    have hInjBin : Set.InjOn bin (Λ ∩ Ico x (x + 1)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hsep := hSep y₁ hy₁.1 y₂ hy₂.1 hne
      have hLtK : ∀ y ∈ Λ ∩ Ico x (x + 1), Nat.floor ((y - x) / δ) < K - 1 := by
        intro y hy
        have h1 : (y - x) / δ < 1 / δ := div_lt_div_of_pos_right (by linarith [hy.2.2]) hδ
        have h2 : (y - x) / δ < (Nat.ceil (1 / δ) : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
        have h3 : Nat.floor ((y - x) / δ) < Nat.ceil (1 / δ) := (Nat.floor_lt (by
          exact div_nonneg (by linarith [hy.2.1]) hδ.le)).mpr h2
        omega
      have hVal : Nat.floor ((y₁ - x) / δ) = Nat.floor ((y₂ - x) / δ) := by
        have hV := congrArg Fin.val heq
        dsimp only [bin] at hV
        rw [min_eq_left (le_of_lt (hLtK y₁ hy₁)), min_eq_left (le_of_lt (hLtK y₂ hy₂))] at hV
        exact hV
      have hF1 : (Nat.floor ((y₁ - x) / δ) : ℝ) ≤ (y₁ - x) / δ :=
        Nat.floor_le (div_nonneg (by linarith [hy₁.2.1]) hδ.le)
      have hF1' : (y₁ - x) / δ < (Nat.floor ((y₁ - x) / δ) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((y₁ - x) / δ)
      have hF2 : (Nat.floor ((y₂ - x) / δ) : ℝ) ≤ (y₂ - x) / δ :=
        Nat.floor_le (div_nonneg (by linarith [hy₂.2.1]) hδ.le)
      have hF2' : (y₂ - x) / δ < (Nat.floor ((y₂ - x) / δ) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((y₂ - x) / δ)
      rw [hVal] at hF1 hF1'
      have hDiff : |(y₁ - x) / δ - (y₂ - x) / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hEqDiv : |(y₁ - x) / δ - (y₂ - x) / δ| = |y₁ - y₂| / δ := by
        rw [← sub_div, abs_div, abs_of_pos hδ]; congr 2; ring
      rw [hEqDiv, div_lt_one hδ] at hDiff
      linarith
    have hCard := Set.ncard_le_ncard_of_injOn bin (fun _ _ => Set.mem_univ _) hInjBin
      (Set.finite_univ)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, K] using hCard
  -- Step 2: prove FourierVanishesOn1D Λ (symBandOpen a b)
  have hVanishHerm : ∀ ψ : ℝ → ℂ, IsSmoothCompactSupportIn (symBandOpen a b) ψ →
      (∀ ξ : ℝ, ψ (-ξ) = starRingEnd ℂ (ψ ξ)) → deltaHatEval1D Λ ψ = 0 := by
    intro ψ ⟨hψCD, hψSupp, hψSub⟩ hψHerm
    have hψSubJ : tsupport ψ ⊆ J := Subset.trans hψSub (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
    -- Helper: summability of 𝓕 χ along lam or lamP for any χ ∈ C_c^∞(ℝ)
    have hSumAlong : ∀ (χ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        Summable (fun n : ℤ => 𝓕 χ (lam n)) ∧ Summable (fun n : ℤ => 𝓕 χ (lamP n)) := by
      intro χ hχCD hχSupp
      obtain ⟨Cχ, hCχ0, hCχ⟩ := fourier_decay_sq_of_smooth_compact hχCD hχSupp
      have hSumSeq : ∀ (seq : ℤ → ℝ) (g0 : ℝ), 0 < g0 → (∀ n : ℤ, g0 ≤ seq (n + 1) - seq n) →
          Summable (fun n : ℤ => 𝓕 χ (seq n)) := by
        intro seq g0 hg0 hgap
        have hGrow : ∀ n : ℤ, (n.natAbs : ℝ) * g0 - |seq 0| ≤ |seq n| := by
          intro n
          have hPos : ∀ j : ℕ, (j : ℝ) * g0 ≤ seq (j : ℤ) - seq 0 := by
            intro j; induction j with
            | zero => simp
            | succ r ih => have := hgap (r : ℤ); push_cast; linarith
          have hNeg : ∀ j : ℕ, (j : ℝ) * g0 ≤ seq 0 - seq (-(j : ℤ)) := by
            intro j; induction j with
            | zero => simp
            | succ r ih =>
              have := hgap (-(r : ℤ) - 1)
              have hEq : -(r : ℤ) - 1 + 1 = -(r : ℤ) := by ring
              have hEq2 : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 := by push_cast; ring
              rw [hEq] at this; rw [hEq2]; push_cast; linarith
          have hTri : |seq n - seq 0| - |seq 0| ≤ |seq n| := by
            have := abs_sub_abs_le_abs_sub (seq n - seq 0) (seq 0)
            have h1 : seq n - seq 0 + seq 0 = seq n := by ring
            have h2 := abs_add_le (seq n - seq 0) (seq 0)
            rw [h1] at h2; linarith [abs_sub (seq n) (seq 0)]
          cases n with
          | ofNat j =>
            have h1 := hPos j
            have h2 : |seq (j : ℤ) - seq 0| = seq (j : ℤ) - seq 0 := abs_of_nonneg (le_trans (by positivity) h1)
            have h3 : |seq (j : ℤ) - seq 0| ≤ |seq (j : ℤ)| + |seq 0| := abs_sub _ _
            change (j : ℝ) * g0 - |seq 0| ≤ |seq (j : ℤ)|
            linarith
          | negSucc j =>
            have h1 := hNeg (j + 1)
            have hEq : Int.negSucc j = -((j + 1 : ℕ) : ℤ) := by omega
            rw [hEq, Int.natAbs_neg, Int.natAbs_natCast]
            have h2 : |seq 0 - seq (-((j + 1 : ℕ) : ℤ))| = seq 0 - seq (-((j + 1 : ℕ) : ℤ)) :=
              abs_of_nonneg (le_trans (by positivity) h1)
            have h3 : |seq 0 - seq (-((j + 1 : ℕ) : ℤ))| ≤ |seq 0| + |seq (-((j + 1 : ℕ) : ℤ))| := abs_sub _ _
            linarith
        -- For |n| ≥ N0 := ⌈2 |seq 0| / g0⌉ + 1, |seq n| ≥ |n| * g0 / 2
        set N0 : ℕ := Nat.ceil (2 * |seq 0| / g0) + 1
        let maj : ℤ → ℝ := fun n =>
          if n.natAbs < N0 then Cχ else Cχ / (1 + ((n.natAbs : ℝ) * g0 / 2) ^ 2)
        have hSumMaj : Summable maj := by
          have hBase : Summable (fun n : ℤ => Cχ / (1 + ((n.natAbs : ℝ) * g0 / 2) ^ 2)) := by
            have hNat : Summable (fun k : ℕ => Cχ / (1 + ((k : ℝ) * g0 / 2) ^ 2)) := by
              have hPos : Summable (fun k : ℕ => Cχ / (1 + (((k : ℝ) + 1) * g0 / 2) ^ 2)) := by
                have hP2 : Summable (fun k : ℕ => (4 * Cχ / g0 ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) := by
                  have h := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
                  exact (by simpa [Function.comp_def, Nat.cast_succ] using h : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)).mul_left _
                refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hP2
                have h1 : (((k : ℝ) + 1) * g0 / 2) ^ 2 ≤ 1 + (((k : ℝ) + 1) * g0 / 2) ^ 2 := by linarith
                calc Cχ / (1 + (((k : ℝ) + 1) * g0 / 2) ^ 2)
                    ≤ Cχ / (((k : ℝ) + 1) * g0 / 2) ^ 2 := div_le_div_of_nonneg_left hCχ0 (by positivity) h1
                  _ = (4 * Cχ / g0 ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
                      field_simp [ne_of_gt hg0]; ring
              rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add] using hPos
            refine summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hNat, by simpa using hNat⟩
          refine hBase.congr_cofinite ?_
          rw [Filter.EventuallyEq, Filter.eventually_cofinite]
          refine (Finset.Icc (-(N0 : ℤ)) (N0 : ℤ)).finite_toSet.subset fun n hn => ?_
          simp only [Set.mem_ofPred_eq, maj] at hn
          simp only [Finset.mem_coe, Finset.mem_Icc]
          by_contra hnot
          have hge : N0 ≤ n.natAbs := by omega
          exact hn (by simp [not_lt.mpr hge])
        refine Summable.of_norm_bounded hSumMaj fun n => ?_
        dsimp only [maj]
        split_ifs with hlt
        · exact le_trans (hCχ (seq n)) (div_le_self hCχ0 (by nlinarith))
        · push Not at hlt
          have hN0le : 2 * |seq 0| / g0 ≤ (n.natAbs : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hlt)
          have hHalf : (n.natAbs : ℝ) * g0 / 2 ≤ |seq n| := by
            have := (div_le_iff₀ hg0).mp hN0le
            linarith [hGrow n]
          have hSq : ((n.natAbs : ℝ) * g0 / 2) ^ 2 ≤ (seq n) ^ 2 := by
            rw [← sq_abs (seq n)]; exact pow_le_pow_left₀ (by positivity) hHalf 2
          exact le_trans (hCχ (seq n)) (div_le_div_of_nonneg_left hCχ0 (by positivity) (by linarith))
      exact ⟨hSumSeq lam (1 / Dmax) (by positivity) (fun n => by dsimp only [lam]; push_cast; exact (φ.base_gaps n).1),
        hSumSeq lamP (1 / (2 * Dmax)) (by positivity) (fun n => by dsimp only [lamP]; push_cast; exact (hGapsP n).1)⟩
    obtain ⟨hSumLam, hSumLamP⟩ := hSumAlong ψ hψCD hψSupp
    -- Define test function hTest(ξ) = conj((-2πi ξ) * ψ ξ) ∈ HermL2 J
    let hTestFun : ℝ → ℂ := fun ξ => starRingEnd ℂ ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * ψ ξ)
    have hTestCD : ContDiff ℝ (⊤ : ℕ∞) hTestFun := by
      have hC : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * ψ ξ) :=
        (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hψCD
      exact Complex.conjCLE.contDiff.comp hC
    have hTestMem : MemLp hTestFun 2 (volume.restrict J) :=
      memLp_of_continuousOn_isCompact hCompJ hTestCD.continuous.continuousOn
    have hTestHerm : hTestMem.toLp hTestFun ∈ HermL2 J := by
      have hMP := measurePreserving_neg_symBand a b
      filter_upwards [hTestMem.coeFn_toLp, hMP.quasiMeasurePreserving.ae hTestMem.coeFn_toLp] with ξ h1 h2
      simp only [MeasurableEquiv.neg_apply] at h2
      rw [h1]
      change (hTestMem.toLp hTestFun : ℝ → ℂ) (-ξ) = starRingEnd ℂ (hTestFun ξ)
      rw [h2]
      dsimp only [hTestFun]
      rw [hψHerm ξ, map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
      congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]; ring
    -- Adjoint identity on hTest gives ∫_J ψ ξ * (-2πi ξ) * (Aadj α) ξ = ∑' n, α_n * ∫_J (-2πi ξ ψ ξ) e^{-2πi lam n ξ}
    have hLinId : (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ)) =
        ∑' n : ℤ, (α n : ℂ) * (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) := by
      have hAdj := hAadjInner α (hTestMem.toLp hTestFun) hTestHerm
      have hLHS : (∫ ξ in J, (Aadj α : ℝ → ℂ) ξ * starRingEnd ℂ ((hTestMem.toLp hTestFun : ℝ → ℂ) ξ)) =
          ∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [hTestMem.coeFn_toLp] with ξ hξ
        rw [hξ]; dsimp only [hTestFun]; rw [starRingEnd_self_apply]; ring
      rw [← hLHS, hAdj]
      congr 1; ext n
      congr 1
      unfold sampleCoord
      rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hTestMem.coeFn_toLp] with ξ hξ
      rw [hξ, map_mul]; dsimp only [hTestFun]; rw [starRingEnd_self_apply, ← Complex.exp_conj]
      have hExp : Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) := by
        congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hExp]; ring
    -- Quadratic integral swap: ∫_J ψ ξ * quadOp lam α ξ = ∑' n, ∫_J ψ ξ * q(2π ξ α_n) e^{-2πi ξ lam n}
    have hQuadSwap : (∫ ξ in J, ψ ξ * quadOp lam α ξ) =
        ∑' n : ℤ, ∫ ξ in J, ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))) := by
      obtain ⟨Mψ, hMψ⟩ := hCompJ.exists_bound_of_continuousOn hψCD.continuous.continuousOn
      set Mψ₀ := max Mψ 0
      have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
      have hSwap := integral_tsum_of_summable_integral_norm
        (μ := volume.restrict J)
        (F := fun (n : ℤ) (ξ : ℝ) => ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))))
        (fun n => by
          refine ContinuousOn.integrableOn_compact hCompJ ?_
          refine hψCD.continuous.continuousOn.mul ((Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_))
          · unfold quadKernel
            exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_id).mul continuous_const)))).sub continuous_const).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_const.mul continuous_id).mul continuous_const)))
          · exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
        (by
          refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
            (hA.summable.mul_left ((volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2))))
          have hIntC : IntegrableOn (fun _ : ℝ => Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2)) J :=
            integrableOn_const (hs := hCompJ.measure_lt_top.ne)
          have h1 : (∫ ξ in J, ‖ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
                Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))‖) ≤
              ∫ _ in J, Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2) := by
            refine integral_mono_ae
              (ContinuousOn.integrableOn_compact hCompJ (ContinuousOn.norm ?_))
              hIntC ((ae_restrict_iff' hMeasJ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
            · refine hψCD.continuous.continuousOn.mul ((Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_))
              · unfold quadKernel
                exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  ((continuous_const.mul continuous_id).mul continuous_const)))).sub continuous_const).add
                  (continuous_const.mul (Complex.continuous_ofReal.comp
                    ((continuous_const.mul continuous_id).mul continuous_const)))
              · exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
            · dsimp only
              have hξb : |ξ| ≤ b := by
                rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
              rw [norm_mul, norm_mul]
              have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
                have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
                    (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
                rw [hEq, Complex.norm_exp_ofReal_mul_I]
              rw [hE1, mul_one]
              refine mul_le_mul (le_trans (hMψ ξ hξ) (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
              calc ‖quadKernel (2 * Real.pi * ξ * α n)‖
                  ≤ (2 * Real.pi * ξ * α n) ^ 2 / 2 := norm_quadKernel_le _
                _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
                _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2 := by
                    have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξb 2
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
          rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
          linarith [show (volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2)) =
            (volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2)) * |α n| ^ 2 by ring])
      refine (setIntegral_congr_fun hMeasJ fun ξ _ => ?_).trans hSwap.symm
      unfold quadOp; exact tsum_mul_left.symm
    -- Summability of both series in hLinId and hQuadSwap
    have hSumLin : Summable (fun n : ℤ => (α n : ℂ) *
        (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))))) := by
      let ψ1 : ℝ → ℂ := fun ξ => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * ψ ξ
      have hψ1CD : ContDiff ℝ (⊤ : ℕ∞) ψ1 := (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hψCD
      have hψ1Supp : HasCompactSupport ψ1 := hψSupp.mul_left
      have hψ1SubJ : tsupport ψ1 ⊆ J := Subset.trans tsupport_mul_subset_right hψSubJ
      have hSum1 := (hSumAlong ψ1 hψ1CD hψ1Supp).1
      have hEq1 : ∀ n : ℤ, (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) = 𝓕 ψ1 (lam n) := fun n => by
        rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        by_cases hξ : ξ ∈ J
        · rw [Set.indicator_of_mem hξ, smul_eq_mul]; dsimp only [ψ1]
          have hExp : Complex.exp (↑(-2 * Real.pi * ξ * lam n) * Complex.I) =
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) := by
            congr 1; push_cast; ring
          rw [hExp]; ring
        · rw [Set.indicator_of_notMem hξ]
          have h0 : ψ1 ξ = 0 := by by_contra hne; exact hξ (hψ1SubJ (subset_tsupport ψ1 hne))
          simp [h0]
      simp_rw [hEq1]
      refine Summable.of_norm_bounded (hSum1.norm.mul_left ‖α‖) fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hαCoord n) (norm_nonneg _)
    have hSumQuad : Summable (fun n : ℤ => ∫ ξ in J, ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) := by
      obtain ⟨Mψ, hMψ⟩ := hCompJ.exists_bound_of_continuousOn hψCD.continuous.continuousOn
      set Mψ₀ := max Mψ 0
      have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
      refine Summable.of_norm_bounded (hA.summable.mul_left ((volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2)))) fun n => ?_
      have hIntC : IntegrableOn (fun _ : ℝ => Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2)) J :=
        integrableOn_const (hs := hCompJ.measure_lt_top.ne)
      have h1 : ‖∫ ξ in J, ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))‖ ≤
          ∫ _ in J, Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2) := by
        refine norm_integral_le_of_norm_le hIntC ((ae_restrict_iff' hMeasJ).mpr
          (Filter.Eventually.of_forall fun ξ hξ => ?_))
        have hξb : |ξ| ≤ b := by
          rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [norm_mul, norm_mul]
        have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))‖ = 1 := by
          have hEq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ) =
              (((-2 * Real.pi * ξ * lam n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE1, mul_one]
        refine mul_le_mul (le_trans (hMψ ξ hξ) (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
        calc ‖quadKernel (2 * Real.pi * ξ * α n)‖
            ≤ (2 * Real.pi * ξ * α n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * ξ ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2 := by
              have hξ2 : ξ ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξb 2
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      linarith [show (volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2 * |α n| ^ 2)) =
        (volume J).toReal * (Mψ₀ * (2 * Real.pi ^ 2 * b ^ 2)) * |α n| ^ 2 by ring]
    -- Combine hLinId + hQuadSwap = ∫_J ψ * (-F) = - deltaHatEval1D Λ₀ ψ
    have hIntSum : (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ)) +
        (∫ ξ in J, ψ ξ * quadOp lam α ξ) = -(∫ ξ in J, ψ ξ * F ξ) := by
      have hInt1 : IntegrableOn (fun ξ => ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj α : ℝ → ℂ) ξ)) J := by
        have hM1 : MemLp (fun ξ => ψ ξ * (-2 * Real.pi * Complex.I * (ξ : ℂ))) 2 (volume.restrict J) :=
          memLp_of_continuousOn_isCompact hCompJ
            (hψCD.continuous.mul (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        have hI := hM1.integrable_mul (Lp.memLp (Aadj α))
        refine hI.congr (Filter.Eventually.of_forall fun ξ => by dsimp only [Pi.mul_apply]; ring)
      have hInt2 : IntegrableOn (fun ξ => ψ ξ * quadOp lam α ξ) J :=
        (hψCD.continuous.continuousOn.mul ((lem_2_4_part1 a b lam ha hab).2.1 α).1).integrableOn_compact hCompJ
      rw [← integral_add hInt1 hInt2, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hEqAe] with ξ hξ
      calc ψ ξ * (-2 * Real.pi * Complex.I * (ξ : ℂ) * (Aadj α : ℝ → ℂ) ξ) + ψ ξ * quadOp lam α ξ
          = ψ ξ * (-2 * Real.pi * Complex.I * (ξ : ℂ) * (Aadj α : ℝ → ℂ) ξ + quadOp lam α ξ) := by ring
        _ = ψ ξ * (-F ξ) := by rw [hξ]
        _ = -(ψ ξ * F ξ) := by ring
    -- Term-by-term sum equals 𝓕 ψ (lamP n) - 𝓕 ψ (lam n)
    have hTermEq : ∀ n : ℤ,
        (α n : ℂ) * (∫ ξ in J, ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) +
        (∫ ξ in J, ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) =
        𝓕 ψ (lamP n) - 𝓕 ψ (lam n) := by
      intro n
      rw [← integral_const_mul]
      have hI1 : IntegrableOn (fun ξ => (α n : ℂ) * (ψ ξ * ((-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ))))) J :=
        (continuous_const.mul (hψCD.continuous.mul ((continuous_const.mul Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const))))).continuousOn.integrableOn_compact hCompJ
      have hI2 : IntegrableOn (fun ξ => ψ ξ * (quadKernel (2 * Real.pi * ξ * α n) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)))) J := by
        refine ContinuousOn.integrableOn_compact hCompJ ?_
        refine hψCD.continuous.continuousOn.mul ((Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_))
        · unfold quadKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)))).sub continuous_const).add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_id).mul continuous_const)))
        · exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      rw [← integral_add hI1 hI2]
      have hFourJ : ∀ y : ℝ, 𝓕 ψ y = ∫ ξ in J, ψ ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) := by
        intro y
        rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        by_cases hξ : ξ ∈ J
        · rw [Set.indicator_of_mem hξ, smul_eq_mul, mul_comm]; congr 2; push_cast; ring
        · rw [Set.indicator_of_notMem hξ]
          have h0 : ψ ξ = 0 := by by_contra hne; exact hξ (hψSubJ (subset_tsupport ψ hne))
          simp [h0]
      have hSubE : ∀ y : ℝ, IntegrableOn (fun ξ => ψ ξ *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) J := fun y =>
        (hψCD.continuous.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn.integrableOn_compact hCompJ
      rw [hFourJ (lamP n), hFourJ (lam n), ← integral_sub (hSubE (lamP n)) (hSubE (lam n))]
      refine setIntegral_congr_fun hMeasJ fun ξ _ => ?_
      unfold quadKernel
      have hExpP : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lamP n : ℂ)) =
          Complex.exp (-Complex.I * ((2 * Real.pi * ξ * α n : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (lam n : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [lamP, lam]; push_cast; ring
      rw [hExpP]; push_cast; ring
    have hDelta0 : deltaHatEval1D (Set.range lam) ψ = ∑' n : ℤ, 𝓕 ψ (lam n) := by
      unfold deltaHatEval1D
      exact (Equiv.ofInjective lam hInj0).tsum_eq (fun y => 𝓕 ψ (y : ℝ)) |>.symm
    have hDeltaP : deltaHatEval1D Λ ψ = ∑' n : ℤ, 𝓕 ψ (lamP n) := by
      unfold deltaHatEval1D
      exact (Equiv.ofInjective lamP hInjP).tsum_eq (fun y => 𝓕 ψ (y : ℝ)) |>.symm
    have hDiffEq : (∑' n : ℤ, 𝓕 ψ (lamP n)) - (∑' n : ℤ, 𝓕 ψ (lam n)) = -(∑' n : ℤ, 𝓕 ψ (lam n)) := by
      rw [← hSumLamP.tsum_sub hSumLam]
      simp_rw [← hTermEq]
      rw [hSumLin.tsum_add hSumQuad, ← hLinId, ← hQuadSwap, hIntSum, ← hFDist ψ ⟨hψCD, hψSupp, hψSub⟩, hDelta0]
    rw [hDeltaP]
    linear_combination hDiffEq
  -- Extend FourierVanishesOn1D from Hermitian ψ to all ψ ∈ C_c^∞(symBandOpen a b) by ψ = ψ₊ + I • ψ₋
  have hVanish : FourierVanishesOn1D Λ (symBandOpen a b) := by
    intro ψ ⟨hψCD, hψSupp, hψSub⟩
    let ψp : ℝ → ℂ := fun ξ => (1 / 2 : ℂ) * (ψ ξ + starRingEnd ℂ (ψ (-ξ)))
    let ψm : ℝ → ℂ := fun ξ => (-Complex.I / 2) * (ψ ξ - starRingEnd ℂ (ψ (-ξ)))
    have hSymOpen : ∀ ξ : ℝ, ξ ∈ symBandOpen a b → -ξ ∈ symBandOpen a b := fun ξ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    have hψpSm : IsSmoothCompactSupportIn (symBandOpen a b) ψp := by
      refine ⟨contDiff_const.mul (hψCD.add (Complex.conjCLE.contDiff.comp (hψCD.comp contDiff_neg))),
        (hψSupp.add ((hψSupp.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _))).mul_left, ?_⟩
      refine Subset.trans tsupport_mul_subset_right ?_
      refine Subset.trans (tsupport_add _ _) (union_subset hψSub ?_)
      have hSubNeg : tsupport (fun ξ => starRingEnd ℂ (ψ (-ξ))) ⊆ (Neg.neg) ⁻¹' (tsupport ψ) := by
        refine closure_minimal (fun ξ hξ => ?_) (isClosed_closure.preimage continuous_neg)
        simp only [Function.mem_support, ne_eq, map_eq_zero] at hξ
        exact subset_closure hξ
      exact Subset.trans hSubNeg fun ξ hξ => by
        have := hSymOpen (-ξ) (hψSub hξ); rwa [neg_neg] at this
    have hψmSm : IsSmoothCompactSupportIn (symBandOpen a b) ψm := by
      refine ⟨contDiff_const.mul (hψCD.sub (Complex.conjCLE.contDiff.comp (hψCD.comp contDiff_neg))),
        (hψSupp.sub ((hψSupp.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _))).mul_left, ?_⟩
      refine Subset.trans tsupport_mul_subset_right ?_
      refine Subset.trans (tsupport_sub _ _) (union_subset hψSub ?_)
      have hSubNeg : tsupport (fun ξ => starRingEnd ℂ (ψ (-ξ))) ⊆ (Neg.neg) ⁻¹' (tsupport ψ) := by
        refine closure_minimal (fun ξ hξ => ?_) (isClosed_closure.preimage continuous_neg)
        simp only [Function.mem_support, ne_eq, map_eq_zero] at hξ
        exact subset_closure hξ
      exact Subset.trans hSubNeg fun ξ hξ => by
        have := hSymOpen (-ξ) (hψSub hξ); rwa [neg_neg] at this
    have hψpHerm : ∀ ξ : ℝ, ψp (-ξ) = starRingEnd ℂ (ψp ξ) := fun ξ => by
      dsimp only [ψp]
      rw [neg_neg, map_mul, map_add, starRingEnd_self_apply]
      simp only [map_div₀, map_one, map_ofNat]
      ring
    have hψmHerm : ∀ ξ : ℝ, ψm (-ξ) = starRingEnd ℂ (ψm ξ) := fun ξ => by
      dsimp only [ψm]
      rw [neg_neg, map_mul, map_sub, starRingEnd_self_apply]
      simp only [map_div₀, map_neg, map_ofNat, Complex.conj_I]
      ring
    have hDecomp : ψ = fun ξ => ψp ξ + Complex.I * ψm ξ := by
      ext ξ; dsimp only [ψp, ψm]
      have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, hI]; ring
    have hVanP := hVanishHerm ψp hψpSm hψpHerm
    have hVanM := hVanishHerm ψm hψmSm hψmHerm
    have hFourDecomp : ∀ y : ℝ, 𝓕 ψ y = 𝓕 ψp y + Complex.I * 𝓕 ψm y := fun y => by
      rw [hDecomp]
      have hIntP : Integrable ψp volume := hψpSm.1.continuous.integrable_of_hasCompactSupport hψpSm.2.1
      have hIntM : Integrable ψm volume := hψmSm.1.continuous.integrable_of_hasCompactSupport hψmSm.2.1
      have hContExp : Continuous (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [smul_eq_mul]; ring
      · exact hIntP.norm.mono' (hContExp.aestronglyMeasurable.smul hψpSm.1.continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      · exact hIntM.norm.mono'
          (continuous_const.aestronglyMeasurable.mul
            (hContExp.aestronglyMeasurable.smul hψmSm.1.continuous.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun ξ => by
            rw [norm_mul, Complex.norm_I, one_mul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hSumP : Summable (fun y : Λ => 𝓕 ψp (y : ℝ)) := by
      obtain ⟨Cp, hCp0, hCp⟩ := fourier_decay_sq_of_smooth_compact hψpSm.1 hψpSm.2.1
      exact ((tiles_tail_of_boundedDensity_sq_decay hBD hCp0 (fun u => by simpa using hCp (-u))).1 0).of_norm
        |>.congr (fun y => by simp)
    have hSumM : Summable (fun y : Λ => 𝓕 ψm (y : ℝ)) := by
      obtain ⟨Cm, hCm0, hCm⟩ := fourier_decay_sq_of_smooth_compact hψmSm.1 hψmSm.2.1
      exact ((tiles_tail_of_boundedDensity_sq_decay hBD hCm0 (fun u => by simpa using hCm (-u))).1 0).of_norm
        |>.congr (fun y => by simp)
    unfold deltaHatEval1D at hVanP hVanM ⊢
    simp_rw [hFourDecomp]
    rw [hSumP.tsum_add (hSumM.mul_left Complex.I), tsum_mul_left, hVanP, hVanM, mul_zero, add_zero]
  -- Step 3: construct nonzero real even Schwartz tile f = 𝓕⁻ gS supported strictly inside (a, b) ∪ (-b, -a)
  set a' : ℝ := a + (b - a) / 4
  set b' : ℝ := b - (b - a) / 4
  have ha'lt : a' < b' := by dsimp only [a', b']; linarith
  let χ : ℝ → ℝ := fun ξ => bumpPsi0 ((ξ - a') / (b' - a'))
  let gFun : ℝ → ℂ := fun ξ => ((χ ξ + χ (-ξ) : ℝ) : ℂ)
  have hχCD : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_bumpPsi0.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hgCD : ContDiff ℝ (⊤ : ℕ∞) gFun :=
    Complex.ofRealCLM.contDiff.comp (hχCD.add (hχCD.comp contDiff_neg))
  have hχZero : ∀ ξ : ℝ, ξ ∉ Ioo a' b' → χ ξ = 0 := fun ξ hξ => by
    dsimp only [χ]
    refine bumpPsi0_eq_zero_of_not_mem_Ioo fun h => hξ ?_
    exact ⟨by have := (lt_div_iff₀ (by linarith : 0 < b' - a')).mp h.1; linarith,
      by have := (div_lt_iff₀ (by linarith : 0 < b' - a')).mp h.2; linarith⟩
  have hχTsupp : tsupport χ ⊆ Icc a' b' := by
    refine closure_minimal (fun ξ hξ => ?_) isClosed_Icc
    simp only [Function.mem_support] at hξ
    by_contra hnot
    exact hξ (hχZero ξ (fun h => hnot (Ioo_subset_Icc_self h)))
  have hgTsupp : tsupport gFun ⊆ Icc (-b') (-a') ∪ Icc a' b' := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_Icc.union isClosed_Icc)
    simp only [Function.mem_support, gFun, ne_eq, Complex.ofReal_eq_zero] at hξ
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have h1 : χ ξ = 0 := hχZero ξ (fun h => hnot.2 (Ioo_subset_Icc_self h))
    have h2 : χ (-ξ) = 0 := hχZero (-ξ) (fun h => hnot.1 ⟨by linarith [h.2], by linarith [h.1]⟩)
    exact hξ (by linarith)
  have hgTsuppOpen : tsupport gFun ⊆ symBandOpen a b :=
    Subset.trans hgTsupp fun ξ hξ => by
      rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by dsimp only [b'] at h1; linarith, by dsimp only [a'] at h2; linarith⟩
      · exact Or.inr ⟨by dsimp only [a'] at h1; linarith, by dsimp only [b'] at h2; linarith⟩
  have hgSupp : HasCompactSupport gFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc)
      (Subset.trans subset_closure hgTsupp)
  let gS : 𝓢(ℝ, ℂ) := hgSupp.toSchwartzMap hgCD
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ gS
  have hfFour : 𝓕 (f : ℝ → ℂ) = gFun := by
    change 𝓕 ((𝓕⁻ gS : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = gFun
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq gS]
    rfl
  have hfEval : ∀ x : ℝ, (f : ℝ → ℂ) x =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * gFun ξ := by
    intro x
    change (𝓕⁻ gS : 𝓢(ℝ, ℂ)) x = _
    rw [SchwartzMap.fourierInv_coe]
    change 𝓕⁻ gFun x = _
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  have hfEqFourNeg : ∀ x : ℝ, (f : ℝ → ℂ) x = 𝓕 gFun (-x) := fun x => by
    rw [hfEval x, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  have hfEven : ∀ x : ℝ, (f : ℝ → ℂ) (-x) = (f : ℝ → ℂ) x := fun x => by
    rw [hfEval (-x), hfEval x, ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [gFun]
    rw [neg_neg, add_comm]
    congr 2; push_cast; ring
  have hfReal : ∀ x : ℝ, ((f : ℝ → ℂ) x).im = 0 := fun x => by
    have hConj : starRingEnd ℂ ((f : ℝ → ℂ) x) = (f : ℝ → ℂ) x := by
      calc starRingEnd ℂ ((f : ℝ → ℂ) x)
          = starRingEnd ℂ (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * gFun ξ) := by
              rw [hfEval x]
        _ = ∫ ξ : ℝ, starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * gFun ξ) :=
              integral_conj.symm
        _ = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * (ξ : ℂ)) * gFun ξ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
              dsimp only [gFun]
              rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
              congr 2
              simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
        _ = (f : ℝ → ℂ) (-x) := (hfEval (-x)).symm
        _ = (f : ℝ → ℂ) x := hfEven x
    have := congrArg Complex.im hConj
    simp only [Complex.conj_im] at this
    linarith
  have hfNonzero : ∃ x : ℝ, (f : ℝ → ℂ) x ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [hfEval 0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, gFun]
    rw [integral_complex_ofReal]
    have hPos : 0 < ∫ ξ : ℝ, (χ ξ + χ (-ξ)) := by
      have hNonneg : ∀ ξ : ℝ, 0 ≤ χ ξ + χ (-ξ) := fun ξ => add_nonneg (bumpPsi0_nonneg _) (bumpPsi0_nonneg _)
      have hMid : (0 : ℝ) < χ ((a' + b') / 2) + χ (-((a' + b') / 2)) := by
        have h1 : 0 < χ ((a' + b') / 2) := by
          dsimp only [χ]
          have hHalf : ((a' + b') / 2 - a') / (b' - a') = 1 / 2 := by
            field_simp [ne_of_gt (sub_pos.mpr ha'lt)]; ring
          rw [hHalf]; unfold bumpPsi0
          rw [ite_eq_left_iff.mpr fun h => (h ⟨by norm_num, by norm_num⟩).elim]
          exact Real.exp_pos _
        linarith [bumpPsi0_nonneg ((-((a' + b') / 2) - a') / (b' - a'))]
      have hIntG : Integrable (fun ξ : ℝ => χ ξ + χ (-ξ)) volume :=
        (hχCD.continuous.add (hχCD.continuous.comp continuous_neg)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc) fun ξ hξ => by
            have : gFun ξ ≠ 0 := by dsimp only [gFun]; exact Complex.ofReal_ne_zero.mpr hξ
            exact hgTsupp (subset_tsupport gFun this))
      exact integral_pos_of_integrable_nonneg_nonzero
        (hχCD.continuous.add (hχCD.continuous.comp continuous_neg)) hIntG hNonneg (ne_of_gt hMid)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPos)
  have hfRealEven : IsRealEvenSchwartz1D f := ⟨hfNonzero, hfReal, hfEven⟩
  -- Tiling everywhere with centered tail decay
  obtain ⟨Cf, hCf0, hCf⟩ := fourier_decay_sq_of_smooth_compact hgCD hgSupp
  have hfDecay : ∀ u : ℝ, ‖(f : ℝ → ℂ) u‖ ≤ Cf / (1 + u ^ 2) := fun u => by
    rw [hfEqFourNeg u]; simpa using hCf (-u)
  obtain ⟨hTileSum, hTileTail, hTileComp⟩ := tiles_tail_of_boundedDensity_sq_decay hBD hCf0 hfDecay
  have hTileZero : ∀ x : ℝ, (∑' y : Λ, (f : ℝ → ℂ) (x - (y : ℝ))) = 0 := by
    intro x
    let φx : ℝ → ℂ := fun ξ => gFun ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
    have hφxSm : IsSmoothCompactSupportIn (symBandOpen a b) φx := by
      refine ⟨hgCD.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
        hgSupp.mul_right, Subset.trans tsupport_mul_subset_left hgTsuppOpen⟩
    have hFourEq : ∀ y : ℝ, 𝓕 φx y = (f : ℝ → ℂ) (x - y) := fun y => by
      rw [Real.fourier_real_eq_integral_exp_smul, hfEval (x - y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [φx]
      rw [smul_eq_mul, ← mul_assoc, mul_comm (Complex.exp _) (gFun ξ), mul_assoc, ← Complex.exp_add, mul_comm (gFun ξ)]
      congr 2; push_cast; ring
    have hV := hVanish φx hφxSm
    unfold deltaHatEval1D at hV
    simpa [hFourEq] using hV
  have hTiles : TilesEverywhereWithTail1D (fun x => f x) Λ 0 :=
    ⟨fun x => ⟨hTileSum x, hTileZero x⟩, hTileTail, hTileComp⟩
  have hPertCycle : ∀ n : ℤ,
      |lamP n - cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ (n : ℝ)| ≤ 1 / (8 * Dmax) := fun n => by
    rw [← hφEq]; dsimp only [lamP]; rw [add_sub_cancel_left]; exact le_trans (hαCoord n) hαNorm
  exact ⟨C₀, hC₀, lamP, f, hPertCycle, hMonoP, hGapsTight, hUD, hBD, hfRealEven, by rwa [hfFour], hTiles, hVanish, hBeur, hSym⟩

/-- **Theorem 1 (100% Unconditional Proof):** Prescribed simultaneous Beurling and symmetric
density spectra with a nonzero real even Schwartz level-zero tile and distributional gap `δ̂_Λ = 0`. -/
theorem thm_1_level_zero_spectra_proof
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
      symSpectrum1D Λ = Set.Icc dmin dmax := by
  have hDmax : 0 < Dmax := by linarith
  obtain ⟨_, _, lamP, f, _, _, _, hUD, hBD, hfRE, hSupp, hTiles, hVanish, hBeur, hSym⟩ :=
    thm_1_level_zero_spectra_small m Dmin dmin dmax Dmax a b (1 / (8 * Dmax))
      hDmin hd₁ hd₂ hd₃ ha hWin (by positivity)
  exact ⟨Set.range lamP, f, hUD, hBD, hfRE, hSupp, hTiles, hVanish, hBeur, hSym⟩

/-- **Corollary 1.1 (100% Unconditional Proof):** Separation of ordinary symmetric density `d`
and uniform density (`D⁻(Λ) = Dmin < Dmax = D⁺(Λ)`). -/
theorem cor_1_1_ordinary_vs_uniform_proof
    (Dmin Dmax d : ℝ) (hDmin : 0 < Dmin) (hD : Dmin < Dmax) (hd₁ : Dmin ≤ d) (hd₂ : d ≤ Dmax) :
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧
      BoundedDensity1D Λ ∧
      IsRealEvenSchwartz1D f ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      HasSymDensity1D Λ d ∧
      lowerBeurlingDensity1D Λ = Dmin ∧
      upperBeurlingDensity1D Λ = Dmax ∧
      (∀ D : ℝ, ¬ HasUniformDensity1D Λ D) := by
  set a : ℝ := Dmin / 8
  set b : ℝ := Dmin / 4
  have ha : 0 < a := by dsimp only [a]; linarith
  have hWin : InHalfWindow 0 Dmin Dmax a b :=
    Or.inl ⟨by dsimp only [a]; linarith, by dsimp only [a, b]; linarith, by dsimp only [b]; linarith⟩
  obtain ⟨Λ, f, hUD, hBD, hfRE, _, hTiles, _, hBeur, hSym⟩ :=
    thm_1_level_zero_spectra_proof 0 Dmin d d Dmax a b hDmin hd₁ (le_refl d) hd₂ ha hWin
  have hHasSym : HasSymDensity1D Λ d := by
    unfold HasSymDensity1D; rw [hSym, Set.Icc_self]
  have hLo : lowerBeurlingDensity1D Λ = Dmin := by
    unfold lowerBeurlingDensity1D; rw [hBeur, csInf_Icc hD.le]
  have hHi : upperBeurlingDensity1D Λ = Dmax := by
    unfold upperBeurlingDensity1D; rw [hBeur, csSup_Icc hD.le]
  have hNoUnif : ∀ D : ℝ, ¬ HasUniformDensity1D Λ D := by
    intro D hUnif
    have hEqAll : ∀ L ∈ beurlingSpectrum1D Λ, L = D := by
      intro L ⟨xSeq, RSeq, hRtop, hLim⟩
      have hLimD : Tendsto (fun k => ((Λ ∩ Ico (xSeq k) (xSeq k + RSeq k)).ncard : ℝ) / RSeq k)
          atTop (𝓝 D) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨R₀, _, hR₀⟩ := hUnif ε hε
        filter_upwards [hRtop.eventually (eventually_ge_atTop R₀)] with k hk
        simpa [Real.dist_eq] using hR₀ (RSeq k) hk (xSeq k)
      exact tendsto_nhds_unique hLim hLimD
    have h1 : Dmin = D := hEqAll Dmin (by rw [hBeur]; exact ⟨le_refl _, hD.le⟩)
    have h2 : Dmax = D := hEqAll Dmax (by rw [hBeur]; exact ⟨hD.le, le_refl _⟩)
    linarith
  exact ⟨Λ, f, hUD, hBD, hfRE, hTiles, hHasSym, hLo, hHi, hNoUnif⟩

end Lane1
end KLLevelZero
end