/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import KLLevelZero.Proofs.Lane2.Basic
public import KLLevelZero.Proofs.Lane2.Lem31
public import KLLevelZero.Proofs.Lane2.Prop35

/-!
# Proof of Theorem 3 (Exact Exponential vs. Stretched-Exponential Decay Dichotomy)

1. Part (1): If `f ∈ L¹(ℝ) \ {0}` satisfies `∫ ‖f x‖ exp(δ |x|) dx < ∞` (`δ > 0`) and `f + Λ`
   tiles `ℝ` at level `0`, then `𝓕 f` extends holomorphically to `{|Im z| < δ / (2π)}` and is
   not identically zero (by `L¹` Fourier inversion), so by the identity principle `𝓕 f ≠ 0` on
   `(-η, η) \ {0}` for some `η > 0`. Direct Fubini–Tonelli shows `δ̂_Λ = 0` on `(-η, η) \ {0}`,
   and Lemma 3.1 gives `δ̂_Λ|_{(-η, η)} = c₀ δ_0`, uniform density with `O(1)` discrepancy, and
   a nonnegative nonzero-level Schwartz tiling.
2. Part (2): For any `p ∈ (0, 1)`, taking `Λ` from Theorem 1 and the infinite sinc product
   `h(x) = ∏_{j≥1} sinc(2π r_j x)` (`r_j = A j^{-1/p}`, `∑ r_j < (b - a) / 4`) gives a real
   even Schwartz tile `f(x) = 2 cos(π (a + b) x) h(x)` with `‖f x‖ ≤ 4 exp(-c |x|^p)`.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Part 1: Exponential-Moment Level-Zero Tilings Force Uniform Density and `O(1)` Discrepancy -/

/-- Elementary bound `|x| * exp(a * |x|) ≤ (1 / (δ - a)) * exp(δ * |x|)` for `0 ≤ a < δ`. -/
lemma abs_mul_exp_le_exp {a δ : ℝ} (had : a < δ) (x : ℝ) :
    |x| * Real.exp (a * |x|) ≤ (1 / (δ - a)) * Real.exp (δ * |x|) := by
  have hpos : 0 < δ - a := sub_pos.mpr had
  have hexp : (δ - a) * |x| ≤ Real.exp ((δ - a) * |x|) := by
    linarith [Real.add_one_le_exp ((δ - a) * |x|)]
  have hmul : (δ - a) * (|x| * Real.exp (a * |x|)) ≤ Real.exp (δ * |x|) := by
    calc (δ - a) * (|x| * Real.exp (a * |x|))
        = ((δ - a) * |x|) * Real.exp (a * |x|) := by ring
      _ ≤ Real.exp ((δ - a) * |x|) * Real.exp (a * |x|) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp ((δ - a) * |x| + a * |x|) := (Real.exp_add _ _).symm
      _ = Real.exp (δ * |x|) := by congr 1; ring
  rw [one_div_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- The Laplace–Fourier extension `F(z) = ∫ x, f x * exp(-2πi x z)` is complex-differentiable
on the open strip `{z : ℂ | |z.im| < δ / (2π)}`. -/
lemma differentiableOn_fourier_strip {f : ℝ → ℂ} {δ : ℝ} (_hδ : 0 < δ)
    (hf_int : Integrable f volume)
    (hf_exp : Integrable (fun x : ℝ => ‖f x‖ * Real.exp (δ * |x|)) volume) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z) * f x)
      {z : ℂ | |z.im| < δ / (2 * Real.pi)} := by
  intro z₀ hz₀
  set S : Set ℂ := {z : ℂ | |z.im| < δ / (2 * Real.pi)}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  set r : ℝ := (δ / (2 * Real.pi) - |z₀.im|) / 2
  have hr : 0 < r := by dsimp [r]; linarith [show |z₀.im| < δ / (2 * Real.pi) from hz₀]
  set b : ℝ := |z₀.im| + r
  have hb_lt : 2 * Real.pi * b < δ := by
    have h1 : b < δ / (2 * Real.pi) := by dsimp [b, r]; linarith [show |z₀.im| < δ / (2 * Real.pi) from hz₀]
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact (lt_div_iff₀' h2pi).mp h1
  let F : ℂ → ℝ → ℂ := fun z x => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z) * f x
  let F' : ℂ → ℝ → ℂ := fun z x => (-2 * Real.pi * Complex.I * (x : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z) * f x
  have hnorm_exp : ∀ (z : ℂ) (x : ℝ),
      ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z)‖ = Real.exp (2 * Real.pi * x * z.im) := by
    intro z x
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume :=
    Eventually.of_forall fun z =>
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume := by
    refine Integrable.mono' hf_exp (hF_meas.self_of_nhds) (Eventually.of_forall fun x => ?_)
    dsimp [F]
    rw [norm_mul, hnorm_exp]
    have hle : 2 * Real.pi * x * z₀.im ≤ δ * |x| := by
      have h1 : 2 * Real.pi * x * z₀.im ≤ 2 * Real.pi * |x| * |z₀.im| := by
        have : x * z₀.im ≤ |x * z₀.im| := le_abs_self _
        rw [abs_mul] at this
        have h2pi : 0 ≤ 2 * Real.pi := by positivity
        nlinarith
      have h2 : 2 * Real.pi * |z₀.im| ≤ δ := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        have := (lt_div_iff₀' h2pi).mp (show |z₀.im| < δ / (2 * Real.pi) from hz₀)
        linarith
      nlinarith [abs_nonneg x]
    have hmul := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (norm_nonneg (f x))
    linarith
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hc1 : Continuous (fun x : ℝ => (-2 * Real.pi * Complex.I * (x : ℂ))) :=
      continuous_const.mul Complex.continuous_ofReal
    have hc2 : Continuous (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z₀)) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact (hc1.aestronglyMeasurable.mul hc2.aestronglyMeasurable).mul hf_int.aestronglyMeasurable
  set C_dom : ℝ := (2 * Real.pi) / (δ - 2 * Real.pi * b)
  have hbound_int : Integrable (fun x : ℝ => C_dom * (‖f x‖ * Real.exp (δ * |x|))) volume :=
    hf_exp.const_mul C_dom
  have hbound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ r,
      ‖F' z x‖ ≤ C_dom * (‖f x‖ * Real.exp (δ * |x|)) := by
    refine Eventually.of_forall fun x z hz => ?_
    have hz_im : |z.im| ≤ b := by
      have hdist : |z.im - z₀.im| < r := by
        calc |z.im - z₀.im| = |(z - z₀).im| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
          _ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : |z.im| ≤ |z.im - z₀.im| + |z₀.im| := by
        simpa [sub_add_cancel] using abs_add_le (z.im - z₀.im) z₀.im
      dsimp [b]; linarith
    dsimp [F']
    rw [norm_mul, norm_mul, hnorm_exp]
    have hpref : ‖(-2 * Real.pi * Complex.I * (x : ℂ))‖ = 2 * Real.pi * |x| := by
      simp [abs_of_pos Real.pi_pos, mul_assoc]
    rw [hpref]
    have hexp_le : Real.exp (2 * Real.pi * x * z.im) ≤ Real.exp (2 * Real.pi * b * |x|) := by
      apply Real.exp_le_exp.mpr
      have h1 : x * z.im ≤ |x| * |z.im| := by
        calc x * z.im ≤ |x * z.im| := le_abs_self _
          _ = |x| * |z.im| := abs_mul _ _
      have h2 : |x| * |z.im| ≤ |x| * b := mul_le_mul_of_nonneg_left hz_im (abs_nonneg x)
      nlinarith [Real.pi_pos]
    have hdom := abs_mul_exp_le_exp hb_lt x
    calc 2 * Real.pi * |x| * Real.exp (2 * Real.pi * x * z.im) * ‖f x‖
        ≤ 2 * Real.pi * (|x| * Real.exp (2 * Real.pi * b * |x|)) * ‖f x‖ := by
          have h1 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 2 * Real.pi * |x| by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))
          linarith
      _ ≤ 2 * Real.pi * ((1 / (δ - 2 * Real.pi * b)) * Real.exp (δ * |x|)) * ‖f x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg (f x))
          exact mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = C_dom * (‖f x‖ * Real.exp (δ * |x|)) := by dsimp [C_dom]; ring
  have hdiff_pt : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w => F w x) (F' z x) z := by
    refine Eventually.of_forall fun x z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -2 * Real.pi * Complex.I * (x : ℂ) * w)
        (-2 * Real.pi * Complex.I * (x : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 * Real.pi * Complex.I * (x : ℂ))
    have h2 := (h1.cexp).mul_const (f x)
    convert h2 using 1; ring
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff_pt).2).differentiableAt.differentiableWithinAt

/-- **Theorem 3 (Part 1):** Any level-zero tiling over a nonempty bounded-density set `Λ` by an
integrable function `f` that is nonzero on a set of positive measure (`¬ f =ᵐ 0`) with an
integrable exponential moment (`δ > 0`) forces `δ̂_Λ|_{(-η, η)} = c₀ δ_0`, uniform density with
`O(1)` discrepancy, and a nonnegative nonzero-level Schwartz tiling. -/
theorem thm_3_part1
    (Λ : Set ℝ) (hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (f : ℝ → ℂ) (δ : ℝ) (hδ : 0 < δ) (hf_int : Integrable f) (hf_nz : ¬ (f =ᵐ[volume] 0))
    (hf_exp : Integrable (fun x : ℝ => ‖f x‖ * Real.exp (δ * |x|)))
    (hTile : TilesAtLevel1D f Λ 0) :
    ∃ η c₀ : ℝ, 0 < η ∧ 0 < c₀ ∧
      FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀ ∧
      HasUniformDensity1D Λ c₀ ∧
      (∃ B : ℝ, ∀ x R : ℝ, 0 < R →
        |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B) ∧
      (∃ θ : 𝓢(ℝ, ℂ), (∀ x : ℝ, (θ x).im = 0 ∧ 0 ≤ (θ x).re) ∧
        TilesEverywhereWithTail1D (fun x => θ x) Λ (c₀ : ℂ)) := by
  let S : Set ℂ := {z : ℂ | |z.im| < δ / (2 * Real.pi)}
  let F : ℂ → ℂ := fun z => ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z) * f x
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    show |(a • z₁ + b • z₂).im| < δ / (2 * Real.pi)
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
    rw [him]
    calc |a * z₁.im + b * z₂.im|
        ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
      _ = a * |z₁.im| + b * |z₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (δ / (2 * Real.pi)) + b * (δ / (2 * Real.pi)) := by
          have h1 : a * |z₁.im| ≤ a * (δ / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hz₁.le ha
          have h2 : b * |z₂.im| ≤ b * (δ / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hz₂.le hb
          by_cases ha0 : a = 0
          · subst ha0; have hb1 : b = 1 := by linarith
            subst hb1; simp only [zero_mul, one_mul, zero_add]; exact hz₂
          · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1s : a * |z₁.im| < a * (δ / (2 * Real.pi)) := mul_lt_mul_of_pos_left hz₁ hapos
            linarith
      _ = δ / (2 * Real.pi) := by rw [← add_mul, hab, one_mul]
  have hF_diff : DifferentiableOn ℂ F S := differentiableOn_fourier_strip hδ hf_int hf_exp
  have hF_ana : AnalyticOnNhd ℂ F S := hF_diff.analyticOnNhd hS_open
  have hF_real : ∀ ξ : ℝ, F (ξ : ℂ) = 𝓕 f ξ := fun ξ => by
    rw [fourier_eq_integral_cexp]
  -- F is smooth on ℝ
  have hF_smooth_R : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    have hmem : (ξ : ℂ) ∈ S := by show |((ξ : ℂ)).im| < δ / (2 * Real.pi); simp; positivity
    have h1 : ContDiffAt ℂ (⊤ : ℕ∞) F (ξ : ℂ) := (hF_ana (ξ : ℂ) hmem).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => F (t : ℂ)) ξ :=
      (h1.restrict_scalars ℝ).comp ξ Complex.ofRealCLM.contDiff.contDiffAt
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hF_real t).symm)
  -- F is not identically zero on ℝ (by Schwartz Fourier inversion + Fubini + fundamental lemma)
  have hF_ne_zero : ∃ ξ₀ : ℝ, 𝓕 f ξ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hae0 : f =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_int.locallyIntegrable fun φ hφ_diff hφ_supp => ?_
      let φC : ℝ → ℂ := fun x => (φ x : ℂ)
      have hφC_diff : ContDiff ℝ (⊤ : ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ_diff
      have hφC_supp : HasCompactSupport φC := hφ_supp.comp_left Complex.ofReal_zero
      let φS : 𝓢(ℝ, ℂ) := hφC_supp.toSchwartzMap hφC_diff
      let ψS : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ φS
      have hinv : ∀ x : ℝ, (φ x : ℂ) = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ψS ξ := fun x => by
        have h1 := congrFun (φS.continuous.fourierInv_fourier_eq φS.integrable ψS.integrable) x
        change 𝓕⁻ (ψS : ℝ → ℂ) x = (φ x : ℂ) at h1
        rw [← h1, fourierInv_eq_integral_cexp]
      have hFub_int : Integrable (fun p : ℝ × ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) * ψS p.2 * f p.1)
          (volume.prod volume) := by
        refine Integrable.mono' (hf_int.norm.mul_prod ψS.integrable.norm) ?_ (Eventually.of_forall fun p => ?_)
        · have hc : Continuous (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) :=
            Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
                (Complex.continuous_ofReal.comp continuous_fst))
          exact (hc.aestronglyMeasurable.mul ψS.continuous.aestronglyMeasurable.comp_snd).mul
            hf_int.aestronglyMeasurable.comp_fst
        · rw [norm_mul, norm_mul]
          have harg : 2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
              ((2 * Real.pi * p.2 * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      calc (∫ x : ℝ, φ x • f x)
          = ∫ x : ℝ, (φ x : ℂ) * f x := rfl
        _ = ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ψS ξ * f x := by
            congr 1; ext x; rw [hinv x, ← integral_mul_const]
        _ = ∫ ξ : ℝ, ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ψS ξ * f x :=
            integral_integral_swap hFub_int
        _ = ∫ ξ : ℝ, ψS ξ * 𝓕 f (-ξ) := by
            congr 1; ext ξ
            rw [fourier_eq_integral_cexp, ← integral_const_mul]
            congr 1; ext x
            have harg : 2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) =
                -2 * Real.pi * Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ) := by push_cast; ring
            rw [harg]; ring
        _ = 0 := by simp [hall]
    exact hf_nz hae0
  -- Identity principle: ∃ η > 0 such that ∀ ξ ∈ Ioo (-η) η \ {0}, 𝓕 f ξ ≠ 0
  have hZero_isolated : ∃ η : ℝ, 0 < η ∧ ∀ ξ ∈ Ioo (-η) η \ {(0 : ℝ)}, 𝓕 f ξ ≠ 0 := by
    have h0S : (0 : ℂ) ∈ S := by show |(0 : ℂ).im| < δ / (2 * Real.pi); simp; positivity
    rcases (hF_ana 0 h0S).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · -- F = 0 near 0 ⇒ F = 0 on all of S, contradicting hF_ne_zero
      have hEq : EqOn F 0 S := hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected h0S hzero
      obtain ⟨ξ₀, hξ₀⟩ := hF_ne_zero
      have hmem : (ξ₀ : ℂ) ∈ S := by show |((ξ₀ : ℂ)).im| < δ / (2 * Real.pi); simp; positivity
      exact absurd ((hF_real ξ₀).symm.trans (hEq hmem)) hξ₀
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨η, hη, hη_ne⟩ := hne
      refine ⟨η, hη, fun ξ ⟨hξ_Ioo, hξ_ne⟩ => ?_⟩
      have hdist : dist (ξ : ℂ) 0 < η := by
        rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.mpr hξ_Ioo
      have hneC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_ne
      rw [← hF_real ξ]
      exact hη_ne hdist hneC
  obtain ⟨η, hη, hη_ne⟩ := hZero_isolated
  -- Fubini–Tonelli: FourierVanishesOn1D Λ (Ioo (-η) η \ {0})
  have hIso : FourierVanishesOn1D Λ (Ioo (-η) η \ {(0 : ℝ)}) := by
    intro χ hχ
    let ψ : ℝ → ℂ := fun ξ => χ ξ / 𝓕 f ξ
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hmem : ξ ∈ Ioo (-η) η \ {(0 : ℝ)}
      · have hmemS : (ξ : ℂ) ∈ S := by show |((ξ : ℂ)).im| < δ / (2 * Real.pi); simp; positivity
        have hFξ_ne : F (ξ : ℂ) ≠ 0 := by rw [hF_real]; exact hη_ne ξ hmem
        have hinv_C : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ => (F z)⁻¹) (ξ : ℂ) :=
          ((hF_ana (ξ : ℂ) hmemS).contDiffAt).inv hFξ_ne
        have hinv_R : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (𝓕 f t)⁻¹) ξ :=
          ((hinv_C.restrict_scalars ℝ).comp ξ Complex.ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq
            (Eventually.of_forall fun t => by dsimp only [Function.comp]; rw [hF_real])
        have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => χ t * (𝓕 f t)⁻¹) ξ :=
          hχ.1.contDiffAt.mul hinv_R
        exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
      · have hnot : ξ ∉ tsupport χ := fun h => hmem (hχ.2.2 h)
        have hev : χ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hevψ : ψ =ᶠ[𝓝 ξ] 0 := hev.mono (fun t ht => by simp [ψ, ht])
        exact contDiffAt_const.congr_of_eventuallyEq hevψ
    have hψ_supp : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact hχ.2.1.isCompact ?_
      intro ξ hξ
      apply subset_tsupport χ
      intro hzero
      exact hξ (by simp [ψ, hzero])
    have hmul_eq : ∀ ξ : ℝ, 𝓕 f ξ * ψ ξ = χ ξ := fun ξ => by
      by_cases hmem : ξ ∈ Ioo (-η) η \ {(0 : ℝ)}
      · exact mul_div_cancel₀ _ (hη_ne ξ hmem)
      · have hzero : χ ξ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hmem (hχ.2.2 h))
        simp [ψ, hzero]
    have hψ_int : Integrable ψ volume := hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_supp
    -- For every y ∈ ℝ: 𝓕 χ y = ∫ u, f (u - y) * 𝓕 ψ u
    have hFχ : ∀ y : ℝ, 𝓕 χ y = ∫ u : ℝ, f (u - y) * 𝓕 ψ u := by
      intro y
      have h1 : 𝓕 χ y = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * (𝓕 f ξ * ψ ξ) := by
        rw [fourier_eq_integral_cexp]; congr 1; ext ξ; rw [hmul_eq]
      rw [h1]
      have hFub_int : Integrable (fun p : ℝ × ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (y : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) * f p.2) * ψ p.1)
          (volume.prod volume) := by
        refine Integrable.mono' (hψ_int.norm.mul_prod hf_int.norm) ?_ (Eventually.of_forall fun p => ?_)
        · have hc1 : Continuous (fun p : ℝ × ℝ => Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (y : ℂ))) :=
            Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
          have hc2 : Continuous (fun p : ℝ × ℝ => Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) :=
            Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
                (Complex.continuous_ofReal.comp continuous_fst))
          exact (hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd)).mul
            (hψ_int.aestronglyMeasurable.comp_fst)
        · rw [norm_mul, norm_mul, norm_mul]
          have ha1 : -2 * Real.pi * Complex.I * (p.1 : ℂ) * (y : ℂ) =
              ((-2 * Real.pi * p.1 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have ha2 : -2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
              ((-2 * Real.pi * p.2 * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha1, ha2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, mul_comm]
      have h2 : (∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * (𝓕 f ξ * ψ ξ)) =
          ∫ x : ℝ, f x * 𝓕 ψ (x + y) := by
        calc _ = ∫ ξ : ℝ, ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
                  (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * f x) * ψ ξ := by
                congr 1; ext ξ
                rw [fourier_eq_integral_cexp, ← integral_mul_const, ← integral_const_mul]
                congr 1; ext x; ring
          _ = ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
                  (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * f x) * ψ ξ :=
                integral_integral_swap hFub_int
          _ = ∫ x : ℝ, f x * 𝓕 ψ (x + y) := by
                congr 1; ext x
                rw [fourier_eq_integral_cexp, ← integral_const_mul]
                congr 1; ext ξ
                calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
                      (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * f x) * ψ ξ
                    = f x * ((Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
                        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) * ψ ξ) := by ring
                  _ = f x * (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x + y : ℝ) : ℂ)) * ψ ξ) := by
                        rw [← Complex.exp_add]; congr 3; push_cast; ring
      rw [h2, ← MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun x : ℝ => f x * 𝓕 ψ (x + y)) y]
      congr 1; ext u; simp
    -- Tonelli over (y : Λ, u : ℝ)
    rcases hBD with ⟨M, hM⟩
    have : Countable Λ := (BoundedDensity1D.countable ⟨M, hM⟩).to_subtype
    set Cψ : ℝ := 2 * (∫ ξ : ℝ, ‖ψ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 ψ ξ‖)
    have hCψ_nn : 0 ≤ Cψ := by
      have h1 : 0 ≤ ∫ ξ : ℝ, ‖ψ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
      have h2 : 0 ≤ ∫ ξ : ℝ, ‖iteratedDeriv 2 ψ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
      dsimp [Cψ]; positivity
    set S₂ : ℝ := ∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2
    set Bψ : ℝ := (M : ℝ) * (4 * Cψ) * S₂
    have hψ_sum_bound : ∀ x : ℝ, (∑' y : Λ, ‖𝓕 ψ (x + (y : ℝ))‖ₑ) ≤ ENNReal.ofReal Bψ := by
      intro x
      have hdec : ∀ t : ℝ, ‖𝓕 ψ (-t)‖ ≤ Cψ / (1 + |t|) ^ 2 := fun t => by
        simpa [abs_neg] using norm_fourierIntegral_le_inv_sq hψ_smooth hψ_supp (-t)
      have hmain := BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
        (g := fun t => ‖𝓕 ψ (-t)‖) (fun _ => norm_nonneg _) hCψ_nn hdec (-x)
      have hfun : (fun y : Λ => ‖𝓕 ψ (-(-x - (y : ℝ)))‖) = fun y : Λ => ‖𝓕 ψ (x + (y : ℝ))‖ := by
        ext y
        have hneg : -(-x - (y : ℝ)) = x + (y : ℝ) := by ring
        rw [hneg]
      rw [hfun] at hmain
      have heq_enn : (∑' y : Λ, ‖𝓕 ψ (x + (y : ℝ))‖ₑ) = ENNReal.ofReal (∑' y : Λ, ‖𝓕 ψ (x + (y : ℝ))‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hmain.1]
        congr 1; ext y; exact (ofReal_norm _).symm
      rw [heq_enn]
      exact ENNReal.ofReal_le_ofReal hmain.2
    have hFψ_cont : Continuous (𝓕 ψ) := by
      have hmem1 : MemLp ψ 1 volume := (memLp_one_iff_integrable).mpr hψ_int
      have heq : 𝓕 ψ = (Real.Lp.fourierTransform hmem1.toLp : ℝ → ℂ) := by
        ext x; exact (congrFun (Real.fourierTransform_toLp hmem1) x).symm
      rw [heq]; exact (Real.Lp.fourierTransform hmem1.toLp).continuous
    have htonelli : (∑' y : Λ, ∫⁻ u : ℝ, ‖f (u - (y : ℝ)) * 𝓕 ψ u‖ₑ) ≠ ⊤ := by
      have hshift : ∀ y : Λ, (∫⁻ u : ℝ, ‖f (u - (y : ℝ)) * 𝓕 ψ u‖ₑ) =
          ∫⁻ x : ℝ, ‖f x‖ₑ * ‖𝓕 ψ (x + (y : ℝ))‖ₑ := by
        intro y
        rw [← lintegral_add_right_eq_self (μ := volume) (fun u : ℝ => ‖f (u - (y : ℝ)) * 𝓕 ψ u‖ₑ) (y : ℝ)]
        congr 1; ext x; simp [enorm_mul]
      simp_rw [hshift]
      rw [← lintegral_tsum (f := fun (y : Λ) (x : ℝ) => ‖f x‖ₑ * ‖𝓕 ψ (x + (y : ℝ))‖ₑ) (fun y : Λ =>
        hf_int.aestronglyMeasurable.enorm.mul
          (hFψ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.enorm)]
      have hle : (∫⁻ x : ℝ, ∑' y : Λ, ‖f x‖ₑ * ‖𝓕 ψ (x + (y : ℝ))‖ₑ) ≤
          ENNReal.ofReal Bψ * ∫⁻ x : ℝ, ‖f x‖ₑ := by
        rw [← lintegral_const_mul'' _ hf_int.aestronglyMeasurable.enorm]
        refine lintegral_mono (fun x => ?_)
        rw [ENNReal.tsum_mul_left, mul_comm]
        gcongr
        exact hψ_sum_bound x
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_int.2.ne) hle
    have hFub := integral_tsum (f := fun (y : Λ) (u : ℝ) => f (u - (y : ℝ)) * 𝓕 ψ u) (fun y : Λ =>
      (hf_int.comp_sub_right (y : ℝ)).aestronglyMeasurable.mul hFψ_cont.aestronglyMeasurable) htonelli
    unfold deltaHatEval1D
    simp_rw [hFχ]
    rw [← hFub]
    have hae_zero : (fun u : ℝ => ∑' y : Λ, f (u - (y : ℝ)) * 𝓕 ψ u) =ᵐ[volume] 0 := by
      filter_upwards [hTile] with u hu
      rw [tsum_mul_right, hu.2, zero_mul]
      rfl
    rw [integral_congr_ae hae_zero]
    simp
  obtain ⟨c₀, hc₀_pos, hDirac, hUnif, hDisc, hTheta⟩ :=
    lem_3_1_isolated_origin_proof Λ hNe hBD η hη hIso
  exact ⟨η, c₀, hη, hc₀_pos, hDirac, hUnif, hDisc, hTheta⟩

end KLLevelZero.Lane2
end