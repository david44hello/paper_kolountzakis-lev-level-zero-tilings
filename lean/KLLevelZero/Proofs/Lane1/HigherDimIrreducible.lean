/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import KLLevelZero.Defs.HigherDim
public import KLLevelZero.Proofs.Lane1.FrameWirtingerInverse
public import KLLevelZero.Proofs.Lane1.ContractionAndThm1

/-!
# Higher-Dimensional Zero-Parallelogram Irreducible Level-Zero Tilings (Theorem 4 Part 2)

100%-unconditional formalization of the four-step construction in Section 4.2:
1. Tensor-product Wirtinger–Bernstein frame on `Ω = [-b₁, b₁] × [-1/4, 1/4]^{d-1}` restricted to
   `H_Q = L²_Herm(axisSlab d a₁ b₁)`, yielding bounded adjoint `A_d^*` and right inverse `R_d` via
   `neumann_right_inverse_of_frame`;
2. Inductive Sidon seed `β₂ ∈ ℓ²(ℤ^d; ℝ)` in coordinate 2;
3. Coordinate-1 Banach `1/2`-contraction for `α ∈ ℓ²(ℤ^d; ℝ)` solving `L_d(α) + G_β + Q_d(α; β) = 0`;
4. Distributional Fourier vanishing `δ̂_Λ = 0` on `axisSlab d a₁ b₁`, everywhere Schwartz tiling
   with global centered tail decay, and zero-parallelogram / non-affine-product / trivial translation
   symmetry / hyperplane-subsingleton geometry.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set
open scoped FourierTransform SchwartzMap

/-! ### Part 1: Complexified 1D Wirtinger–Bernstein Frame on `[-b, b]` -/

private lemma measurePreserving_neg_Icc (b : ℝ) :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Icc (-b) b))
      (volume.restrict (Icc (-b) b)) := by
  have hPre : Neg.neg ⁻¹' (Icc (-b) b) = Icc (-b) b := by
    ext ξ; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Icc (-b) b) measurableSet_Icc
  rwa [hPre] at h1

private lemma sampleCoord_im_eq_zero_of_herm_Icc {b : ℝ} (lam : ℤ → ℝ)
    {g : Lp ℂ 2 (volume.restrict (Icc (-b) b))}
    (hg : g ∈ HermL2 (Icc (-b) b)) (n : ℤ) :
    (sampleCoord (Icc (-b) b) lam g n).im = 0 := by
  have hConj : starRingEnd ℂ (sampleCoord (Icc (-b) b) lam g n) = sampleCoord (Icc (-b) b) lam g n := by
    unfold sampleCoord
    rw [← integral_conj]
    have hMP := measurePreserving_neg_Icc b
    have hNeg := hMP.integral_comp' (g := fun ξ : ℝ =>
      (g : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)))
    rw [← hNeg]
    refine integral_congr_ae ?_
    filter_upwards [hg] with ξ hξ
    simp only [MeasurableEquiv.neg_apply, map_mul, ← Complex.exp_conj]
    rw [hξ]
    congr 2
    simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have := congrArg Complex.im hConj
  simp only [Complex.conj_im] at this
  linarith

/-- Complexified 1D Wirtinger–Bernstein frame on `Icc (-b) b`: holds for ALL complex-valued
`g ∈ Lp ℂ 2 (volume.restrict (Icc (-b) b))` without any Hermiticity hypothesis. -/
theorem frame_1d_complex_Icc
    (b Dmin Dmax : ℝ) (lam : ℤ → ℝ)
    (hb0 : 0 < b) (hDmin : 0 < Dmin) (hDD : Dmin ≤ Dmax) (hbD : b < Dmin / 2)
    (hGaps : ∀ n : ℤ, 1 / Dmax ≤ lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ 1 / Dmin)
    (g : Lp ℂ 2 (volume.restrict (Icc (-b) b))) :
    Summable (fun n : ℤ => ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ∧
    Dmin * (1 - 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 ≤
      (∑' n : ℤ, ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ∧
    (∑' n : ℤ, ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ≤
      Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 := by
  let J := Icc (-b) b
  have hMP := measurePreserving_neg_Icc b
  have hFinJ : volume J < ⊤ := measure_Icc_lt_top
  -- Hermitian decomposition g = g₊ + I • g₋ on L²(Icc (-b) b)
  have hFlipMem : MemLp (fun ξ : ℝ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))) 2 (volume.restrict J) := by
    have hComp : MemLp ((g : ℝ → ℂ) ∘ (MeasurableEquiv.neg ℝ)) 2 (volume.restrict J) :=
      (Lp.memLp g).comp_measurePreserving hMP
    exact hComp.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hComp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by simp)
  let gFlip : Lp ℂ 2 (volume.restrict J) := hFlipMem.toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)))
  let gP : Lp ℂ 2 (volume.restrict J) := (1 / 2 : ℂ) • (g + gFlip)
  let gM : Lp ℂ 2 (volume.restrict J) := (-Complex.I / 2 : ℂ) • (g - gFlip)
  have hgP_ae : ∀ᵐ ξ ∂(volume.restrict J),
      (gP : ℝ → ℂ) ξ = (1 / 2 : ℂ) * ((g : ℝ → ℂ) ξ + starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (g + gFlip), Lp.coeFn_add g gFlip, hFlipMem.coeFn_toLp]
      with ξ h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3]
  have hgM_ae : ∀ᵐ ξ ∂(volume.restrict J),
      (gM : ℝ → ℂ) ξ = (-Complex.I / 2 : ℂ) * ((g : ℝ → ℂ) ξ - starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))) := by
    filter_upwards [Lp.coeFn_smul (-Complex.I / 2 : ℂ) (g - gFlip), Lp.coeFn_sub g gFlip, hFlipMem.coeFn_toLp]
      with ξ h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3]
  have hgP_herm : gP ∈ HermL2 J := by
    filter_upwards [hgP_ae, hMP.quasiMeasurePreserving.ae hgP_ae] with ξ h1 h2
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, neg_neg, map_mul, map_add, starRingEnd_self_apply]
    simp only [map_div₀, map_one, map_ofNat]
    ring
  have hgM_herm : gM ∈ HermL2 J := by
    filter_upwards [hgM_ae, hMP.quasiMeasurePreserving.ae hgM_ae] with ξ h1 h2
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, neg_neg, map_mul, map_sub, starRingEnd_self_apply]
    simp only [map_div₀, map_neg, map_ofNat, Complex.conj_I]
    ring
  have hgDecomp : ∀ᵐ ξ ∂(volume.restrict J),
      (g : ℝ → ℂ) ξ = (gP : ℝ → ℂ) ξ + Complex.I * (gM : ℝ → ℂ) ξ := by
    filter_upwards [hgP_ae, hgM_ae] with ξ hP hM
    rw [hP, hM]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [← mul_assoc, hI]; ring
  -- Norm Pythagorean identity: ‖g‖² = ‖gP‖² + ‖gM‖² via parallelogram law + negation invariance
  have hNormEq : ‖g‖ ^ 2 = ‖gP‖ ^ 2 + ‖gM‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral g, lp_norm_sq_eq_integral gP, lp_norm_sq_eq_integral gM]
    have hIntG : Integrable (fun ξ : ℝ => ‖(g : ℝ → ℂ) ξ‖ ^ 2) (volume.restrict J) :=
      (Lp.memLp g).norm.integrable_sq
    have hIntP : Integrable (fun ξ : ℝ => ‖(gP : ℝ → ℂ) ξ‖ ^ 2) (volume.restrict J) :=
      (Lp.memLp gP).norm.integrable_sq
    have hIntM : Integrable (fun ξ : ℝ => ‖(gM : ℝ → ℂ) ξ‖ ^ 2) (volume.restrict J) :=
      (Lp.memLp gM).norm.integrable_sq
    have hIntNeg : (∫ ξ in J, ‖(g : ℝ → ℂ) (-ξ)‖ ^ 2) = ∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ ^ 2 :=
      hMP.integral_comp' (g := fun ξ : ℝ => ‖(g : ℝ → ℂ) ξ‖ ^ 2)
    have hPar : ∀ᵐ ξ ∂(volume.restrict J),
        ‖(gP : ℝ → ℂ) ξ‖ ^ 2 + ‖(gM : ℝ → ℂ) ξ‖ ^ 2 =
          (‖(g : ℝ → ℂ) ξ‖ ^ 2 + ‖(g : ℝ → ℂ) (-ξ)‖ ^ 2) / 2 := by
      filter_upwards [hgP_ae, hgM_ae] with ξ hP hM
      rw [hP, hM]
      set z := (g : ℝ → ℂ) ξ
      set w := starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))
      have hw : ‖w‖ = ‖(g : ℝ → ℂ) (-ξ)‖ := Complex.norm_conj _
      have h1 : ‖(1 / 2 : ℂ) * (z + w)‖ ^ 2 = ‖z + w‖ ^ 2 / 4 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; ring
      have h2 : ‖(-Complex.I / 2 : ℂ) * (z - w)‖ ^ 2 = ‖z - w‖ ^ 2 / 4 := by
        rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]; ring
      have h3 := parallelogram_law_with_norm (𝕜 := ℂ) z w
      rw [h1, h2, ← hw]
      linarith
    have hIntGneg : Integrable (fun ξ : ℝ => ‖(g : ℝ → ℂ) (-ξ)‖ ^ 2) (volume.restrict J) :=
      ((Lp.memLp g).comp_measurePreserving hMP).norm.integrable_sq
    have hSumInt : (∫ ξ in J, ‖(gP : ℝ → ℂ) ξ‖ ^ 2) + (∫ ξ in J, ‖(gM : ℝ → ℂ) ξ‖ ^ 2) =
        ∫ ξ in J, (‖(g : ℝ → ℂ) ξ‖ ^ 2 + ‖(g : ℝ → ℂ) (-ξ)‖ ^ 2) / 2 := by
      rw [← integral_add hIntP hIntM]
      exact integral_congr_ae hPar
    rw [hSumInt, integral_div, integral_add hIntG hIntGneg, hIntNeg]
    ring
  -- Sample Pythagorean identity: ‖sampleCoord g n‖² = ‖sampleCoord gP n‖² + ‖sampleCoord gM n‖²
  have hSampleSq : ∀ n : ℤ,
      ‖sampleCoord J lam g n‖ ^ 2 =
        ‖sampleCoord J lam gP n‖ ^ 2 + ‖sampleCoord J lam gM n‖ ^ 2 := by
    intro n
    have hLin : sampleCoord J lam g n =
        sampleCoord J lam gP n + Complex.I * sampleCoord J lam gM n := by
      unfold sampleCoord
      have hInt : ∀ h : Lp ℂ 2 (volume.restrict J),
          Integrable (fun ξ : ℝ => (h : ℝ → ℂ) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) (volume.restrict J) := fun h => by
        refine ((Lp.memLp h).integrable one_le_two).norm.mono'
          ((Lp.aestronglyMeasurable h).mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [norm_mul]
        have hE : ‖Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))‖ = 1 := by
          have hEq : 2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ) =
              (((2 * Real.pi * lam n * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE, mul_one]
      rw [← integral_const_mul, ← integral_add (hInt gP) ((hInt gM).const_mul Complex.I)]
      refine integral_congr_ae ?_
      filter_upwards [hgDecomp] with ξ hξ
      rw [hξ]; ring
    rw [hLin]
    have hImP := sampleCoord_im_eq_zero_of_herm_Icc lam hgP_herm n
    have hImM := sampleCoord_im_eq_zero_of_herm_Icc lam hgM_herm n
    set u := sampleCoord J lam gP n
    set v := sampleCoord J lam gM n
    have hu : u = (u.re : ℂ) := Complex.ext rfl (by simp [hImP])
    have hv : v = (v.re : ℂ) := Complex.ext rfl (by simp [hImM])
    rw [hu, hv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  -- Apply lem_2_3_part2 to gP and gM and combine
  obtain ⟨hSP, hLoP, hHiP⟩ := lem_2_3_part2 Dmin Dmax b lam hDmin hDD hb0 hbD hGaps gP hgP_herm
  obtain ⟨hSM, hLoM, hHiM⟩ := lem_2_3_part2 Dmin Dmax b lam hDmin hDD hb0 hbD hGaps gM hgM_herm
  refine ⟨(hSP.add hSM).congr (fun n => (hSampleSq n).symm), ?_, ?_⟩
  · rw [tsum_congr hSampleSq, hSP.tsum_add hSM, hNormEq]; linarith
  · rw [tsum_congr hSampleSq, hSP.tsum_add hSM, hNormEq]; linarith

/-! ### Part 2: Tensor-Product `d`-Dimensional Wirtinger–Bernstein Frame & Right Inverse `R_d` -/

/-- `d`-dimensional product measure on `∏ i, [-b i, b i]`. -/
noncomputable def boxMeasure (d : ℕ) (b : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i : Fin d => volume.restrict (Icc (-b i) (b i)))

private instance boxMeasure_isFiniteMeasure (d : ℕ) (b : Fin d → ℝ) :
    IsFiniteMeasure (boxMeasure d b) := by
  have : ∀ i : Fin d, IsFiniteMeasure (volume.restrict (Icc (-b i) (b i))) := fun i =>
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  unfold boxMeasure
  infer_instance

/-- Sampling coordinate on the `d`-dimensional product box `∏ i, [-b i, b i]`. -/
noncomputable def sampleCoordPi (d : ℕ) (b : Fin d → ℝ) (lam : Fin d → ℤ → ℝ)
    (f : (Fin d → ℝ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  ∫ ξ, f ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, lam i (n i) * ξ i : ℝ) : ℂ))
    ∂(boxMeasure d b)

/-- Tensor-product `d`-dimensional Wirtinger–Bernstein frame on `∏ i, [-b i, b i]`. -/
theorem frame_pi_box :
    ∀ (d : ℕ) (b Dmin Dmax : Fin d → ℝ) (lam : Fin d → ℤ → ℝ),
      (∀ i, 0 < b i) → (∀ i, 0 < Dmin i) → (∀ i, Dmin i ≤ Dmax i) →
      (∀ i, b i < Dmin i / 2) →
      (∀ i (k : ℤ), 1 / Dmax i ≤ lam i (k + 1) - lam i k ∧ lam i (k + 1) - lam i k ≤ 1 / Dmin i) →
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f 2 (boxMeasure d b) →
      Summable (fun n : Fin d → ℤ => ‖sampleCoordPi d b lam f n‖ ^ 2) ∧
      (∏ i : Fin d, Dmin i * (1 - 2 * b i / Dmin i) ^ 2) *
          (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure d b)) ≤
        (∑' n : Fin d → ℤ, ‖sampleCoordPi d b lam f n‖ ^ 2) ∧
      (∑' n : Fin d → ℤ, ‖sampleCoordPi d b lam f n‖ ^ 2) ≤
        (∏ i : Fin d, Dmax i * (1 + 2 * b i / Dmin i) ^ 2) *
          (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure d b)) := by
  intro d
  induction d with
  | zero =>
    intro b Dmin Dmax lam _ _ _ _ _ f _
    have hMeasUniv : boxMeasure 0 b Set.univ = 1 := by
      unfold boxMeasure
      have hEq : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
        ext x; simp
      rw [hEq, Measure.pi_pi]
      simp
    have hIntEq : ∀ g : (Fin 0 → ℝ) → ℂ, ∫ ξ, g ξ ∂(boxMeasure 0 b) = g default := by
      intro g
      have hConst : g = fun _ => g default := by ext x; congr 1; exact Subsingleton.elim _ _
      rw [hConst, integral_const, Measure.real_def, hMeasUniv, ENNReal.toReal_one, one_smul]
    have hIntEqR : ∀ g : (Fin 0 → ℝ) → ℝ, ∫ ξ, g ξ ∂(boxMeasure 0 b) = g default := by
      intro g
      have hConst : g = fun _ => g default := by ext x; congr 1; exact Subsingleton.elim _ _
      rw [hConst, integral_const, Measure.real_def, hMeasUniv, ENNReal.toReal_one, one_smul]
    have hSample : ∀ n : Fin 0 → ℤ, ‖sampleCoordPi 0 b lam f n‖ ^ 2 = ‖f default‖ ^ 2 := by
      intro n
      unfold sampleCoordPi
      rw [hIntEq]
      simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hSample, hIntEqR]
    have hTsum0 : (∑' _ : Fin 0 → ℤ, ‖f default‖ ^ 2) = ‖f default‖ ^ 2 := by
      rw [tsum_fintype, Fintype.sum_unique]
    rw [hTsum0]
    exact ⟨(hasSum_fintype _).summable, le_rfl, le_rfl⟩
  | succ m ih =>
    intro b Dmin Dmax lam hb hDmin hDD hbD hGaps f hfMem
    set μ₀ : Measure ℝ := volume.restrict (Icc (-b 0) (b 0))
    set μ' : Measure (Fin m → ℝ) := boxMeasure m (b ∘ Fin.succ)
    have : IsFiniteMeasure μ₀ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hMP : MeasurePreserving e (boxMeasure (m + 1) b) (μ₀.prod μ') :=
      measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) => volume.restrict (Icc (-b i) (b i))) 0
    let F : ℝ × (Fin m → ℝ) → ℂ := fun p => f (e.symm p)
    have hFMem : MemLp F 2 (μ₀.prod μ') := hfMem.comp_measurePreserving hMP.symm
    have hFNormSqInt : Integrable (fun p : ℝ × (Fin m → ℝ) => ‖F p‖ ^ 2) (μ₀.prod μ') :=
      hFMem.norm.integrable_sq
    have hFInt : Integrable F (μ₀.prod μ') := hFMem.integrable one_le_two
    have hFNormEq : (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) =
        ∫ ξ', (∫ ξ₀, ‖F (ξ₀, ξ')‖ ^ 2 ∂μ₀) ∂μ' := by
      have h1 : (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) = ∫ p, ‖F p‖ ^ 2 ∂(μ₀.prod μ') :=
        (hMP.symm.integral_comp' (g := fun ξ => ‖f ξ‖ ^ 2)).symm
      rw [h1, integral_prod_symm _ hFNormSqInt]
    -- Define 1D slice Fourier sample H k ξ' = ∫ ξ₀, F (ξ₀, ξ') * exp(2πi lam 0 k ξ₀) ∂μ₀
    let H : ℤ → (Fin m → ℝ) → ℂ := fun k ξ' =>
      ∫ ξ₀, F (ξ₀, ξ') * Complex.exp (2 * Real.pi * Complex.I * (lam 0 k : ℂ) * (ξ₀ : ℂ)) ∂μ₀
    have hH_ae_meas : ∀ k : ℤ, AEStronglyMeasurable (H k) μ' := by
      intro k
      have hProd : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) =>
          F p * Complex.exp (2 * Real.pi * Complex.I * (lam 0 k : ℂ) * (p.1 : ℂ))) (μ₀.prod μ') :=
        hFMem.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
      exact (hProd.prod_swap).integral_prod_right'
    -- Fubini: sampleCoordPi (m + 1) f n = sampleCoordPi m (H (n 0)) (n ∘ Fin.succ)
    have hFubini : ∀ n : Fin (m + 1) → ℤ,
        sampleCoordPi (m + 1) b lam f n =
          sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H (n 0)) (n ∘ Fin.succ) := by
      intro n
      unfold sampleCoordPi
      have h1 : (∫ ξ,
            f ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (m + 1), lam i (n i) * ξ i : ℝ) : ℂ))
            ∂(boxMeasure (m + 1) b)) =
          ∫ p,
            F p * Complex.exp (2 * Real.pi * Complex.I * ((lam 0 (n 0) * p.1 +
              ∑ j : Fin m, lam j.succ (n j.succ) * p.2 j : ℝ) : ℂ))
            ∂(μ₀.prod μ') := by
        rw [← hMP.symm.integral_comp' (g := fun ξ =>
          f ξ * Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (m + 1), lam i (n i) * ξ i : ℝ) : ℂ)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.comp_apply, F]
        congr 3
        rw [Fin.sum_univ_succ]
        have h0 : e.symm p 0 = p.1 := by
          simp [e, MeasurableEquiv.piFinSuccAbove]
        have hs : ∀ j : Fin m, e.symm p j.succ = p.2 j := fun j => by
          simp [e, MeasurableEquiv.piFinSuccAbove]
        simp_rw [h0, hs]
      rw [h1]
      have hIntProd : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          F p * Complex.exp (2 * Real.pi * Complex.I * ((lam 0 (n 0) * p.1 +
            ∑ j : Fin m, lam j.succ (n j.succ) * p.2 j : ℝ) : ℂ))) (μ₀.prod μ') := by
        refine hFInt.norm.mono'
          (hFMem.aestronglyMeasurable.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_fst).add
                (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_snd)))))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul]
        have hE : ‖Complex.exp (2 * Real.pi * Complex.I * ((lam 0 (n 0) * p.1 +
            ∑ j : Fin m, lam j.succ (n j.succ) * p.2 j : ℝ) : ℂ))‖ = 1 := by
          have hEq : 2 * Real.pi * Complex.I * ((lam 0 (n 0) * p.1 +
              ∑ j : Fin m, lam j.succ (n j.succ) * p.2 j : ℝ) : ℂ) =
              (((2 * Real.pi * (lam 0 (n 0) * p.1 +
                ∑ j : Fin m, lam j.succ (n j.succ) * p.2 j) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE, mul_one]
      rw [integral_prod_symm _ hIntProd]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' => ?_)
      dsimp only [H, Function.comp_apply]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ₀ => ?_)
      dsimp only
      rw [mul_assoc (F (ξ₀, ξ')), ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Apply 1D frame_1d_complex_Icc to a.e. slice ξ₀ ↦ F (ξ₀, ξ')
    set c₀ := Dmin 0 * (1 - 2 * b 0 / Dmin 0) ^ 2
    set C₀ := Dmax 0 * (1 + 2 * b 0 / Dmin 0) ^ 2
    have hc₀ : 0 ≤ c₀ := by
      have h0 := hDmin 0; dsimp only [c₀]; exact mul_nonneg h0.le (sq_nonneg _)
    have hC₀ : 0 ≤ C₀ := by
      have h0 := lt_of_lt_of_le (hDmin 0) (hDD 0); dsimp only [C₀]; exact mul_nonneg h0.le (sq_nonneg _)
    have hSliceMem : ∀ᵐ ξ' ∂μ', MemLp (fun ξ₀ => F (ξ₀, ξ')) 2 μ₀ := by
      filter_upwards [hFNormSqInt.prod_left_ae, hFInt.prod_left_ae] with ξ' hIntSq hInt1
      exact (memLp_two_iff_integrable_sq_norm hInt1.aestronglyMeasurable).mpr hIntSq
    have hSliceBounds : ∀ᵐ ξ' ∂μ',
        c₀ * (∫ ξ₀, ‖F (ξ₀, ξ')‖ ^ 2 ∂μ₀) ≤ (∑' k : ℤ, ‖H k ξ'‖ ^ 2) ∧
        (∑' k : ℤ, ‖H k ξ'‖ ^ 2) ≤ C₀ * (∫ ξ₀, ‖F (ξ₀, ξ')‖ ^ 2 ∂μ₀) ∧
        Summable (fun k : ℤ => ‖H k ξ'‖ ^ 2) := by
      filter_upwards [hSliceMem] with ξ' hMem
      have hFr := frame_1d_complex_Icc (b 0) (Dmin 0) (Dmax 0) (lam 0)
        (hb 0) (hDmin 0) (hDD 0) (hbD 0) (hGaps 0) (hMem.toLp (fun ξ₀ => F (ξ₀, ξ')))
      have hEqCoord : ∀ k : ℤ, sampleCoord (Icc (-b 0) (b 0)) (lam 0) (hMem.toLp (fun ξ₀ => F (ξ₀, ξ'))) k =
          H k ξ' := fun k => by
        unfold sampleCoord; dsimp only [H, μ₀]
        refine integral_congr_ae ?_
        filter_upwards [hMem.coeFn_toLp] with ξ₀ hξ₀; rw [hξ₀]
      simp_rw [hEqCoord] at hFr
      rw [memLp_toLp_norm_sq_eq_integral hMem] at hFr
      exact ⟨hFr.2.1, hFr.2.2, hFr.1⟩
    -- Integrate slice bounds over ξ' ∂μ' via Tonelli (lintegral_tsum)
    have hTonelli : (∫⁻ ξ', (∑' k : ℤ, ENNReal.ofReal (‖H k ξ'‖ ^ 2)) ∂μ') =
        ∑' k : ℤ, ∫⁻ ξ', ENNReal.ofReal (‖H k ξ'‖ ^ 2) ∂μ' :=
      lintegral_tsum fun k => ((hH_ae_meas k).norm.pow 2).aemeasurable.ennreal_ofReal
    have hSliceLIntEq : ∀ᵐ ξ' ∂μ',
        (∑' k : ℤ, ENNReal.ofReal (‖H k ξ'‖ ^ 2)) = ENNReal.ofReal (∑' k : ℤ, ‖H k ξ'‖ ^ 2) := by
      filter_upwards [hSliceBounds] with ξ' hB
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hB.2.2).symm
    have hLIntLo : ENNReal.ofReal (c₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) ≤
        ∑' k : ℤ, ∫⁻ ξ', ENNReal.ofReal (‖H k ξ'‖ ^ 2) ∂μ' := by
      rw [← hTonelli, lintegral_congr_ae hSliceLIntEq, hFNormEq, ← integral_const_mul]
      rw [ofReal_integral_eq_lintegral_ofReal (hFNormSqInt.integral_prod_right.const_mul c₀)
        (Filter.Eventually.of_forall fun ξ' => mul_nonneg hc₀ (integral_nonneg fun _ => sq_nonneg _))]
      refine lintegral_mono_ae ?_
      filter_upwards [hSliceBounds] with ξ' hB
      exact ENNReal.ofReal_le_ofReal hB.1
    have hLIntHi : (∑' k : ℤ, ∫⁻ ξ', ENNReal.ofReal (‖H k ξ'‖ ^ 2) ∂μ') ≤
        ENNReal.ofReal (C₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := by
      rw [← hTonelli, lintegral_congr_ae hSliceLIntEq, hFNormEq, ← integral_const_mul]
      rw [ofReal_integral_eq_lintegral_ofReal (hFNormSqInt.integral_prod_right.const_mul C₀)
        (Filter.Eventually.of_forall fun ξ' => mul_nonneg hC₀ (integral_nonneg fun _ => sq_nonneg _))]
      refine lintegral_mono_ae ?_
      filter_upwards [hSliceBounds] with ξ' hB
      exact ENNReal.ofReal_le_ofReal hB.2.1
    -- Every H k is MemLp 2 μ' and ∑' k, ∫ ‖H k‖² is sandwiched between c₀ ‖f‖² and C₀ ‖f‖²
    have hHMem : ∀ k : ℤ, MemLp (H k) 2 μ' := by
      intro k
      refine (memLp_two_iff_integrable_sq_norm (hH_ae_meas k)).mpr ?_
      refine ⟨((hH_ae_meas k).norm.pow 2), ?_⟩
      rw [HasFiniteIntegral]
      have hLe : (∫⁻ ξ', ‖‖H k ξ'‖ ^ 2‖ₑ ∂μ') ≤ ∑' j : ℤ, ∫⁻ ξ', ENNReal.ofReal (‖H j ξ'‖ ^ 2) ∂μ' := by
        have hEq : (∫⁻ ξ', ‖‖H k ξ'‖ ^ 2‖ₑ ∂μ') = ∫⁻ ξ', ENNReal.ofReal (‖H k ξ'‖ ^ 2) ∂μ' := by
          refine lintegral_congr fun ξ' => ?_
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
        rw [hEq]
        exact ENNReal.le_tsum (f := fun j : ℤ => ∫⁻ ξ', ENNReal.ofReal (‖H j ξ'‖ ^ 2) ∂μ') k
      exact lt_of_le_of_lt (le_trans hLe hLIntHi) ENNReal.ofReal_lt_top
    have hHLIntToReal : ∀ k : ℤ,
        (∫⁻ ξ', ENNReal.ofReal (‖H k ξ'‖ ^ 2) ∂μ') = ENNReal.ofReal (∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') := fun k =>
      (ofReal_integral_eq_lintegral_ofReal (hHMem k).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [hHLIntToReal] at hLIntLo hLIntHi
    have hHSum : Summable (fun k : ℤ => ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') := by
      refine summable_of_sum_le (c := C₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b))
        (fun _ => integral_nonneg fun _ => sq_nonneg _) fun s => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ s, ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') ≤
          ENNReal.ofReal (C₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
        exact le_trans (ENNReal.sum_le_tsum s) hLIntHi
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (integral_nonneg fun _ => sq_nonneg _))).mp h1
    have hHLo : c₀ * (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) ≤
        ∑' k : ℤ, ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ' := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hHSum] at hLIntLo
      exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).mp hLIntLo
    have hHHi : (∑' k : ℤ, ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') ≤
        C₀ * (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hHSum] at hLIntHi
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (integral_nonneg fun _ => sq_nonneg _))).mp hLIntHi
    -- Apply induction hypothesis to every H k
    set c' := ∏ j : Fin m, Dmin j.succ * (1 - 2 * b j.succ / Dmin j.succ) ^ 2
    set C' := ∏ j : Fin m, Dmax j.succ * (1 + 2 * b j.succ / Dmin j.succ) ^ 2
    have hc' : 0 ≤ c' := Finset.prod_nonneg fun j _ =>
      mul_nonneg (hDmin j.succ).le (sq_nonneg _)
    have hC' : 0 ≤ C' := Finset.prod_nonneg fun j _ =>
      mul_nonneg (lt_of_lt_of_le (hDmin j.succ) (hDD j.succ)).le (sq_nonneg _)
    have hIH : ∀ k : ℤ,
        Summable (fun n' : Fin m → ℤ => ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2) ∧
        c' * (∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') ≤
          (∑' n' : Fin m → ℤ, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2) ∧
        (∑' n' : Fin m → ℤ, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2) ≤
          C' * (∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ') := fun k =>
      ih (b ∘ Fin.succ) (Dmin ∘ Fin.succ) (Dmax ∘ Fin.succ) (lam ∘ Fin.succ)
        (fun j => hb j.succ) (fun j => hDmin j.succ) (fun j => hDD j.succ)
        (fun j => hbD j.succ) (fun j => hGaps j.succ) (H k) (hHMem k)
    -- Reindex Fin (m + 1) → ℤ ≃ ℤ × (Fin m → ℤ)
    let eZ : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) :=
      { toFun := fun n => (n 0, fun j => n j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun n => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hSumOuter : Summable (fun k : ℤ =>
        ∑' n' : Fin m → ℤ, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
        (fun k => (hIH k).2.2) (hHSum.mul_left C')
    have hSumProd : Summable (fun p : ℤ × (Fin m → ℤ) =>
        ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H p.1) p.2‖ ^ 2) := by
      refine summable_of_sum_le (c := ∑' k : ℤ,
          ∑' n' : Fin m → ℤ, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2)
        (fun _ => sq_nonneg _) fun s => ?_
      let K := s.image Prod.fst
      calc ∑ p ∈ s, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H p.1) p.2‖ ^ 2
          = ∑ k ∈ K, ∑ p ∈ s.filter (fun p => p.1 = k),
              ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H p.1) p.2‖ ^ 2 :=
            (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
        _ ≤ ∑ k ∈ K, ∑' n' : Fin m → ℤ,
              ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            let sK := (s.filter (fun p => p.1 = k)).image Prod.snd
            have hEqK : (∑ p ∈ s.filter (fun p => p.1 = k),
                  ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H p.1) p.2‖ ^ 2) =
                ∑ n' ∈ sK, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2 := by
              refine (Finset.sum_bij (fun p _ => p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
                (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext (by
                  simp only [Finset.mem_filter] at hp₁ hp₂; rw [hp₁.2, hp₂.2]) heq)
                (fun n' hn' => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn'; exact ⟨p, hp, rfl⟩)
                (fun p hp => by simp only [Finset.mem_filter] at hp; rw [hp.2]))
            rw [hEqK]
            exact (hIH k).1.sum_le_tsum sK fun _ _ => sq_nonneg _
        _ ≤ ∑' k : ℤ, ∑' n' : Fin m → ℤ,
              ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2 :=
            hSumOuter.sum_le_tsum K fun _ _ => tsum_nonneg fun _ => sq_nonneg _
    have hComp : (fun n : Fin (m + 1) → ℤ => ‖sampleCoordPi (m + 1) b lam f n‖ ^ 2) =
        fun n => ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H (eZ n).1) (eZ n).2‖ ^ 2 := by
      ext n
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hFubini n)
    have hSumAll : Summable (fun n : Fin (m + 1) → ℤ => ‖sampleCoordPi (m + 1) b lam f n‖ ^ 2) := by
      rw [hComp]; exact hSumProd.comp_injective eZ.injective
    have hTsumEq : (∑' n : Fin (m + 1) → ℤ, ‖sampleCoordPi (m + 1) b lam f n‖ ^ 2) =
        ∑' k : ℤ, ∑' n' : Fin m → ℤ, ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2 := by
      rw [hComp]
      have h1 := eZ.tsum_eq (fun p : ℤ × (Fin m → ℤ) =>
        ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H p.1) p.2‖ ^ 2)
      rw [h1, hSumProd.tsum_prod' (fun k => (hIH k).1)]
    refine ⟨hSumAll, ?_, ?_⟩
    · rw [Fin.prod_univ_succ, hTsumEq]
      calc c₀ * c' * (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b))
          = c' * (c₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := by ring
        _ ≤ c' * ∑' k : ℤ, ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ' := mul_le_mul_of_nonneg_left hHLo hc'
        _ = ∑' k : ℤ, c' * ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ' := tsum_mul_left.symm
        _ ≤ ∑' k : ℤ, ∑' n' : Fin m → ℤ,
              ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2 :=
            (hHSum.mul_left c').tsum_le_tsum (fun k => (hIH k).2.1) hSumOuter
    · rw [Fin.prod_univ_succ, hTsumEq]
      calc (∑' k : ℤ, ∑' n' : Fin m → ℤ,
              ‖sampleCoordPi m (b ∘ Fin.succ) (lam ∘ Fin.succ) (H k) n'‖ ^ 2)
          ≤ ∑' k : ℤ, C' * ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ' :=
            hSumOuter.tsum_le_tsum (fun k => (hIH k).2.2) (hHSum.mul_left C')
        _ = C' * ∑' k : ℤ, ∫ ξ', ‖H k ξ'‖ ^ 2 ∂μ' := tsum_mul_left
        _ ≤ C' * (C₀ * ∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := mul_le_mul_of_nonneg_left hHHi hC'
        _ = C₀ * C' * (∫ ξ, ‖f ξ‖ ^ 2 ∂(boxMeasure (m + 1) b)) := by ring

/-- `ℓ²(ℤ^d; ℝ)` sequence space. -/
abbrev Ell2Zd (d : ℕ) : Type := lp (fun _ : Fin d → ℤ => ℝ) 2

/-- Sampling coordinate on `S ⊆ ℝ^d` against base points `mu : (Fin d → ℤ) → Euc d`. -/
noncomputable def sampleCoordRd (d : ℕ) (S : Set (Euc d)) (mu : (Fin d → ℤ) → Euc d)
    (g : Euc d → ℂ) (n : Fin d → ℤ) : ℂ :=
  ∫ ξ in S, g ξ * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))

/-- Hermitian-symmetric `L²` functions on `S ⊆ ℝ^d`. -/
def HermL2Rd (d : ℕ) (S : Set (Euc d)) : Set (Lp ℂ 2 (volume.restrict S)) :=
  {g | ∀ᵐ ξ ∂(volume.restrict S), (g : Euc d → ℂ) (-ξ) = starRingEnd ℂ ((g : Euc d → ℂ) ξ)}

private lemma measurableSet_axisSlab (d : ℕ) (a₁ b₁ : ℝ) :
    MeasurableSet (axisSlab d a₁ b₁) := by
  unfold axisSlab
  have h1 : MeasurableSet {ξ : Euc d | ∀ h : 0 < d, a₁ < |ξ ⟨0, h⟩| ∧ |ξ ⟨0, h⟩| < b₁} := by
    by_cases hd : 0 < d
    · have hEq : {ξ : Euc d | ∀ h : 0 < d, a₁ < |ξ ⟨0, h⟩| ∧ |ξ ⟨0, h⟩| < b₁} =
          {ξ : Euc d | a₁ < |ξ ⟨0, hd⟩|} ∩ {ξ : Euc d | |ξ ⟨0, hd⟩| < b₁} := by
        ext ξ; simp [hd]
      rw [hEq]
      have hCont : Continuous (fun ξ : Euc d => |ξ ⟨0, hd⟩|) :=
        continuous_abs.comp (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous
      exact (isOpen_lt continuous_const hCont).measurableSet.inter
        (isOpen_lt hCont continuous_const).measurableSet
    · have hEq : {ξ : Euc d | ∀ h : 0 < d, a₁ < |ξ ⟨0, h⟩| ∧ |ξ ⟨0, h⟩| < b₁} = Set.univ := by
        ext ξ; simp [hd]
      rw [hEq]; exact MeasurableSet.univ
  have h2 : MeasurableSet {ξ : Euc d | ∀ i : Fin d, i.val ≠ 0 → |ξ i| < (1 : ℝ) / 4} := by
    have hEq : {ξ : Euc d | ∀ i : Fin d, i.val ≠ 0 → |ξ i| < (1 : ℝ) / 4} =
        ⋂ i : Fin d, if i.val ≠ 0 then {ξ : Euc d | |ξ i| < (1 : ℝ) / 4} else Set.univ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i; split_ifs with hi
        · exact h i hi
        · trivial
      · intro h i hi; have := h i; simpa [hi] using this
    rw [hEq]
    refine MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous)
        continuous_const).measurableSet
    · exact MeasurableSet.univ
  exact h1.inter h2

private lemma axisSlab_subset_box {d : ℕ} (hd : 1 ≤ d) (a₁ b₁ : ℝ) :
    axisSlab d a₁ b₁ ⊆
      (WithLp.ofLp) ⁻¹' (Set.univ.pi fun i : Fin d =>
        if i.val = 0 then Icc (-b₁) b₁ else Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
  intro ξ hξ i _
  dsimp only
  split_ifs with h0
  · have hEq : i = ⟨0, hd⟩ := Fin.ext h0
    rw [hEq]
    exact abs_le.mp (hξ.1 hd).2.le
  · exact abs_le.mp (hξ.2 i h0).le

private lemma volume_axisSlab_lt_top {d : ℕ} (hd : 1 ≤ d) (a₁ b₁ : ℝ) :
    volume (axisSlab d a₁ b₁) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (axisSlab_subset_box hd a₁ b₁)) ?_
  have hMP := PiLp.volume_preserving_ofLp (Fin d)
  rw [hMP.measure_preimage (MeasurableSet.univ_pi fun _ => by split_ifs <;> exact measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ < ⊤
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ => by
    split_ifs
    · exact measure_Icc_lt_top (μ := (volume : Measure ℝ))
    · exact measure_Icc_lt_top (μ := (volume : Measure ℝ))

private lemma measurePreserving_neg_axisSlab (d : ℕ) (a₁ b₁ : ℝ) :
    MeasurePreserving (MeasurableEquiv.neg (Euc d))
      (volume.restrict (axisSlab d a₁ b₁)) (volume.restrict (axisSlab d a₁ b₁)) := by
  have hPre : Neg.neg ⁻¹' (axisSlab d a₁ b₁) = axisSlab d a₁ b₁ := by
    ext ξ; simp only [mem_preimage, axisSlab, Set.mem_ofPred_eq, PiLp.neg_apply, abs_neg]
  have h1 := (Measure.measurePreserving_neg (volume : Measure (Euc d))).restrict_preimage
    (measurableSet_axisSlab d a₁ b₁)
  rwa [hPre] at h1

private lemma lp_norm_sq_eq_integral_Rd {d : ℕ} {S : Set (Euc d)}
    (g : Lp ℂ 2 (volume.restrict S)) :
    ‖g‖ ^ 2 = ∫ ξ in S, ‖(g : Euc d → ℂ) ξ‖ ^ 2 :=
  lp_norm_sq_eq_integral g

/-- Closed real Hilbert subspace `H_Q = L²_Herm(axisSlab d a₁ b₁)`. -/
noncomputable def hermL2SubmoduleRd (d : ℕ) (a₁ b₁ : ℝ) :
    Submodule ℝ (Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))) where
  carrier := HermL2Rd d (axisSlab d a₁ b₁)
  zero_mem' := by
    have hMP := measurePreserving_neg_axisSlab d a₁ b₁
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (axisSlab d a₁ b₁)),
      hMP.quasiMeasurePreserving.ae (Lp.coeFn_zero ℂ 2 (volume.restrict (axisSlab d a₁ b₁)))]
      with ξ h1 h2
    simp only [MeasurableEquiv.neg_apply, Pi.zero_apply] at h1 h2
    rw [h1, h2, map_zero]
  add_mem' := fun {f g} hf hg => by
    have hMP := measurePreserving_neg_axisSlab d a₁ b₁
    filter_upwards [hf, hg, Lp.coeFn_add f g, hMP.quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
      with ξ h1 h2 h3 h4
    simp only [MeasurableEquiv.neg_apply, Pi.add_apply] at h3 h4
    rw [h3, h4, map_add, h1, h2]
  smul_mem' := fun r {f} hf => by
    have hMP := measurePreserving_neg_axisSlab d a₁ b₁
    filter_upwards [hf, Lp.coeFn_smul r f, hMP.quasiMeasurePreserving.ae (Lp.coeFn_smul r f)]
      with ξ h1 h2 h3
    simp only [MeasurableEquiv.neg_apply, Pi.smul_apply, Complex.real_smul] at h2 h3
    rw [h2, h3, map_mul, Complex.conj_ofReal, h1]

private lemma hermFlipRd_memLp (d : ℕ) (a₁ b₁ : ℝ)
    (g : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))) :
    MemLp (fun ξ : Euc d => starRingEnd ℂ ((g : Euc d → ℂ) (-ξ))) 2
      (volume.restrict (axisSlab d a₁ b₁)) := by
  have hMP := measurePreserving_neg_axisSlab d a₁ b₁
  have hComp : MemLp ((g : Euc d → ℂ) ∘ (MeasurableEquiv.neg (Euc d))) 2
      (volume.restrict (axisSlab d a₁ b₁)) :=
    (Lp.memLp g).comp_measurePreserving hMP
  exact hComp.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hComp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => by simp)

private lemma hermFlipRd_norm_eq (d : ℕ) (a₁ b₁ : ℝ)
    (g : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))) :
    ‖(hermFlipRd_memLp d a₁ b₁ g).toLp (fun ξ => starRingEnd ℂ ((g : Euc d → ℂ) (-ξ)))‖ = ‖g‖ := by
  let Q := axisSlab d a₁ b₁
  let fg : Lp ℂ 2 (volume.restrict Q) :=
    (hermFlipRd_memLp d a₁ b₁ g).toLp (fun ξ => starRingEnd ℂ ((g : Euc d → ℂ) (-ξ)))
  have hMP := measurePreserving_neg_axisSlab d a₁ b₁
  have hSq : ‖fg‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral fg, lp_norm_sq_eq_integral g]
    have h1 : (∫ ξ in Q, ‖(fg : Euc d → ℂ) ξ‖ ^ 2) = ∫ ξ in Q, ‖(g : Euc d → ℂ) (-ξ)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hermFlipRd_memLp d a₁ b₁ g).coeFn_toLp] with ξ hξ
      rw [hξ, Complex.norm_conj]
    rw [h1]
    exact hMP.integral_comp' (g := fun ξ => ‖(g : Euc d → ℂ) ξ‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg fg) (norm_nonneg g)).mp hSq

private lemma isClosed_hermL2SubmoduleRd (d : ℕ) (a₁ b₁ : ℝ) :
    IsClosed (hermL2SubmoduleRd d a₁ b₁ : Set (Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)))) := by
  let Q := axisSlab d a₁ b₁
  have hMP := measurePreserving_neg_axisSlab d a₁ b₁
  let flipFun : Lp ℂ 2 (volume.restrict Q) → Lp ℂ 2 (volume.restrict Q) :=
    fun g => (hermFlipRd_memLp d a₁ b₁ g).toLp (fun ξ => starRingEnd ℂ ((g : Euc d → ℂ) (-ξ)))
  have hFlipAdd : ∀ g₁ g₂ : Lp ℂ 2 (volume.restrict Q), flipFun (g₁ + g₂) = flipFun g₁ + flipFun g₂ := by
    intro g₁ g₂
    rw [Lp.ext_iff]
    filter_upwards [(hermFlipRd_memLp d a₁ b₁ (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add (flipFun g₁) (flipFun g₂),
      (hermFlipRd_memLp d a₁ b₁ g₁).coeFn_toLp, (hermFlipRd_memLp d a₁ b₁ g₂).coeFn_toLp,
      hMP.quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)] with ξ h1 h2 h3 h4 h5
    simp only [MeasurableEquiv.neg_apply, Pi.add_apply] at h2 h5
    change ((hermFlipRd_memLp d a₁ b₁ (g₁ + g₂)).toLp _ : Euc d → ℂ) ξ = ((flipFun g₁ + flipFun g₂ : Lp ℂ 2 _) : Euc d → ℂ) ξ
    rw [h1, h2]
    dsimp only [flipFun]
    rw [h3, h4, h5, map_add]
  have hFlipSmul : ∀ (r : ℝ) (g : Lp ℂ 2 (volume.restrict Q)), flipFun (r • g) = r • flipFun g := by
    intro r g
    rw [Lp.ext_iff]
    filter_upwards [(hermFlipRd_memLp d a₁ b₁ (r • g)).coeFn_toLp,
      Lp.coeFn_smul r (flipFun g),
      (hermFlipRd_memLp d a₁ b₁ g).coeFn_toLp,
      hMP.quasiMeasurePreserving.ae (Lp.coeFn_smul r g)] with ξ h1 h2 h3 h4
    simp only [MeasurableEquiv.neg_apply, Pi.smul_apply, Complex.real_smul] at h2 h4
    change ((hermFlipRd_memLp d a₁ b₁ (r • g)).toLp _ : Euc d → ℂ) ξ = ((r • flipFun g : Lp ℂ 2 _) : Euc d → ℂ) ξ
    rw [h1, h2]
    dsimp only [flipFun]
    rw [h3, h4, map_mul, Complex.conj_ofReal]
  let flipLM : Lp ℂ 2 (volume.restrict Q) →ₗ[ℝ] Lp ℂ 2 (volume.restrict Q) :=
    { toFun := flipFun
      map_add' := hFlipAdd
      map_smul' := fun r g => hFlipSmul r g }
  let flip : Lp ℂ 2 (volume.restrict Q) →L[ℝ] Lp ℂ 2 (volume.restrict Q) :=
    flipLM.mkContinuous 1 (fun g => by
      change ‖flipFun g‖ ≤ 1 * ‖g‖
      rw [one_mul]
      exact (hermFlipRd_norm_eq d a₁ b₁ g).le)
  have hEq : (hermL2SubmoduleRd d a₁ b₁ : Set (Lp ℂ 2 (volume.restrict Q))) =
      {g | flip g = g} := by
    ext g
    change g ∈ HermL2Rd d Q ↔ flip g = g
    rw [Lp.ext_iff]
    constructor
    · intro hg
      filter_upwards [(hermFlipRd_memLp d a₁ b₁ g).coeFn_toLp, hg] with ξ h1 h2
      change ((hermFlipRd_memLp d a₁ b₁ g).toLp _ : Euc d → ℂ) ξ = (g : Euc d → ℂ) ξ
      rw [h1, h2, starRingEnd_self_apply]
    · intro hEqAe
      filter_upwards [(hermFlipRd_memLp d a₁ b₁ g).coeFn_toLp, hEqAe] with ξ h1 h2
      change ((hermFlipRd_memLp d a₁ b₁ g).toLp _ : Euc d → ℂ) ξ = (g : Euc d → ℂ) ξ at h2
      have h3 : starRingEnd ℂ ((g : Euc d → ℂ) (-ξ)) = (g : Euc d → ℂ) ξ := h1.symm.trans h2
      have h4 := congrArg (starRingEnd ℂ) h3
      rwa [starRingEnd_self_apply] at h4
  rw [hEq]
  exact isClosed_eq flip.continuous continuous_id

/-- Restricted tensor-product frame bounds on `axisSlab d a₁ b₁`. -/
private lemma frame_axisSlab_Rd
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ g_min g_max : ℝ) (lam₁ : ℤ → ℝ)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hg_min : 0 < g_min) (hg_le : g_min ≤ g_max)
    (h2bg : 2 * b₁ * g_max < 1)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max)
    (g : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))) :
    let c_tot : ℝ := (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 * ((1 : ℝ) / 4) ^ (d - 1)
    let C_tot : ℝ := (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 * ((9 : ℝ) / 4) ^ (d - 1)
    Summable (fun n : Fin d → ℤ => ‖sampleCoordRd d (axisSlab d a₁ b₁) (prodPoint d lam₁) g n‖ ^ 2) ∧
    c_tot * ‖g‖ ^ 2 ≤ (∑' n : Fin d → ℤ, ‖sampleCoordRd d (axisSlab d a₁ b₁) (prodPoint d lam₁) g n‖ ^ 2) ∧
    (∑' n : Fin d → ℤ, ‖sampleCoordRd d (axisSlab d a₁ b₁) (prodPoint d lam₁) g n‖ ^ 2) ≤ C_tot * ‖g‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have h0 : 0 < d := by omega
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min hg_le
  set c_tot : ℝ := (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 * ((1 : ℝ) / 4) ^ (d - 1)
  set C_tot : ℝ := (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 * ((9 : ℝ) / 4) ^ (d - 1)
  let Q := axisSlab d a₁ b₁
  have hMeasQ : MeasurableSet Q := measurableSet_axisSlab d a₁ b₁
  let bVec : Fin d → ℝ := fun i => if i.val = 0 then b₁ else 1 / 4
  let DminVec : Fin d → ℝ := fun i => if i.val = 0 then 1 / g_max else 1
  let DmaxVec : Fin d → ℝ := fun i => if i.val = 0 then 1 / g_min else 1
  let lamVec : Fin d → ℤ → ℝ := fun i => if i.val = 0 then lam₁ else fun k => (k : ℝ)
  have hProdLo : (∏ i : Fin d, DminVec i * (1 - 2 * bVec i / DminVec i) ^ 2) = c_tot := by
    have hSplit := Finset.mul_prod_erase Finset.univ
      (fun i : Fin d => DminVec i * (1 - 2 * bVec i / DminVec i) ^ 2) (Finset.mem_univ (⟨0, h0⟩ : Fin d))
    rw [← hSplit]
    have h0Term : DminVec ⟨0, h0⟩ * (1 - 2 * bVec ⟨0, h0⟩ / DminVec ⟨0, h0⟩) ^ 2 =
        (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 := by
      simp only [DminVec, bVec, ↓reduceIte]; field_simp [ne_of_gt hg_max]
    have hRest : (∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d),
        DminVec i * (1 - 2 * bVec i / DminVec i) ^ 2) = ((1 : ℝ) / 4) ^ (d - 1) := by
      have hConst : ∀ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d),
          DminVec i * (1 - 2 * bVec i / DminVec i) ^ 2 = (1 : ℝ) / 4 := by
        intro i hi
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [DminVec, bVec, hne, ↓reduceIte]; norm_num
      rw [Finset.prod_congr rfl hConst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
    rw [h0Term, hRest]
  have hProdHi : (∏ i : Fin d, DmaxVec i * (1 + 2 * bVec i / DminVec i) ^ 2) = C_tot := by
    have hSplit := Finset.mul_prod_erase Finset.univ
      (fun i : Fin d => DmaxVec i * (1 + 2 * bVec i / DminVec i) ^ 2) (Finset.mem_univ (⟨0, h0⟩ : Fin d))
    rw [← hSplit]
    have h0Term : DmaxVec ⟨0, h0⟩ * (1 + 2 * bVec ⟨0, h0⟩ / DminVec ⟨0, h0⟩) ^ 2 =
        (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 := by
      simp only [DmaxVec, DminVec, bVec, ↓reduceIte]; field_simp [ne_of_gt hg_max]
    have hRest : (∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d),
        DmaxVec i * (1 + 2 * bVec i / DminVec i) ^ 2) = ((9 : ℝ) / 4) ^ (d - 1) := by
      have hConst : ∀ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d),
          DmaxVec i * (1 + 2 * bVec i / DminVec i) ^ 2 = (9 : ℝ) / 4 := by
        intro i hi
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [DmaxVec, DminVec, bVec, hne, ↓reduceIte]; norm_num
      rw [Finset.prod_congr rfl hConst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
    rw [h0Term, hRest]
  set boxPi : Set (Fin d → ℝ) := Set.univ.pi fun i => Icc (-bVec i) (bVec i)
  have hBoxMeas : MeasurableSet boxPi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBoxMeasureEq : boxMeasure d bVec = volume.restrict boxPi := by
    unfold boxMeasure
    change Measure.pi (fun i : Fin d => (volume : Measure ℝ).restrict (Icc (-bVec i) (bVec i))) =
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict boxPi
    rw [← Measure.restrict_pi_pi]
  let Qpi : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' Q
  have hQpiSub : Qpi ⊆ boxPi := fun ξ hξ i _ => by
    have h := axisSlab_subset_box hd1 a₁ b₁ hξ i trivial
    dsimp only [bVec]
    split_ifs with h0
    · simpa [h0] using h
    · simpa [h0] using h
  have hQpiMeas : MeasurableSet Qpi := (PiLp.volume_preserving_toLp (Fin d)).measurable hMeasQ
  let eTo : (Fin d → ℝ) ≃ᵐ Euc d :=
    { toFun := WithLp.toLp 2
      invFun := WithLp.ofLp
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (PiLp.volume_preserving_toLp (Fin d)).measurable
      measurable_invFun := (PiLp.volume_preserving_ofLp (Fin d)).measurable }
  let fExt : (Fin d → ℝ) → ℂ := Qpi.indicator (fun ξ => (g : Euc d → ℂ) (eTo ξ))
  have hMPto : MeasurePreserving eTo volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hMPres : MeasurePreserving eTo (volume.restrict Qpi) (volume.restrict Q) :=
    hMPto.restrict_preimage hMeasQ
  have hMemQpi : MemLp (fun ξ : Fin d → ℝ => (g : Euc d → ℂ) (eTo ξ)) 2 (volume.restrict Qpi) :=
    (Lp.memLp g).comp_measurePreserving hMPres
  have hMemBox : MemLp fExt 2 (boxMeasure d bVec) := by
    rw [hBoxMeasureEq]
    have hResEq : (volume.restrict boxPi).restrict Qpi = volume.restrict Qpi :=
      Measure.restrict_restrict_of_subset hQpiSub
    have hAESM : AEStronglyMeasurable fExt (volume.restrict boxPi) := by
      rw [aestronglyMeasurable_indicator_iff hQpiMeas, hResEq]
      exact hMemQpi.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hAESM).mpr ?_
    have hNormInd : (fun ξ => ‖fExt ξ‖ ^ 2) = Qpi.indicator (fun ξ => ‖(g : Euc d → ℂ) (eTo ξ)‖ ^ 2) := by
      ext ξ; by_cases hq : ξ ∈ Qpi <;> simp [fExt, hq]
    rw [hNormInd, integrable_indicator_iff hQpiMeas]
    unfold IntegrableOn
    rw [hResEq]
    exact hMemQpi.norm.integrable_sq
  have hFr := frame_pi_box d bVec DminVec DmaxVec lamVec
    (fun i => by dsimp only [bVec]; split_ifs <;> positivity)
    (fun i => by dsimp only [DminVec]; split_ifs <;> positivity)
    (fun i => by dsimp only [DminVec, DmaxVec]; split_ifs; exact one_div_le_one_div_of_le hg_min hg_le; exact le_rfl)
    (fun i => by
      dsimp only [bVec, DminVec]; split_ifs
      · rw [div_div, lt_one_div hb₁ (by positivity), lt_div_iff₀ hb₁]; linarith
      · norm_num)
    (fun i k => by
      dsimp only [lamVec, DminVec, DmaxVec]; split_ifs
      · rw [one_div_one_div, one_div_one_div]; exact hGap k
      · push_cast; norm_num)
    fExt hMemBox
  rw [hProdLo, hProdHi] at hFr
  have hNormEq : (∫ ξ, ‖fExt ξ‖ ^ 2 ∂(boxMeasure d bVec)) = ‖g‖ ^ 2 := by
    rw [hBoxMeasureEq, lp_norm_sq_eq_integral_Rd g]
    have h1 : (∫ ξ in boxPi, ‖fExt ξ‖ ^ 2) = ∫ ξ in Qpi, ‖(g : Euc d → ℂ) (eTo ξ)‖ ^ 2 := by
      rw [← integral_indicator hQpiMeas, ← integral_indicator hBoxMeas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hq : ξ ∈ Qpi
      · simp [fExt, hq, hQpiSub hq]
      · by_cases hb : ξ ∈ boxPi <;> simp [fExt, hq, hb]
    rw [h1]
    exact hMPres.integral_comp' (g := fun x : Euc d => ‖(g : Euc d → ℂ) x‖ ^ 2)
  have hCoordEq : ∀ n : Fin d → ℤ,
      sampleCoordPi d bVec lamVec fExt n = sampleCoordRd d Q (prodPoint d lam₁) g n := by
    intro n
    unfold sampleCoordPi sampleCoordRd
    rw [hBoxMeasureEq]
    have h1 : (∫ ξ in boxPi, fExt ξ *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, lamVec i (n i) * ξ i : ℝ) : ℂ))) =
        ∫ ξ in Qpi, (g : Euc d → ℂ) (eTo ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) (eTo ξ) : ℝ) : ℂ)) := by
      rw [← integral_indicator hQpiMeas, ← integral_indicator hBoxMeas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hq : ξ ∈ Qpi
      · simp only [Set.indicator_of_mem hq, Set.indicator_of_mem (hQpiSub hq), fExt]
        have hInn : (∑ i : Fin d, lamVec i (n i) * ξ i) = inner ℝ (prodPoint d lam₁ n) (eTo ξ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          have he : (eTo ξ) i = ξ i := rfl
          simp only [prodPoint, lamVec, star_trivial, he]
          split_ifs <;> ring
        rw [hInn]
      · by_cases hb : ξ ∈ boxPi <;> simp [fExt, hq, hb]
    rw [h1]
    exact hMPres.integral_comp' (g := fun x : Euc d =>
      (g : Euc d → ℂ) x * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) x : ℝ) : ℂ)))
  rw [hNormEq] at hFr
  simp_rw [hCoordEq] at hFr
  exact hFr

/-- Division by `-2πi ξ₀` and Hermitian projection onto `H_Q = hermL2SubmoduleRd d a₁ b₁`. -/
private lemma hermL2_div_and_proj_Rd (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ : ℝ) (ha₁ : 0 < a₁) :
    let Q := axisSlab d a₁ b₁
    let H := hermL2SubmoduleRd d a₁ b₁
    ∃ (divProj : Lp ℂ 2 (volume.restrict Q) →L[ℝ] H),
      ∀ h : Lp ℂ 2 (volume.restrict Q), h ∈ HermL2Rd d Q →
        (∀ᵐ (ξ : Euc d) ∂(volume.restrict Q),
          (-2 * Real.pi * Complex.I * (ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ : ℂ)) *
            ((divProj h).1 : Euc d → ℂ) ξ = h ξ) ∧
        ‖divProj h‖ ≤ (1 / (2 * Real.pi * a₁)) * ‖h‖ := by
  have h0 : 0 < d := by omega
  let Q := axisSlab d a₁ b₁
  have hMeasQ : MeasurableSet Q := measurableSet_axisSlab d a₁ b₁
  let H := hermL2SubmoduleRd d a₁ b₁
  have hMP := measurePreserving_neg_axisSlab d a₁ b₁
  let invWeight : Euc d → ℂ := fun ξ =>
    if a₁ ≤ |ξ ⟨0, h0⟩| then (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ))⁻¹ else 0
  have hInvMeas : AEStronglyMeasurable invWeight (volume.restrict Q) := by
    have hCont : ContinuousOn (fun ξ : Euc d => (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ))⁻¹)
        {ξ : Euc d | a₁ ≤ |ξ ⟨0, h0⟩|} := by
      refine ContinuousOn.inv₀ (continuous_const.mul
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (⟨0, h0⟩ : Fin d)).continuous)).continuousOn ?_
      intro ξ hξ
      simp only [Set.mem_ofPred_eq] at hξ
      have hne : ξ ⟨0, h0⟩ ≠ 0 := by intro hzero; rw [hzero, abs_zero] at hξ; linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hne)
    have hMeasSet : MeasurableSet {ξ : Euc d | a₁ ≤ |ξ ⟨0, h0⟩|} :=
      isClosed_le continuous_const (continuous_abs.comp (EuclideanSpace.proj (⟨0, h0⟩ : Fin d)).continuous) |>.measurableSet
    have hEq : invWeight = {ξ : Euc d | a₁ ≤ |ξ ⟨0, h0⟩|}.indicator
        (fun ξ : Euc d => (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ))⁻¹) := by
      ext ξ; simp [invWeight, Set.indicator]
    rw [hEq]
    exact ((aestronglyMeasurable_indicator_iff hMeasSet).mpr
      (hCont.aestronglyMeasurable hMeasSet)).mono_measure Measure.restrict_le_self
  have hInvBound : ∀ ξ : Euc d, ‖invWeight ξ‖ ≤ 1 / (2 * Real.pi * a₁) := by
    intro ξ; dsimp only [invWeight]
    split_ifs with hξ
    · rw [norm_inv, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one, one_div]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hξ (by positivity))
    · rw [norm_zero]; positivity
  have hDivMem : ∀ h : Lp ℂ 2 (volume.restrict Q),
      MemLp (fun ξ : Euc d => invWeight ξ * (h : Euc d → ℂ) ξ) 2 (volume.restrict Q) := fun h => by
    refine ((Lp.memLp h).norm.const_mul (1 / (2 * Real.pi * a₁))).mono'
      (hInvMeas.mul (Lp.aestronglyMeasurable h))
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hInvBound ξ) (norm_nonneg _)
  let divOp : Lp ℂ 2 (volume.restrict Q) →L[ℝ] Lp ℂ 2 (volume.restrict Q) :=
    LinearMap.mkContinuous
      { toFun := fun h => (hDivMem h).toLp (fun ξ => invWeight ξ * (h : Euc d → ℂ) ξ)
        map_add' := fun h₁ h₂ => by
          rw [Lp.ext_iff]
          filter_upwards [(hDivMem (h₁ + h₂)).coeFn_toLp,
            Lp.coeFn_add ((hDivMem h₁).toLp _) ((hDivMem h₂).toLp _),
            (hDivMem h₁).coeFn_toLp, (hDivMem h₂).coeFn_toLp, Lp.coeFn_add h₁ h₂] with ξ e1 e2 e3 e4 e5
          rw [e1, e2, Pi.add_apply, e3, e4, e5, Pi.add_apply, mul_add]
        map_smul' := fun r h => by
          rw [Lp.ext_iff]
          filter_upwards [(hDivMem (r • h)).coeFn_toLp,
            Lp.coeFn_smul r ((hDivMem h).toLp _),
            (hDivMem h).coeFn_toLp, Lp.coeFn_smul r h] with ξ e1 e2 e3 e4
          simp only [RingHom.id_apply]
          rw [e1, e2, Pi.smul_apply, e3, e4, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
          ring }
      (1 / (2 * Real.pi * a₁))
      (fun h => by
        let dh : Lp ℂ 2 (volume.restrict Q) := (hDivMem h).toLp (fun ξ => invWeight ξ * (h : Euc d → ℂ) ξ)
        change ‖dh‖ ≤ (1 / (2 * Real.pi * a₁)) * ‖h‖
        have hSq : ‖dh‖ ^ 2 ≤ ((1 / (2 * Real.pi * a₁)) * ‖h‖) ^ 2 := by
          rw [lp_norm_sq_eq_integral dh, mul_pow, lp_norm_sq_eq_integral h, ← integral_const_mul]
          refine integral_mono_ae (Lp.memLp dh).norm.integrable_sq
            ((Lp.memLp h).norm.integrable_sq.const_mul _) ?_
          filter_upwards [(hDivMem h).coeFn_toLp] with ξ hξ
          rw [hξ, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hInvBound ξ) 2) (sq_nonneg _)
        nlinarith only [hSq, norm_nonneg dh, mul_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi * a₁)) (norm_nonneg h)])
  have hProjMem : ∀ g : Lp ℂ 2 (volume.restrict Q),
      MemLp (fun ξ : Euc d => (1 / 2 : ℂ) * ((g : Euc d → ℂ) ξ + starRingEnd ℂ ((g : Euc d → ℂ) (-ξ))))
        2 (volume.restrict Q) := fun g =>
    ((Lp.memLp g).add (hermFlipRd_memLp d a₁ b₁ g)).const_mul (1 / 2 : ℂ)
  have hProjInH : ∀ g : Lp ℂ 2 (volume.restrict Q), (hProjMem g).toLp _ ∈ H := fun g => by
    show ∀ᵐ ξ ∂(volume.restrict Q),
      (((hProjMem g).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) (-ξ) =
        starRingEnd ℂ ((((hProjMem g).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) ξ)
    filter_upwards [(hProjMem g).coeFn_toLp, hMP.quasiMeasurePreserving.ae (hProjMem g).coeFn_toLp]
      with ξ h1 h2
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, neg_neg, map_mul, map_add, starRingEnd_self_apply]
    simp only [map_div₀, map_one, map_ofNat]; ring
  let projFun : Lp ℂ 2 (volume.restrict Q) → H := fun g => ⟨(hProjMem g).toLp _, hProjInH g⟩
  have hProjAdd : ∀ g₁ g₂ : Lp ℂ 2 (volume.restrict Q), projFun (g₁ + g₂) = projFun g₁ + projFun g₂ := by
    intro g₁ g₂
    apply Subtype.ext
    change ((hProjMem (g₁ + g₂)).toLp _ : Lp ℂ 2 (volume.restrict Q)) =
      (hProjMem g₁).toLp _ + (hProjMem g₂).toLp _
    rw [Lp.ext_iff]
    filter_upwards [(hProjMem (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((hProjMem g₁).toLp _) ((hProjMem g₂).toLp _),
      (hProjMem g₁).coeFn_toLp, (hProjMem g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂, hMP.quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)]
      with ξ e1 e2 e3 e4 e5 e6
    simp only [MeasurableEquiv.neg_apply, Pi.add_apply] at e2 e5 e6
    rw [e1, e2, e3, e4, e5, e6, map_add]; ring
  have hProjSmul : ∀ (r : ℝ) (g : Lp ℂ 2 (volume.restrict Q)), projFun (r • g) = r • projFun g := by
    intro r g
    apply Subtype.ext
    change ((hProjMem (r • g)).toLp _ : Lp ℂ 2 (volume.restrict Q)) =
      r • ((hProjMem g).toLp _ : Lp ℂ 2 (volume.restrict Q))
    rw [Lp.ext_iff]
    filter_upwards [(hProjMem (r • g)).coeFn_toLp,
      Lp.coeFn_smul r ((hProjMem g).toLp _),
      (hProjMem g).coeFn_toLp,
      Lp.coeFn_smul r g, hMP.quasiMeasurePreserving.ae (Lp.coeFn_smul r g)]
      with ξ e1 e2 e3 e4 e5
    simp only [MeasurableEquiv.neg_apply, Pi.smul_apply, Complex.real_smul] at e2 e4 e5
    rw [e1, e2, e3, e4, e5, map_mul, Complex.conj_ofReal]; ring
  let projLM : Lp ℂ 2 (volume.restrict Q) →ₗ[ℝ] H :=
    { toFun := projFun
      map_add' := hProjAdd
      map_smul' := fun r g => hProjSmul r g }
  let projH : Lp ℂ 2 (volume.restrict Q) →L[ℝ] H :=
    projLM.mkContinuous 1 (fun g => by
      let pg : Lp ℂ 2 (volume.restrict Q) := (hProjMem g).toLp _
      change ‖pg‖ ≤ 1 * ‖g‖
      rw [one_mul]
      have hSq : ‖pg‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral pg, lp_norm_sq_eq_integral g]
        have hIntG := (Lp.memLp g).norm.integrable_sq
        have hIntGNeg : Integrable (fun ξ : Euc d => ‖(g : Euc d → ℂ) (-ξ)‖ ^ 2) (volume.restrict Q) :=
          ((Lp.memLp g).comp_measurePreserving hMP).norm.integrable_sq
        have hLe : (∫ ξ in Q, ‖(pg : Euc d → ℂ) ξ‖ ^ 2) ≤
            ∫ ξ in Q, (‖(g : Euc d → ℂ) ξ‖ ^ 2 + ‖(g : Euc d → ℂ) (-ξ)‖ ^ 2) / 2 := by
          refine integral_mono_ae (Lp.memLp pg).norm.integrable_sq ((hIntG.add hIntGNeg).div_const 2) ?_
          filter_upwards [(hProjMem g).coeFn_toLp] with ξ hξ
          rw [hξ, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          have hTri : ‖(g : Euc d → ℂ) ξ + starRingEnd ℂ ((g : Euc d → ℂ) (-ξ))‖ ≤
              ‖(g : Euc d → ℂ) ξ‖ + ‖(g : Euc d → ℂ) (-ξ)‖ := by
            calc _ ≤ ‖(g : Euc d → ℂ) ξ‖ + ‖starRingEnd ℂ ((g : Euc d → ℂ) (-ξ))‖ := norm_add_le _ _
              _ = ‖(g : Euc d → ℂ) ξ‖ + ‖(g : Euc d → ℂ) (-ξ)‖ := by rw [Complex.norm_conj]
          have h1 : (1 / 2 * ‖(g : Euc d → ℂ) ξ + starRingEnd ℂ ((g : Euc d → ℂ) (-ξ))‖) ^ 2 ≤
              (1 / 2 * (‖(g : Euc d → ℂ) ξ‖ + ‖(g : Euc d → ℂ) (-ξ)‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hTri (by norm_num)) 2
          nlinarith only [h1, sq_nonneg (‖(g : Euc d → ℂ) ξ‖ - ‖(g : Euc d → ℂ) (-ξ)‖)]
        have hNegEq : (∫ ξ in Q, ‖(g : Euc d → ℂ) (-ξ)‖ ^ 2) = ∫ ξ in Q, ‖(g : Euc d → ℂ) ξ‖ ^ 2 :=
          hMP.integral_comp' (g := fun ξ => ‖(g : Euc d → ℂ) ξ‖ ^ 2)
        rw [integral_div, integral_add hIntG hIntGNeg, hNegEq] at hLe
        linarith only [hLe]
      nlinarith only [hSq, norm_nonneg g, norm_nonneg pg])
  refine ⟨projH.comp divOp, fun h hh => ?_⟩
  have hDivHerm : divOp h ∈ HermL2Rd d Q := by
    show ∀ᵐ ξ ∂(volume.restrict Q),
      ((divOp h : Lp ℂ 2 _) : Euc d → ℂ) (-ξ) = starRingEnd ℂ (((divOp h : Lp ℂ 2 _) : Euc d → ℂ) ξ)
    filter_upwards [(hDivMem h).coeFn_toLp, hMP.quasiMeasurePreserving.ae (hDivMem h).coeFn_toLp, hh]
      with ξ h1 h2 h3
    simp only [MeasurableEquiv.neg_apply] at h2
    change (((hDivMem h).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) (-ξ) =
      starRingEnd ℂ ((((hDivMem h).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) ξ)
    rw [h1, h2, h3, map_mul]
    congr 1; dsimp only [invWeight]; simp only [PiLp.neg_apply, abs_neg]
    split_ifs with hξ
    · rw [map_inv₀]; congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    · rw [map_zero]
  have hProjEq : ((projH (divOp h)).1 : Lp ℂ 2 (volume.restrict Q)) = divOp h := by
    rw [Lp.ext_iff]
    filter_upwards [(hProjMem (divOp h)).coeFn_toLp, hDivHerm] with ξ h1 h2
    change (((hProjMem (divOp h)).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) ξ = ((divOp h : Lp ℂ 2 _) : Euc d → ℂ) ξ
    rw [h1, h2, starRingEnd_self_apply]; ring
  constructor
  · filter_upwards [Lp.ext_iff.mp hProjEq, (hDivMem h).coeFn_toLp, ae_restrict_mem hMeasQ]
      with ξ h1 h2 hξQ
    change (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ)) * ((projH (divOp h)).1 : Euc d → ℂ) ξ = (h : Euc d → ℂ) ξ
    rw [h1]
    change (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ)) *
      (((hDivMem h).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) ξ = (h : Euc d → ℂ) ξ
    rw [h2]
    have hGe : a₁ ≤ |ξ ⟨0, h0⟩| := (hξQ.1 h0).1.le
    have hne : ξ ⟨0, h0⟩ ≠ 0 := by intro hz; rw [hz, abs_zero] at hGe; linarith
    have hNz : (-2 * Real.pi * Complex.I * (ξ ⟨0, h0⟩ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hne)
    simp only [invWeight, hGe, ↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ hNz, one_mul]
  · change ‖((projH (divOp h)).1 : Lp ℂ 2 (volume.restrict Q))‖ ≤ (1 / (2 * Real.pi * a₁)) * ‖h‖
    rw [hProjEq]
    exact le_trans (divOp.le_opNorm h) (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg h))

/-- **Step 1 of Theorem 4(2):** Tensor-product Wirtinger–Bernstein frame on `axisSlab d a₁ b₁`,
yielding bounded adjoint `Aadj` and right inverse `R_d` for `L_d(α) = (-2πi ξ₀) A_d^* α`. -/
theorem tensor_frame_and_right_inverse_Rd
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ g_min g_max : ℝ) (lam₁ : ℤ → ℝ)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hg_min : 0 < g_min) (hg_le : g_min ≤ g_max)
    (h2bg : 2 * b₁ * g_max < 1)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max) :
    let c_tot : ℝ := (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 * ((1 : ℝ) / 4) ^ (d - 1)
    let C_tot : ℝ := (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 * ((9 : ℝ) / 4) ^ (d - 1)
    0 < c_tot ∧ c_tot ≤ C_tot ∧
    ∃ (Aadj : Ell2Zd d →L[ℝ] Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)))
      (R_d : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)) →L[ℝ] Ell2Zd d),
      (∀ α : Ell2Zd d, Aadj α ∈ HermL2Rd d (axisSlab d a₁ b₁)) ∧
      (∀ α : Ell2Zd d, ‖Aadj α‖ ≤ Real.sqrt C_tot * ‖α‖) ∧
      (∀ (α : Ell2Zd d) (h : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))),
        h ∈ HermL2Rd d (axisSlab d a₁ b₁) →
        (∫ ξ in axisSlab d a₁ b₁, (Aadj α : Euc d → ℂ) ξ * starRingEnd ℂ (h ξ)) =
          ∑' n : Fin d → ℤ, (α n : ℂ) *
            starRingEnd ℂ (sampleCoordRd d (axisSlab d a₁ b₁) (prodPoint d lam₁) h n)) ∧
      (∀ h : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)),
        h ∈ HermL2Rd d (axisSlab d a₁ b₁) →
        (∀ᵐ (ξ : Euc d) ∂(volume.restrict (axisSlab d a₁ b₁)),
          (-2 * Real.pi * Complex.I * (ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ : ℂ)) *
            (Aadj (R_d h) : Euc d → ℂ) ξ = h ξ) ∧
        ‖R_d h‖ ≤ (1 / (2 * Real.pi * a₁ * Real.sqrt c_tot)) * ‖h‖) := by
  have hd1 : 1 ≤ d := by omega
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min hg_le
  set c_tot : ℝ := (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 * ((1 : ℝ) / 4) ^ (d - 1)
  set C_tot : ℝ := (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 * ((9 : ℝ) / 4) ^ (d - 1)
  have hc_pos : 0 < c_tot := by
    dsimp only [c_tot]
    have h1 : 0 < 1 - 2 * b₁ * g_max := by linarith
    positivity
  have hc_le_C : c_tot ≤ C_tot := by
    dsimp only [c_tot, C_tot]
    have h1 : 1 / g_max ≤ 1 / g_min := one_div_le_one_div_of_le hg_min hg_le
    have h2 : (1 - 2 * b₁ * g_max) ^ 2 ≤ (1 + 2 * b₁ * g_max) ^ 2 := by
      have : 0 ≤ 2 * b₁ * g_max := by positivity
      nlinarith only [this]
    have h3 : ((1 : ℝ) / 4) ^ (d - 1) ≤ ((9 : ℝ) / 4) ^ (d - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1)
    exact mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3 (by positivity) (by positivity)
  have hC_pos : 0 < C_tot := lt_of_lt_of_le hc_pos hc_le_C
  set Q := axisSlab d a₁ b₁
  have hFinQ : volume Q < ⊤ := volume_axisSlab_lt_top hd1 a₁ b₁
  have hFrameQ := frame_axisSlab_Rd d hd a₁ b₁ g_min g_max lam₁ ha₁ hab₁ hg_min hg_le h2bg hGap
  -- Real Hilbert space H = hermL2SubmoduleRd d a₁ b₁ + sampling operator A : H →L[ℝ] Ell2Zd d
  let H := hermL2SubmoduleRd d a₁ b₁
  have : CompleteSpace H := (isClosed_hermL2SubmoduleRd d a₁ b₁).completeSpace_coe
  let : InnerProductSpace ℝ H :=
    { inner := fun x y => (inner ℂ x.1 y.1).re
      norm_sq_eq_re_inner := fun x => by
        change ‖x.1‖ ^ 2 = (inner ℂ x.1 x.1).re
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_to_complex.symm, RCLike.ofReal_re]
      conj_inner_symm := fun x y => by
        change (inner ℂ y.1 x.1).re = (inner ℂ x.1 y.1).re
        rw [← inner_conj_symm, Complex.conj_re]
      add_left := fun x y z => by
        change (inner ℂ (x.1 + y.1) z.1).re = (inner ℂ x.1 z.1).re + (inner ℂ y.1 z.1).re
        rw [inner_add_left, Complex.add_re]
      smul_left := fun x y r => by
        change (inner ℂ (r • x.1) y.1).re = r * (inner ℂ x.1 y.1).re
        rw [← algebraMap_smul ℂ r x.1, inner_smul_left, Complex.coe_algebraMap,
          Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] }
  have hSampleImZero : ∀ (g : Lp ℂ 2 (volume.restrict Q)), g ∈ HermL2Rd d Q →
      ∀ n : Fin d → ℤ, (sampleCoordRd d Q (prodPoint d lam₁) g n).im = 0 := by
    intro g hg n
    have hConj : starRingEnd ℂ (sampleCoordRd d Q (prodPoint d lam₁) g n) =
        sampleCoordRd d Q (prodPoint d lam₁) g n := by
      unfold sampleCoordRd
      rw [← integral_conj]
      have hMP := measurePreserving_neg_axisSlab d a₁ b₁
      rw [← hMP.integral_comp' (g := fun ξ : Euc d =>
        (g : Euc d → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) ξ : ℝ) : ℂ)))]
      refine integral_congr_ae ?_
      filter_upwards [hg] with ξ hξ
      simp only [MeasurableEquiv.neg_apply, map_mul, ← Complex.exp_conj]
      rw [hξ]; congr 2; rw [inner_neg_right]
      simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    have := congrArg Complex.im hConj; simp only [Complex.conj_im] at this; linarith
  have hNormReal : ∀ z : ℂ, z.im = 0 → ‖z‖ = |z.re| := fun z hz => by
    have hEq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    conv_lhs => rw [hEq]; rw [Complex.norm_real, Real.norm_eq_abs]
  have hMemEll2 : ∀ g : H,
      Memℓp (fun n : Fin d → ℤ => (sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re) 2 := by
    intro g
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
    have hEq : (fun n => |(sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re| ^ 2) =
        fun n => ‖sampleCoordRd d Q (prodPoint d lam₁) g.1 n‖ ^ 2 := by
      ext n; rw [hNormReal _ (hSampleImZero g.1 g.2 n)]
    rw [hEq]; exact (hFrameQ g.1).1
  have hSampleInt : ∀ (g : Lp ℂ 2 (volume.restrict Q)) (n : Fin d → ℤ),
      Integrable (fun ξ : Euc d => (g : Euc d → ℂ) ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) ξ : ℝ) : ℂ)))
        (volume.restrict Q) := fun g n => by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hFinQ⟩
    refine ((Lp.memLp g).integrable one_le_two).norm.mono'
      ((Lp.aestronglyMeasurable g).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have hE : ‖Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) ξ : ℝ) : ℂ))‖ = 1 := by
      have hEq : 2 * Real.pi * Complex.I * ((inner ℝ (prodPoint d lam₁ n) ξ : ℝ) : ℂ) =
          (((2 * Real.pi * inner ℝ (prodPoint d lam₁ n) ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE, mul_one]
  let A : H →L[ℝ] Ell2Zd d :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨fun n => (sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re, hMemEll2 g⟩
        map_add' := fun g₁ g₂ => by
          ext n
          show (sampleCoordRd d Q (prodPoint d lam₁) (g₁.1 + g₂.1 : Lp ℂ 2 _) n).re =
            (sampleCoordRd d Q (prodPoint d lam₁) g₁.1 n).re +
            (sampleCoordRd d Q (prodPoint d lam₁) g₂.1 n).re
          have hAdd : sampleCoordRd d Q (prodPoint d lam₁) (g₁.1 + g₂.1 : Lp ℂ 2 _) n =
              sampleCoordRd d Q (prodPoint d lam₁) g₁.1 n +
              sampleCoordRd d Q (prodPoint d lam₁) g₂.1 n := by
            unfold sampleCoordRd
            rw [← integral_add (hSampleInt g₁.1 n) (hSampleInt g₂.1 n)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add g₁.1 g₂.1] with ξ hξ
            rw [hξ, Pi.add_apply, add_mul]
          rw [hAdd, Complex.add_re]
        map_smul' := fun r g => by
          ext n
          show (sampleCoordRd d Q (prodPoint d lam₁) (r • g.1 : Lp ℂ 2 _) n).re =
            r * (sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re
          have hSmul : sampleCoordRd d Q (prodPoint d lam₁) (r • g.1 : Lp ℂ 2 _) n =
              (r : ℂ) * sampleCoordRd d Q (prodPoint d lam₁) g.1 n := by
            unfold sampleCoordRd
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul r g.1] with ξ hξ
            rw [hξ, Pi.smul_apply, Complex.real_smul, mul_assoc]
          rw [hSmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
      (Real.sqrt C_tot)
      (fun g => by
        let ag : Ell2Zd d := ⟨fun n => (sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re, hMemEll2 g⟩
        change ‖ag‖ ≤ Real.sqrt C_tot * ‖g‖
        have hNormSq : ‖ag‖ ^ 2 = ∑' n : Fin d → ℤ, ‖sampleCoordRd d Q (prodPoint d lam₁) g.1 n‖ ^ 2 := by
          have hHas := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) ag
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hHas
          rw [← hHas.tsum_eq]; congr 1; ext n; rw [hNormReal _ (hSampleImZero g.1 g.2 n)]
        have hSqLe : ‖ag‖ ^ 2 ≤ (Real.sqrt C_tot * ‖g‖) ^ 2 := by
          rw [hNormSq, mul_pow, Real.sq_sqrt hC_pos.le]; exact (hFrameQ g.1).2.2
        nlinarith only [hSqLe, norm_nonneg ag, mul_nonneg (Real.sqrt_nonneg C_tot) (norm_nonneg g)])
  have hANormSq : ∀ g : H, ‖A g‖ ^ 2 = ∑' n : Fin d → ℤ, ‖sampleCoordRd d Q (prodPoint d lam₁) g.1 n‖ ^ 2 := by
    intro g
    have hHas := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (A g)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hHas
    rw [← hHas.tsum_eq]
    refine tsum_congr fun n => ?_
    change |(sampleCoordRd d Q (prodPoint d lam₁) g.1 n).re| ^ 2 = _
    rw [hNormReal _ (hSampleImZero g.1 g.2 n)]
  obtain ⟨B, hBA, hBnorm⟩ := neumann_right_inverse_of_frame A hc_pos hc_le_C
    (fun g => by rw [hANormSq g]; exact ⟨(hFrameQ g.1).2.1, (hFrameQ g.1).2.2⟩)
  let AstarH : Ell2Zd d →L[ℝ] H := ContinuousLinearMap.adjoint A
  let Aadj : Ell2Zd d →L[ℝ] Lp ℂ 2 (volume.restrict Q) := H.subtypeL.comp AstarH
  have hInnerHermReal : ∀ (f h : Lp ℂ 2 (volume.restrict Q)),
      f ∈ HermL2Rd d Q → h ∈ HermL2Rd d Q →
      (∫ ξ in Q, (f : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ)).im = 0 := by
    intro f h hf hh
    have hConj : starRingEnd ℂ (∫ ξ in Q, (f : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ)) =
        ∫ ξ in Q, (f : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ) := by
      rw [← integral_conj]
      have hMP := measurePreserving_neg_axisSlab d a₁ b₁
      rw [← hMP.integral_comp' (g := fun ξ : Euc d =>
        (f : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ))]
      refine integral_congr_ae ?_
      filter_upwards [hf, hh] with ξ h1 h2
      simp only [MeasurableEquiv.neg_apply, map_mul, starRingEnd_self_apply]
      rw [h1, h2, starRingEnd_self_apply]
    have := congrArg Complex.im hConj; simp only [Complex.conj_im] at this; linarith
  have hAadjNorm : ∀ α : Ell2Zd d, ‖Aadj α‖ ≤ Real.sqrt C_tot * ‖α‖ := by
    intro α
    have hOp : ‖AstarH‖ ≤ Real.sqrt C_tot := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C_tot) fun g => ?_
      have hSq : ‖A g‖ ^ 2 ≤ (Real.sqrt C_tot * ‖g‖) ^ 2 := by
        rw [hANormSq g, mul_pow, Real.sq_sqrt hC_pos.le]; exact (hFrameQ g.1).2.2
      nlinarith only [hSq, norm_nonneg (A g), mul_nonneg (Real.sqrt_nonneg C_tot) (norm_nonneg g)]
    exact le_trans (AstarH.le_opNorm α) (mul_le_mul_of_nonneg_right hOp (norm_nonneg α))
  have hAadjInner : ∀ (α : Ell2Zd d) (h : Lp ℂ 2 (volume.restrict Q)), h ∈ HermL2Rd d Q →
      (∫ ξ in Q, (Aadj α : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ)) =
        ∑' n : Fin d → ℤ, (α n : ℂ) * starRingEnd ℂ (sampleCoordRd d Q (prodPoint d lam₁) h n) := by
    intro α h hh
    let hH : H := ⟨h, hh⟩
    have hIntEqInner : (∫ ξ in Q, (Aadj α : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ)) =
        ((inner ℂ (Aadj α) h).re : ℂ) := by
      have h1 : inner ℂ h (Aadj α) =
          ∫ ξ in Q, (Aadj α : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ) := by
        rw [L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => rfl)
      have hIm : (∫ ξ in Q, (Aadj α : Euc d → ℂ) ξ * starRingEnd ℂ ((h : Euc d → ℂ) ξ)).im = 0 :=
        hInnerHermReal (Aadj α) h (AstarH α).2 hh
      have hRe : (inner ℂ (Aadj α) h).re = (inner ℂ h (Aadj α)).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [hRe, h1]
      exact Complex.ext rfl (by simp [hIm])
    rw [hIntEqInner]
    have hReEq : (inner ℂ (Aadj α) h).re = inner ℝ (ContinuousLinearMap.adjoint A α) hH := rfl
    rw [hReEq, ContinuousLinearMap.adjoint_inner_left A hH α, lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have hIm := hSampleImZero h hh n
    have hConjEq : starRingEnd ℂ (sampleCoordRd d Q (prodPoint d lam₁) h n) =
        ((sampleCoordRd d Q (prodPoint d lam₁) h n).re : ℂ) :=
      Complex.ext (by rw [Complex.conj_re, Complex.ofReal_re])
        (by rw [Complex.conj_im, Complex.ofReal_im, hIm, neg_zero])
    rw [hConjEq]
    have hInn : inner ℝ (α n) ((A hH) n) = α n * (sampleCoordRd d Q (prodPoint d lam₁) h n).re := by
      change (sampleCoordRd d Q (prodPoint d lam₁) h n).re * α n = _; ring
    rw [hInn]; push_cast; ring
  obtain ⟨divProj, hDivProj⟩ := hermL2_div_and_proj_Rd d hd a₁ b₁ ha₁
  let R_d : Lp ℂ 2 (volume.restrict Q) →L[ℝ] Ell2Zd d := B.comp divProj
  refine ⟨hc_pos, hc_le_C, Aadj, R_d, fun α => (AstarH α).2, hAadjNorm, hAadjInner, fun h hh => ?_⟩
  have hAadjR : Aadj (R_d h) = (divProj h).1 := by
    have h1 := hBA (divProj h)
    exact congrArg Subtype.val h1
  obtain ⟨hMulAe, hDivNorm⟩ := hDivProj h hh
  constructor
  · filter_upwards [Lp.ext_iff.mp hAadjR, hMulAe] with ξ h1 h2
    rw [h1, h2]
  · calc ‖R_d h‖ = ‖B (divProj h)‖ := rfl
      _ ≤ (1 / Real.sqrt c_tot) * ‖divProj h‖ := hBnorm _
      _ ≤ (1 / Real.sqrt c_tot) * ((1 / (2 * Real.pi * a₁)) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hDivNorm (by positivity)
      _ = (1 / (2 * Real.pi * a₁ * Real.sqrt c_tot)) * ‖h‖ := by ring

/-! ### Part 3: Step 2 — Inductive Sidon Seed in Coordinate 2 -/

/-- **Step 2 of Theorem 4(2):** Given any `ε₀ > 0` and `d ≥ 2`, there exists `β₂ : (Fin d → ℤ) → ℝ`
with `β₂ ∈ ℓ²(ℤ^d; ℝ)`, `‖β₂‖_2 < ε₀`, `0 < β₂ n < ε₀ / 2` for every `n`, and the shifted
coordinate-2 values `y(n) = n₁ + β₂(n)` are pairwise distinct and Sidon (`y(a) + y(d) = y(b) + y(c)`
forces `{a, d} = {b, c}`). -/
theorem exists_sidon_seed (d : ℕ) (hd : 2 ≤ d) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
    ∃ β₂ : (Fin d → ℤ) → ℝ,
      Summable (fun n : Fin d → ℤ => (β₂ n) ^ 2) ∧
      (∑' n : Fin d → ℤ, (β₂ n) ^ 2) < ε₀ ^ 2 ∧
      (∀ n : Fin d → ℤ, 0 < β₂ n ∧ β₂ n < ε₀ / 2) ∧
      Function.Injective (fun n : Fin d → ℤ => (n i₁ : ℝ) + β₂ n) ∧
      (∀ n₁ n₂ n₃ n₄ : Fin d → ℤ,
        ((n₁ i₁ : ℝ) + β₂ n₁) + ((n₄ i₁ : ℝ) + β₂ n₄) =
          ((n₂ i₁ : ℝ) + β₂ n₂) + ((n₃ i₁ : ℝ) + β₂ n₃) →
        (n₁ = n₂ ∧ n₄ = n₃) ∨ (n₁ = n₃ ∧ n₄ = n₂)) := by
  classical
  intro i₁
  obtain ⟨idx, hIdxInj⟩ := Countable.exists_injective_nat (Fin d → ℤ)
  -- Base integer at index k: n i₁ if ∃ n, idx n = k, else 0
  let base : ℕ → ℤ := fun k =>
    if h : ∃ n : Fin d → ℤ, idx n = k then (Classical.choose h) i₁ else 0
  have hBaseIdx : ∀ n : Fin d → ℤ, base (idx n) = n i₁ := fun n => by
    dsimp only [base]
    have hEx : ∃ m : Fin d → ℤ, idx m = idx n := ⟨n, rfl⟩
    simp only [hEx, ↓reduceDIte]
    have hEq : Classical.choose hEx = n := hIdxInj (Classical.choose_spec hEx)
    rw [hEq]
  -- Helper: finite forbidden set from a prefix prev : Fin k → ℝ
  let badSet : ∀ k : ℕ, (Fin k → ℝ) → Finset ℝ := fun k prev =>
    (Finset.univ.image prev) ∪
    (Finset.univ.biUnion fun a => Finset.univ.biUnion fun b =>
      Finset.univ.image fun c => prev a + prev b - prev c) ∪
    (Finset.univ.biUnion fun a => Finset.univ.image fun b => (prev a + prev b) / 2)
  -- Construct prefix vectors `pref k : Fin k → ℝ` inductively via Nat.rec
  let nextVal : ∀ k : ℕ, (Fin k → ℝ) → ℝ := fun k prev =>
    let I : Set ℝ := Ioo (base k : ℝ) ((base k : ℝ) + ε₀ * ((1 : ℝ) / 2) ^ (k + 1))
    have hNe : (I \ (badSet k prev : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite (by
        have : 0 < ε₀ * ((1 : ℝ) / 2) ^ (k + 1) := by positivity
        linarith)).sdiff (badSet k prev).finite_toSet).nonempty
    Classical.choose hNe
  let pref : ∀ k : ℕ, Fin k → ℝ := Nat.rec
    (fun i => Fin.elim0 i)
    (fun k prev => Fin.snoc prev (nextVal k prev))
  let y : ℕ → ℝ := fun k => nextVal k (pref k)
  have hPrefEq : ∀ (k : ℕ) (i : Fin k), pref k i = y i.val := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [pref, y]
      · intro j; simp [pref, ih j]
  have hyMem : ∀ k : ℕ,
      (base k : ℝ) < y k ∧ y k < (base k : ℝ) + ε₀ * ((1 : ℝ) / 2) ^ (k + 1) ∧
      y k ∉ (badSet k (pref k) : Set ℝ) := by
    intro k
    dsimp only [y, nextVal]
    have hNe : (Ioo (base k : ℝ) ((base k : ℝ) + ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) \
        (badSet k (pref k) : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite (by
        have : 0 < ε₀ * ((1 : ℝ) / 2) ^ (k + 1) := by positivity
        linarith)).sdiff (badSet k (pref k)).finite_toSet).nonempty
    have hSpec := Classical.choose_spec hNe
    exact ⟨hSpec.1.1, hSpec.1.2, hSpec.2⟩
  have hyInj : Function.Injective y := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hNot := (hyMem b).2.2
      apply hNot
      simp only [Finset.mem_coe, badSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨⟨a, hlt⟩, by rw [hPrefEq b ⟨a, hlt⟩, hab]⟩)
    · have hNot := (hyMem a).2.2
      apply hNot
      simp only [Finset.mem_coe, badSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨⟨b, hgt⟩, by rw [hPrefEq a ⟨b, hgt⟩, ← hab]⟩)
  have hySidon : ∀ a b c e : ℕ, y a + y e = y b + y c → (a = b ∧ e = c) ∨ (a = c ∧ e = b) := by
    intro a b c e hEq
    by_contra hNot
    have hab : a ≠ b := fun h => hNot (Or.inl ⟨h, hyInj (by linarith [congrArg y h])⟩)
    have hac : a ≠ c := fun h => hNot (Or.inr ⟨h, hyInj (by linarith [congrArg y h])⟩)
    have heb : e ≠ b := fun h => hNot (Or.inr ⟨hyInj (by linarith [congrArg y h]), h⟩)
    have hec : e ≠ c := fun h => hNot (Or.inl ⟨hyInj (by linarith [congrArg y h]), h⟩)
    -- Symmetric helper: if k = max(p, q, r, s) lies in {p, q} and {p, q} ∩ {r, s} = ∅, contradiction!
    have hMaxContra : ∀ p q r s : ℕ, y p + y q = y r + y s →
        p ≠ r → p ≠ s → q ≠ r → q ≠ s → max r s ≤ max p q → False := by
      intro p q r s hE hpr hps hqr hqs hLe
      set k := max p q
      have hrk : r < k := lt_of_le_of_ne (le_trans (le_max_left r s) hLe)
        (fun h => by rcases max_choice p q with hp | hq <;> omega)
      have hsk : s < k := lt_of_le_of_ne (le_trans (le_max_right r s) hLe)
        (fun h => by rcases max_choice p q with hp | hq <;> omega)
      apply (hyMem k).2.2
      simp only [Finset.mem_coe, badSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and]
      by_cases hpq : p = q
      · have hqk : q = k := by dsimp only [k]; omega
        rw [hpq, hqk] at hE
        refine Or.inr ⟨⟨r, hrk⟩, ⟨s, hsk⟩, ?_⟩
        rw [hPrefEq k ⟨r, hrk⟩, hPrefEq k ⟨s, hsk⟩]; linarith
      · rcases lt_or_gt_of_ne hpq with hlt | hgt
        · have hqk : q = k := (max_eq_right hlt.le).symm
          have hpk : p < k := by omega
          rw [hqk] at hE
          refine Or.inl (Or.inr ⟨⟨r, hrk⟩, ⟨s, hsk⟩, ⟨p, hpk⟩, ?_⟩)
          rw [hPrefEq k ⟨r, hrk⟩, hPrefEq k ⟨s, hsk⟩, hPrefEq k ⟨p, hpk⟩]; linarith
        · have hpk : p = k := (max_eq_left hgt.le).symm
          have hqk : q < k := by omega
          rw [hpk] at hE
          refine Or.inl (Or.inr ⟨⟨r, hrk⟩, ⟨s, hsk⟩, ⟨q, hqk⟩, ?_⟩)
          rw [hPrefEq k ⟨r, hrk⟩, hPrefEq k ⟨s, hsk⟩, hPrefEq k ⟨q, hqk⟩]; linarith
    rcases le_total (max b c) (max a e) with h1 | h2
    · exact hMaxContra a e b c hEq hab hac heb hec h1
    · exact hMaxContra b c a e hEq.symm hab.symm heb.symm hac.symm hec.symm h2
  -- Define β₂ n := y (idx n) - (n i₁ : ℝ)
  let β₂ : (Fin d → ℤ) → ℝ := fun n => y (idx n) - (n i₁ : ℝ)
  have hβBounds : ∀ n : Fin d → ℤ, 0 < β₂ n ∧ β₂ n < ε₀ * ((1 : ℝ) / 2) ^ (idx n + 1) := by
    intro n
    have hM := hyMem (idx n)
    rw [hBaseIdx n] at hM
    exact ⟨by dsimp only [β₂]; linarith, by dsimp only [β₂]; linarith⟩
  have hGeom : HasSum (fun k : ℕ => (ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) ^ 2) (ε₀ ^ 2 / 3) := by
    have h1 := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)
    have hEq : (fun k : ℕ => (ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) ^ 2) =
        fun k : ℕ => (ε₀ ^ 2 / 4) * ((1 : ℝ) / 4) ^ k := by
      ext k
      rw [mul_pow, pow_succ ((1 : ℝ) / 2) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num; ring
    rw [hEq]
    have h2 := h1.mul_left (ε₀ ^ 2 / 4)
    convert h2 using 1; norm_num; ring
  have hSumIdx : Summable (fun n : Fin d → ℤ => (ε₀ * ((1 : ℝ) / 2) ^ (idx n + 1)) ^ 2) :=
    hGeom.summable.comp_injective hIdxInj
  have hSumβ : Summable (fun n : Fin d → ℤ => (β₂ n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => pow_le_pow_left₀ (hβBounds n).1.le (hβBounds n).2.le 2) hSumIdx
  have hTsumLt : (∑' n : Fin d → ℤ, (β₂ n) ^ 2) < ε₀ ^ 2 := by
    have h1 : (∑' n : Fin d → ℤ, (β₂ n) ^ 2) ≤
        ∑' n : Fin d → ℤ, (ε₀ * ((1 : ℝ) / 2) ^ (idx n + 1)) ^ 2 :=
      hSumβ.tsum_le_tsum (fun n => pow_le_pow_left₀ (hβBounds n).1.le (hβBounds n).2.le 2) hSumIdx
    have h2 : (∑' n : Fin d → ℤ, (ε₀ * ((1 : ℝ) / 2) ^ (idx n + 1)) ^ 2) ≤ ε₀ ^ 2 / 3 := by
      rw [← hGeom.tsum_eq]
      refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
      calc ∑ n ∈ s, (ε₀ * ((1 : ℝ) / 2) ^ (idx n + 1)) ^ 2
          = ∑ k ∈ s.image idx, (ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) ^ 2 :=
            (Finset.sum_image (f := fun k : ℕ => (ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) ^ 2)
              (fun a _ b _ h => hIdxInj h)).symm
        _ ≤ ∑' k : ℕ, (ε₀ * ((1 : ℝ) / 2) ^ (k + 1)) ^ 2 :=
            hGeom.summable.sum_le_tsum _ fun _ _ => sq_nonneg _
    have h3 : ε₀ ^ 2 / 3 < ε₀ ^ 2 := by nlinarith [sq_pos_of_pos hε₀]
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  refine ⟨β₂, hSumβ, hTsumLt, fun n => ?_, fun n₁ n₂ h => ?_, fun n₁ n₂ n₃ n₄ h => ?_⟩
  · have h1 := hβBounds n
    have hPow : ((1 : ℝ) / 2) ^ (idx n + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    exact ⟨h1.1, lt_of_lt_of_le h1.2 (by nlinarith)⟩
  · have hEq : y (idx n₁) = y (idx n₂) := by dsimp only [β₂] at h; linarith
    exact hIdxInj (hyInj hEq)
  · have hEq : y (idx n₁) + y (idx n₄) = y (idx n₂) + y (idx n₃) := by dsimp only [β₂] at h; linarith
    rcases hySidon (idx n₁) (idx n₂) (idx n₃) (idx n₄) hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hIdxInj h1, hIdxInj h2⟩
    · exact Or.inr ⟨hIdxInj h1, hIdxInj h2⟩

/-! ### Part 4: Step 3 — Coordinate-1 Banach Contraction in `H_Q` -/

/-- Pointwise coordinate-1 + cross-term quadratic remainder `Q_d(α; β)(ξ)` on `axisSlab d a₁ b₁`. -/
noncomputable def quadOpRd (d : ℕ) (hd : 2 ≤ d) (mu : (Fin d → ℤ) → Euc d)
    (α β : Ell2Zd d) (ξ : Euc d) : ℂ :=
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  ∑' n : Fin d → ℤ,
    (quadKernel (2 * Real.pi * ξ i₀ * α n) +
      (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
      (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))

/-- Pointwise coordinate-2 quadratic remainder `Q_β(ξ) = ∑' n, q(2π ξ₁ β_n) e^{-2πi ⟨μ_n, ξ⟩}`. -/
noncomputable def quadBetaRd (d : ℕ) (hd : 2 ≤ d) (mu : (Fin d → ℤ) → Euc d)
    (β : Ell2Zd d) (ξ : Euc d) : ℂ :=
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  ∑' n : Fin d → ℤ,
    quadKernel (2 * Real.pi * ξ i₁ * β n) *
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))

private lemma abs_apply_le_norm_ell2Zd {d : ℕ} (α : Ell2Zd d) (n : Fin d → ℤ) :
    |α n| ≤ ‖α‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) α n

private lemma summable_abs_mul_ell2Zd {d : ℕ} (α β : Ell2Zd d) :
    Summable (fun n : Fin d → ℤ => |α n| * |β n|) ∧
    (∑' n : Fin d → ℤ, |α n| * |β n|) ≤ ‖α‖ * ‖β‖ := by
  have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
  have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA hB
  have hFin : ∀ s : Finset (Fin d → ℤ), ∑ n ∈ s, |α n| * |β n| ≤ ‖α‖ * ‖β‖ := by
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
    have hNN : 0 ≤ ∑ n ∈ s, |α n| * |β n| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg α) (norm_nonneg β)]
  exact ⟨summable_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hFin,
    Real.tsum_le_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hFin⟩

private lemma norm_cexp_neg_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have h := norm_deriv_quadKernel_le t
  rwa [norm_mul, norm_neg, Complex.norm_I, one_mul] at h

private lemma norm_cexp_neg_I_sub_cexp_le (t s : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (-Complex.I * (s : ℂ))‖ ≤ |t - s| := by
  have hFactor : Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (-Complex.I * (s : ℂ)) =
      Complex.exp (-Complex.I * (s : ℂ)) * (Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hFactor, norm_mul]
  have hE1 : ‖Complex.exp (-Complex.I * (s : ℂ))‖ = 1 := by
    have hEq : -Complex.I * (s : ℂ) = (((-s : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hEq, Complex.norm_exp_ofReal_mul_I]
  rw [hE1, one_mul]
  exact norm_cexp_neg_I_sub_one_le (t - s)

/-- Pointwise bounds, continuity, and Hermitian symmetry for `quadBetaRd` and `quadOpRd` on `axisSlab d a₁ b₁`. -/
lemma quad_ops_Rd_props
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (mu : (Fin d → ℤ) → Euc d) :
    let Q := axisSlab d a₁ b₁
    (∀ β : Ell2Zd d,
      ContinuousOn (quadBetaRd d hd mu β) Q ∧
      (∀ ξ ∈ Q, quadBetaRd d hd mu β (-ξ) = starRingEnd ℂ (quadBetaRd d hd mu β ξ)) ∧
      (∀ ξ ∈ Q, ‖quadBetaRd d hd mu β ξ‖ ≤ Real.pi ^ 2 / 8 * ‖β‖ ^ 2)) ∧
    (∀ β : Ell2Zd d, ∀ ξ ∈ Q, quadOpRd d hd mu 0 β ξ = 0) ∧
    (∀ α β : Ell2Zd d,
      ContinuousOn (quadOpRd d hd mu α β) Q ∧
      (∀ ξ ∈ Q, quadOpRd d hd mu α β (-ξ) = starRingEnd ℂ (quadOpRd d hd mu α β ξ))) ∧
    (∀ α₁ α₂ β : Ell2Zd d, ∀ ξ ∈ Q,
      ‖quadOpRd d hd mu α₁ β ξ - quadOpRd d hd mu α₂ β ξ‖ ≤
        (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖α₁‖ + ‖α₂‖) + Real.pi ^ 2 * b₁ * ‖β‖) * ‖α₁ - α₂‖) := by
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  set i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  set i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  set Q := axisSlab d a₁ b₁
  have hE1 : ∀ (n : Fin d → ℤ) (ξ : Euc d),
      ‖Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ = 1 := fun n ξ => by
    have hEq : -2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ) =
        (((-2 * Real.pi * inner ℝ (mu n) ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hEq, Complex.norm_exp_ofReal_mul_I]
  have hQ0 : ∀ ξ ∈ Q, |ξ i₀| ≤ b₁ := fun ξ hξ => (hξ.1 (by omega)).2.le
  have hQ1 : ∀ ξ ∈ Q, |ξ i₁| ≤ 1 / 4 := fun ξ hξ => (hξ.2 i₁ (by simp [i₁])).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- quadBetaRd properties
    intro β
    have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hB
    have hTermB : ∀ (n : Fin d → ℤ) (ξ : Euc d), ξ ∈ Q →
        ‖quadKernel (2 * Real.pi * ξ i₁ * β n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ ≤
        Real.pi ^ 2 / 8 * |β n| ^ 2 := by
      intro n ξ hξ
      rw [norm_mul, hE1 n ξ, mul_one]
      have hξ1 : (ξ i₁) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ1 ξ hξ) 2
      calc ‖quadKernel (2 * Real.pi * ξ i₁ * β n)‖
          ≤ (2 * Real.pi * ξ i₁ * β n) ^ 2 / 2 := norm_quadKernel_le _
        _ = 2 * Real.pi ^ 2 * (ξ i₁) ^ 2 * |β n| ^ 2 := by rw [sq_abs]; ring
        _ ≤ 2 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ 2 * |β n| ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ1 (by positivity)) (by positivity)
        _ = Real.pi ^ 2 / 8 * |β n| ^ 2 := by ring
    refine ⟨?_, ?_, ?_⟩
    · have hUnif : TendstoUniformlyOn
          (fun (s : Finset (Fin d → ℤ)) (ξ : Euc d) => ∑ n ∈ s,
            quadKernel (2 * Real.pi * ξ i₁ * β n) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))
          (quadBetaRd d hd mu β) atTop Q :=
        tendstoUniformlyOn_tsum (u := fun n => Real.pi ^ 2 / 8 * |β n| ^ 2)
          (hB.summable.mul_left _) hTermB
      refine hUnif.continuousOn (Filter.Eventually.of_forall fun s =>
        continuousOn_finsetSum s fun n _ => ?_).frequently
      refine (Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)
      · unfold quadKernel
        have hProj : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₁ * β n : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₁).continuous).mul continuous_const)
        exact ((Complex.continuous_exp.comp (continuous_const.mul hProj)).sub continuous_const).add
          (continuous_const.mul hProj)
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    · intro ξ _
      unfold quadBetaRd
      have hC : starRingEnd ℂ (∑' n : Fin d → ℤ,
            quadKernel (2 * Real.pi * ξ i₁ * β n) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) =
          ∑' n : Fin d → ℤ, starRingEnd ℂ (quadKernel (2 * Real.pi * ξ i₁ * β n) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) := Complex.conj_tsum _
      refine (tsum_congr fun n => ?_).trans hC.symm
      rw [map_mul, ← quadKernel_neg, ← Complex.exp_conj]
      congr 2
      · dsimp only [i₁]; simp only [PiLp.neg_apply]; ring
      · rw [inner_neg_right]
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg]; ring
    · intro ξ hξ
      have hSumN : Summable (fun n : Fin d → ℤ => ‖quadKernel (2 * Real.pi * ξ i₁ * β n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hTermB n ξ hξ)
          (hB.summable.mul_left _)
      unfold quadBetaRd
      calc ‖∑' n : Fin d → ℤ, quadKernel (2 * Real.pi * ξ i₁ * β n) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖
          ≤ ∑' n : Fin d → ℤ, ‖quadKernel (2 * Real.pi * ξ i₁ * β n) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ :=
            norm_tsum_le_tsum_norm hSumN
        _ ≤ ∑' n : Fin d → ℤ, Real.pi ^ 2 / 8 * |β n| ^ 2 :=
            hSumN.tsum_le_tsum (fun n => hTermB n ξ hξ) (hB.summable.mul_left _)
        _ = Real.pi ^ 2 / 8 * ‖β‖ ^ 2 := by rw [tsum_mul_left, hB.tsum_eq]
  · -- quadOpRd 0 β = 0
    intro β ξ _
    unfold quadOpRd
    simp [quadKernel]
  · -- quadOpRd continuity & Hermitian symmetry
    intro α β
    have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
    obtain ⟨hCS, _⟩ := summable_abs_mul_ell2Zd α β
    have hTerm : ∀ (n : Fin d → ℤ) (ξ : Euc d), ξ ∈ Q →
        ‖(quadKernel (2 * Real.pi * ξ i₀ * α n) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ ≤
        2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β n|) := by
      intro n ξ hξ
      rw [norm_mul, hE1 n ξ, mul_one]
      have h1 : ‖quadKernel (2 * Real.pi * ξ i₀ * α n)‖ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 := by
        have hξ0 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ0 ξ hξ) 2
        calc _ ≤ (2 * Real.pi * ξ i₀ * α n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (by positivity)
      have h2 : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)‖ ≤
          Real.pi ^ 2 * b₁ * (|α n| * |β n|) := by
        rw [norm_mul]
        have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1‖ ≤
            2 * Real.pi * b₁ * |α n| := by
          have hEq : -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ) := by push_cast; ring
          rw [hEq]
          calc _ ≤ |2 * Real.pi * ξ i₀ * α n| := norm_cexp_neg_I_sub_one_le _
            _ = 2 * Real.pi * |ξ i₀| * |α n| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ ≤ 2 * Real.pi * b₁ * |α n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ0 ξ hξ) (by positivity)) (abs_nonneg _)
        have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1‖ ≤
            Real.pi / 2 * |β n| := by
          have hEq : -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₁ * β n : ℝ) : ℂ) := by push_cast; ring
          rw [hEq]
          calc _ ≤ |2 * Real.pi * ξ i₁ * β n| := norm_cexp_neg_I_sub_one_le _
            _ = 2 * Real.pi * |ξ i₁| * |β n| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ ≤ 2 * Real.pi * (1 / 4) * |β n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ1 ξ hξ) (by positivity)) (abs_nonneg _)
            _ = Real.pi / 2 * |β n| := by ring
        calc _ ≤ (2 * Real.pi * b₁ * |α n|) * (Real.pi / 2 * |β n|) :=
              mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
          _ = Real.pi ^ 2 * b₁ * (|α n| * |β n|) := by ring
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    constructor
    · have hUnif : TendstoUniformlyOn
          (fun (s : Finset (Fin d → ℤ)) (ξ : Euc d) => ∑ n ∈ s,
            (quadKernel (2 * Real.pi * ξ i₀ * α n) +
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))
          (quadOpRd d hd mu α β) atTop Q :=
        tendstoUniformlyOn_tsum
          (u := fun n => 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β n|))
          ((hA.summable.mul_left _).add (hCS.mul_left _)) hTerm
      refine hUnif.continuousOn (Filter.Eventually.of_forall fun s =>
        continuousOn_finsetSum s fun n _ => ?_).frequently
      refine (Continuous.continuousOn ?_).mul (Continuous.continuousOn ?_)
      · have hP0 : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₀).continuous).mul continuous_const)
        have hC0 : Continuous (fun ξ : Euc d => (ξ i₀ : ℂ)) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj i₀).continuous
        have hC1 : Continuous (fun ξ : Euc d => (ξ i₁ : ℂ)) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj i₁).continuous
        have hQ : Continuous (fun ξ : Euc d => quadKernel (2 * Real.pi * ξ i₀ * α n)) := by
          unfold quadKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul hP0)).sub continuous_const).add
            (continuous_const.mul hP0)
        exact hQ.add (((Complex.continuous_exp.comp ((continuous_const.mul hC0).mul continuous_const)).sub
            continuous_const).mul
          ((Complex.continuous_exp.comp ((continuous_const.mul hC1).mul continuous_const)).sub continuous_const))
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    · intro ξ _
      unfold quadOpRd
      have hC : starRingEnd ℂ (∑' n : Fin d → ℤ,
            (quadKernel (2 * Real.pi * ξ i₀ * α n) +
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) =
          ∑' n : Fin d → ℤ, starRingEnd ℂ ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) := Complex.conj_tsum _
      refine (tsum_congr fun n => ?_).trans hC.symm
      rw [map_mul, map_add, map_mul, map_sub, map_sub, map_one, ← quadKernel_neg,
        ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_conj]
      congr 1
      · congr 1
        · congr 1; dsimp only [i₀]; simp only [PiLp.neg_apply]; ring
        · congr 1
          · congr 2; dsimp only [i₀]; simp only [PiLp.neg_apply, map_mul, map_neg, map_ofNat,
              Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
          · congr 2; dsimp only [i₁]; simp only [PiLp.neg_apply, map_mul, map_neg, map_ofNat,
              Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
      · congr 1; rw [inner_neg_right]; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.ofReal_neg]; ring
  · -- Lipschitz bound in α
    intro α₁ α₂ β ξ hξ
    have hA1 := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α₁
    have hA2 := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α₂
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA1 hA2
    obtain ⟨hCS1, hLe1⟩ := summable_abs_mul_ell2Zd α₁ (α₁ - α₂)
    obtain ⟨hCS2, hLe2⟩ := summable_abs_mul_ell2Zd α₂ (α₁ - α₂)
    obtain ⟨hCSb, hLeb⟩ := summable_abs_mul_ell2Zd β (α₁ - α₂)
    obtain ⟨hCS1b, _⟩ := summable_abs_mul_ell2Zd α₁ β
    obtain ⟨hCS2b, _⟩ := summable_abs_mul_ell2Zd α₂ β
    have hSumOp : ∀ α : Ell2Zd d, Summable (fun n : Fin d → ℤ =>
        (quadKernel (2 * Real.pi * ξ i₀ * α n) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) := fun α => by
      have hA := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hA
      obtain ⟨hCSab, _⟩ := summable_abs_mul_ell2Zd α β
      refine Summable.of_norm_bounded ((hA.summable.mul_left (2 * Real.pi ^ 2 * b₁ ^ 2)).add
        (hCSab.mul_left (Real.pi ^ 2 * b₁))) fun n => ?_
      rw [norm_mul, hE1 n ξ, mul_one]
      have h1 : ‖quadKernel (2 * Real.pi * ξ i₀ * α n)‖ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 := by
        have hξ0 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ0 ξ hξ) 2
        calc _ ≤ (2 * Real.pi * ξ i₀ * α n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (by positivity)
      have h2 : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)‖ ≤
          Real.pi ^ 2 * b₁ * (|α n| * |β n|) := by
        rw [norm_mul]
        have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1‖ ≤
            2 * Real.pi * b₁ * |α n| := by
          have hEq : -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ) := by push_cast; ring
          rw [hEq]
          calc _ ≤ |2 * Real.pi * ξ i₀ * α n| := norm_cexp_neg_I_sub_one_le _
            _ = 2 * Real.pi * |ξ i₀| * |α n| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ ≤ 2 * Real.pi * b₁ * |α n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ0 ξ hξ) (by positivity)) (abs_nonneg _)
        have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1‖ ≤
            Real.pi / 2 * |β n| := by
          have hEq : -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₁ * β n : ℝ) : ℂ) := by push_cast; ring
          rw [hEq]
          calc _ ≤ |2 * Real.pi * ξ i₁ * β n| := norm_cexp_neg_I_sub_one_le _
            _ = 2 * Real.pi * |ξ i₁| * |β n| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ ≤ 2 * Real.pi * (1 / 4) * |β n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ1 ξ hξ) (by positivity)) (abs_nonneg _)
            _ = Real.pi / 2 * |β n| := by ring
        calc _ ≤ (2 * Real.pi * b₁ * |α n|) * (Real.pi / 2 * |β n|) :=
              mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
          _ = Real.pi ^ 2 * b₁ * (|α n| * |β n|) := by ring
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    unfold quadOpRd
    rw [← (hSumOp α₁).tsum_sub (hSumOp α₂)]
    let maj : (Fin d → ℤ) → ℝ := fun n =>
      2 * Real.pi ^ 2 * b₁ ^ 2 * (|α₁ n| * |(α₁ - α₂) n| + |α₂ n| * |(α₁ - α₂) n|) +
        Real.pi ^ 2 * b₁ * (|β n| * |(α₁ - α₂) n|)
    have hMaj : Summable maj := ((hCS1.add hCS2).mul_left _).add (hCSb.mul_left _)
    have hTermDiff : ∀ n : Fin d → ℤ,
        ‖(quadKernel (2 * Real.pi * ξ i₀ * α₁ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)) -
          (quadKernel (2 * Real.pi * ξ i₀ * α₂ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ ≤ maj n := by
      intro n
      rw [← sub_mul, norm_mul, hE1 n ξ, mul_one]
      have hSplit : (quadKernel (2 * Real.pi * ξ i₀ * α₁ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) -
          (quadKernel (2 * Real.pi * ξ i₀ * α₂ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) =
          (quadKernel (2 * Real.pi * ξ i₀ * α₁ n) - quadKernel (2 * Real.pi * ξ i₀ * α₂ n)) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ))) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1) := by ring
      rw [hSplit]
      have hQ := norm_quadKernel_sub_le (2 * Real.pi * ξ i₀ * α₁ n) (2 * Real.pi * ξ i₀ * α₂ n)
      have hQ' : ‖quadKernel (2 * Real.pi * ξ i₀ * α₁ n) - quadKernel (2 * Real.pi * ξ i₀ * α₂ n)‖ ≤
          2 * Real.pi ^ 2 * b₁ ^ 2 * (|α₁ n| * |(α₁ - α₂) n| + |α₂ n| * |(α₁ - α₂) n|) := by
        have h1 : |2 * Real.pi * ξ i₀ * α₁ n| = 2 * Real.pi * |ξ i₀| * |α₁ n| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h2 : |2 * Real.pi * ξ i₀ * α₂ n| = 2 * Real.pi * |ξ i₀| * |α₂ n| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h3 : |2 * Real.pi * ξ i₀ * α₁ n - 2 * Real.pi * ξ i₀ * α₂ n| =
            2 * Real.pi * |ξ i₀| * |(α₁ - α₂) n| := by
          rw [show 2 * Real.pi * ξ i₀ * α₁ n - 2 * Real.pi * ξ i₀ * α₂ n =
              2 * Real.pi * ξ i₀ * (α₁ n - α₂ n) by ring,
            abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; rfl
        rw [h1, h2, h3] at hQ
        have hsq : |ξ i₀| * |ξ i₀| = (ξ i₀) ^ 2 := by rw [← sq, sq_abs]
        have hξ2 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ0 ξ hξ) 2
        calc _ ≤ (2 * Real.pi * |ξ i₀| * |α₁ n| + 2 * Real.pi * |ξ i₀| * |α₂ n|) / 2 *
              (2 * Real.pi * |ξ i₀| * |(α₁ - α₂) n|) := hQ
          _ = 2 * Real.pi ^ 2 * (|ξ i₀| * |ξ i₀|) * (|α₁ n| * |(α₁ - α₂) n| + |α₂ n| * |(α₁ - α₂) n|) := by ring
          _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * (|α₁ n| * |(α₁ - α₂) n| + |α₂ n| * |(α₁ - α₂) n|) := by rw [hsq]
          _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * (|α₁ n| * |(α₁ - α₂) n| + |α₂ n| * |(α₁ - α₂) n|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2 (by positivity)) (by positivity)
      have hCross : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ))) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)‖ ≤
          Real.pi ^ 2 * b₁ * (|β n| * |(α₁ - α₂) n|) := by
        rw [norm_mul]
        have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ))‖ ≤
            2 * Real.pi * b₁ * |(α₁ - α₂) n| := by
          have hE1' : -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₀ * α₁ n : ℝ) : ℂ) := by push_cast; ring
          have hE2' : -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₀ * α₂ n : ℝ) : ℂ) := by push_cast; ring
          rw [hE1', hE2']
          calc _ ≤ |2 * Real.pi * ξ i₀ * α₁ n - 2 * Real.pi * ξ i₀ * α₂ n| :=
                norm_cexp_neg_I_sub_cexp_le _ _
            _ = 2 * Real.pi * |ξ i₀| * |(α₁ - α₂) n| := by
                rw [show 2 * Real.pi * ξ i₀ * α₁ n - 2 * Real.pi * ξ i₀ * α₂ n =
                    2 * Real.pi * ξ i₀ * (α₁ n - α₂ n) by ring,
                  abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; rfl
            _ ≤ 2 * Real.pi * b₁ * |(α₁ - α₂) n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ0 ξ hξ) (by positivity)) (abs_nonneg _)
        have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1‖ ≤
            Real.pi / 2 * |β n| := by
          have hEq : -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ) =
              -Complex.I * ((2 * Real.pi * ξ i₁ * β n : ℝ) : ℂ) := by push_cast; ring
          rw [hEq]
          calc _ ≤ |2 * Real.pi * ξ i₁ * β n| := norm_cexp_neg_I_sub_one_le _
            _ = 2 * Real.pi * |ξ i₁| * |β n| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            _ ≤ 2 * Real.pi * (1 / 4) * |β n| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ1 ξ hξ) (by positivity)) (abs_nonneg _)
            _ = Real.pi / 2 * |β n| := by ring
        calc _ ≤ (2 * Real.pi * b₁ * |(α₁ - α₂) n|) * (Real.pi / 2 * |β n|) :=
              mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
          _ = Real.pi ^ 2 * b₁ * (|β n| * |(α₁ - α₂) n|) := by ring
      exact le_trans (norm_add_le _ _) (add_le_add hQ' hCross)
    have hSumNorm : Summable (fun n : Fin d → ℤ =>
        ‖(quadKernel (2 * Real.pi * ξ i₀ * α₁ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₁ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)) -
          (quadKernel (2 * Real.pi * ξ i₀ * α₂ n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α₂ n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTermDiff hMaj
    calc ‖∑' n, _‖
        ≤ ∑' n, ‖_‖ := norm_tsum_le_tsum_norm hSumNorm
      _ ≤ ∑' n, maj n := hSumNorm.tsum_le_tsum hTermDiff hMaj
      _ = 2 * Real.pi ^ 2 * b₁ ^ 2 * ((∑' n, |α₁ n| * |(α₁ - α₂) n|) + (∑' n, |α₂ n| * |(α₁ - α₂) n|)) +
            Real.pi ^ 2 * b₁ * (∑' n, |β n| * |(α₁ - α₂) n|) := by
          dsimp only [maj]
          rw [((hCS1.add hCS2).mul_left _).tsum_add (hCSb.mul_left _),
            tsum_mul_left, tsum_mul_left, hCS1.tsum_add hCS2]
      _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * (‖α₁‖ * ‖α₁ - α₂‖ + ‖α₂‖ * ‖α₁ - α₂‖) +
            Real.pi ^ 2 * b₁ * (‖β‖ * ‖α₁ - α₂‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hLe1 hLe2) (by positivity))
            (mul_le_mul_of_nonneg_left hLeb (by positivity))
      _ = (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖α₁‖ + ‖α₂‖) + Real.pi ^ 2 * b₁ * ‖β‖) * ‖α₁ - α₂‖ := by ring

/-- Lift `G_β` and `Q_d(α; β₂)` into `H_Q = hermL2SubmoduleRd d a₁ b₁` with norm and Lipschitz bounds. -/
private lemma lift_Gbeta_and_QLp_Rd
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ C_tot ε₀ : ℝ) (lam₁ : ℤ → ℝ)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (_hC_pos : 0 < C_tot) (hε₀ : 0 < ε₀)
    (Aadj : Ell2Zd d →L[ℝ] Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)))
    (hAadjMem : ∀ α : Ell2Zd d, Aadj α ∈ HermL2Rd d (axisSlab d a₁ b₁))
    (hAadjNorm : ∀ α : Ell2Zd d, ‖Aadj α‖ ≤ Real.sqrt C_tot * ‖α‖)
    (β₂ : Ell2Zd d) (hβNorm : ‖β₂‖ < ε₀) :
    let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
    let Q := axisSlab d a₁ b₁
    let H := hermL2SubmoduleRd d a₁ b₁
    let svQ : ℝ := Real.sqrt (volume Q).toReal + 1
    ∃ (Gβ : H) (QLp : Ell2Zd d → H),
      ‖Gβ‖ ≤ (Real.pi / 2) * Real.sqrt C_tot * ε₀ + svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2 ∧
      QLp 0 = 0 ∧
      (∀ α₁ α₂ : Ell2Zd d,
        ‖QLp α₁ - QLp α₂‖ ≤
          svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖α₁‖ + ‖α₂‖) + Real.pi ^ 2 * b₁ * ‖β₂‖) * ‖α₁ - α₂‖) ∧
      (∀ᵐ (ξ : Euc d) ∂(volume.restrict Q),
        (Gβ.1 : Euc d → ℂ) ξ =
          (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ +
            quadBetaRd d hd (prodPoint d lam₁) β₂ ξ) ∧
      (∀ α : Ell2Zd d, ∀ᵐ (ξ : Euc d) ∂(volume.restrict Q),
        ((QLp α).1 : Euc d → ℂ) ξ = quadOpRd d hd (prodPoint d lam₁) α β₂ ξ) := by
  have hd1 : 1 ≤ d := by omega
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  set i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  let Q := axisSlab d a₁ b₁
  have hMeasQ : MeasurableSet Q := measurableSet_axisSlab d a₁ b₁
  have hFinQ : volume Q < ⊤ := volume_axisSlab_lt_top hd1 a₁ b₁
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hFinQ⟩
  set volQ : ℝ := (volume Q).toReal
  have hVolQ0 : 0 ≤ volQ := ENNReal.toReal_nonneg
  set svQ : ℝ := Real.sqrt volQ + 1
  have hsvQ : 0 < svQ := by dsimp only [svQ]; linarith [Real.sqrt_nonneg volQ]
  have hVolLe : volQ ≤ svQ ^ 2 := by
    have hSv : svQ = Real.sqrt volQ + 1 := rfl
    have hSqV := Real.sq_sqrt hVolQ0
    have hRt := Real.sqrt_nonneg volQ
    nlinarith only [hSv, hSqV, hRt]
  let H := hermL2SubmoduleRd d a₁ b₁
  have hMP := measurePreserving_neg_axisSlab d a₁ b₁
  obtain ⟨hQBProps, hQ0, hQContHerm, hQLip⟩ := quad_ops_Rd_props d hd a₁ b₁ ha₁ hab₁ (prodPoint d lam₁)
  -- Linear part of G_β
  have hLinβMem : MemLp (fun ξ : Euc d => (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ)
      2 (volume.restrict Q) := by
    refine ((Lp.memLp (Aadj β₂)).norm.const_mul (Real.pi / 2)).mono'
      ((continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i₁).continuous)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (Aadj β₂)))
      ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Real.norm_eq_abs, mul_one]
    have h1 : |ξ i₁| ≤ 1 / 4 := (hξ.2 i₁ (by simp [i₁])).le
    exact mul_le_mul_of_nonneg_right (by nlinarith only [h1, Real.pi_pos]) (norm_nonneg _)
  let linβLp : Lp ℂ 2 (volume.restrict Q) :=
    hLinβMem.toLp (fun ξ => (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ)
  have hLinβInH : linβLp ∈ H := by
    show ∀ᵐ ξ ∂(volume.restrict Q), (linβLp : Euc d → ℂ) (-ξ) = starRingEnd ℂ ((linβLp : Euc d → ℂ) ξ)
    filter_upwards [hLinβMem.coeFn_toLp, hMP.quasiMeasurePreserving.ae hLinβMem.coeFn_toLp,
      hAadjMem β₂] with ξ h1 h2 h3
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, h3, map_mul]
    congr 1
    simp only [PiLp.neg_apply, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]; ring
  have hLinβNorm : ‖linβLp‖ ≤ (Real.pi / 2) * Real.sqrt C_tot * ε₀ := by
    have hSq : ‖linβLp‖ ^ 2 ≤ ((Real.pi / 2) * ‖Aadj β₂‖) ^ 2 := by
      rw [lp_norm_sq_eq_integral linβLp, mul_pow, lp_norm_sq_eq_integral (Aadj β₂), ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp linβLp).norm.integrable_sq
        ((Lp.memLp (Aadj β₂)).norm.integrable_sq.const_mul _) ?_
      filter_upwards [hLinβMem.coeFn_toLp, ae_restrict_mem hMeasQ] with ξ hξ hξQ
      rw [hξ, norm_mul, mul_pow]
      have h1 : ‖-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)‖ ≤ Real.pi / 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Real.norm_eq_abs, mul_one]
        have hξ1 := (hξQ.2 i₁ (by simp [i₁])).le
        nlinarith only [hξ1, Real.pi_pos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
    have h1 : ‖linβLp‖ ≤ (Real.pi / 2) * ‖Aadj β₂‖ := by
      nlinarith only [hSq, norm_nonneg linβLp, mul_nonneg (by positivity : 0 ≤ Real.pi / 2) (norm_nonneg (Aadj β₂))]
    calc _ ≤ (Real.pi / 2) * (Real.sqrt C_tot * ‖β₂‖) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (hAadjNorm β₂) (by positivity))
      _ ≤ (Real.pi / 2) * (Real.sqrt C_tot * ε₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβNorm.le (Real.sqrt_nonneg _)) (by positivity)
      _ = (Real.pi / 2) * Real.sqrt C_tot * ε₀ := by ring
  -- Quadratic part of G_β
  have hQBMem : MemLp (quadBetaRd d hd (prodPoint d lam₁) β₂) 2 (volume.restrict Q) :=
    MemLp.of_bound ((hQBProps β₂).1.aestronglyMeasurable hMeasQ) (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2)
      ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall (hQBProps β₂).2.2))
  let qbLp : Lp ℂ 2 (volume.restrict Q) := hQBMem.toLp (quadBetaRd d hd (prodPoint d lam₁) β₂)
  have hQBInH : qbLp ∈ H := by
    show ∀ᵐ ξ ∂(volume.restrict Q), (qbLp : Euc d → ℂ) (-ξ) = starRingEnd ℂ ((qbLp : Euc d → ℂ) ξ)
    filter_upwards [hQBMem.coeFn_toLp, hMP.quasiMeasurePreserving.ae hQBMem.coeFn_toLp,
      ae_restrict_mem hMeasQ] with ξ h1 h2 hξQ
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, (hQBProps β₂).2.1 ξ hξQ]
  have hQBNorm : ‖qbLp‖ ≤ svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2 := by
    have hSq : ‖qbLp‖ ^ 2 ≤ (svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2) ^ 2 := by
      rw [lp_norm_sq_eq_integral qbLp]
      have h1 : (∫ ξ in Q, ‖(qbLp : Euc d → ℂ) ξ‖ ^ 2) ≤ ∫ _ in Q, (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2) ^ 2 := by
        refine integral_mono_ae (Lp.memLp qbLp).norm.integrable_sq (integrableOn_const (hs := hFinQ.ne)) ?_
        filter_upwards [hQBMem.coeFn_toLp, ae_restrict_mem hMeasQ] with ξ hξ hξQ
        rw [hξ]; exact pow_le_pow_left₀ (norm_nonneg _) ((hQBProps β₂).2.2 ξ hξQ) 2
      have hConst : (∫ _ in Q, (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2) ^ 2) = volQ * (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [hConst] at h1
      have hBnd : ‖β₂‖ ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβNorm.le 2
      have h2 : (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2) ^ 2 ≤ (Real.pi ^ 2 / 8 * ε₀ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hBnd (by positivity)) 2
      calc _ ≤ volQ * (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2) ^ 2 := h1
        _ ≤ svQ ^ 2 * (Real.pi ^ 2 / 8 * ε₀ ^ 2) ^ 2 := mul_le_mul hVolLe h2 (sq_nonneg _) (sq_nonneg _)
        _ = (svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2) ^ 2 := by ring
    nlinarith only [hSq, norm_nonneg qbLp, show 0 ≤ svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2 by positivity]
  let GβLin : H := ⟨linβLp, hLinβInH⟩
  let GβQ : H := ⟨qbLp, hQBInH⟩
  let Gβ : H := GβLin + GβQ
  -- Lift quadOpRd α β₂ into H
  have hQdMem : ∀ α : Ell2Zd d, MemLp (quadOpRd d hd (prodPoint d lam₁) α β₂) 2 (volume.restrict Q) := fun α => by
    refine MemLp.of_bound ((hQContHerm α β₂).1.aestronglyMeasurable hMeasQ)
      ((2 * Real.pi ^ 2 * b₁ ^ 2 * ‖α‖ + Real.pi ^ 2 * b₁ * ‖β₂‖) * ‖α‖)
      ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
    have h := hQLip α 0 β₂ ξ hξ
    rw [hQ0 β₂ ξ hξ, sub_zero, norm_zero, add_zero, sub_zero] at h
    exact h
  have hQdInH : ∀ α : Ell2Zd d, (hQdMem α).toLp (quadOpRd d hd (prodPoint d lam₁) α β₂) ∈ H := fun α => by
    show ∀ᵐ ξ ∂(volume.restrict Q),
      (((hQdMem α).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) (-ξ) =
        starRingEnd ℂ ((((hQdMem α).toLp _ : Lp ℂ 2 _) : Euc d → ℂ) ξ)
    filter_upwards [(hQdMem α).coeFn_toLp, hMP.quasiMeasurePreserving.ae (hQdMem α).coeFn_toLp,
      ae_restrict_mem hMeasQ] with ξ h1 h2 hξQ
    simp only [MeasurableEquiv.neg_apply] at h2
    rw [h1, h2, (hQContHerm α β₂).2 ξ hξQ]
  let QLp : Ell2Zd d → H := fun α => ⟨(hQdMem α).toLp (quadOpRd d hd (prodPoint d lam₁) α β₂), hQdInH α⟩
  refine ⟨Gβ, QLp, le_trans (norm_add_le GβLin GβQ) (add_le_add hLinβNorm hQBNorm), ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change ((hQdMem 0).toLp (quadOpRd d hd (prodPoint d lam₁) 0 β₂) : Lp ℂ 2 (volume.restrict Q)) = 0
    rw [Lp.ext_iff]
    filter_upwards [(hQdMem 0).coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict Q),
      ae_restrict_mem hMeasQ] with ξ h1 h2 hξQ
    rw [h1, h2, Pi.zero_apply, hQ0 β₂ ξ hξQ]
  · intro α₁ α₂
    set L := (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖α₁‖ + ‖α₂‖) + Real.pi ^ 2 * b₁ * ‖β₂‖) * ‖α₁ - α₂‖
    have hL0 : 0 ≤ L := by dsimp only [L]; positivity
    let q₁ : Lp ℂ 2 (volume.restrict Q) := (hQdMem α₁).toLp (quadOpRd d hd (prodPoint d lam₁) α₁ β₂)
    let q₂ : Lp ℂ 2 (volume.restrict Q) := (hQdMem α₂).toLp (quadOpRd d hd (prodPoint d lam₁) α₂ β₂)
    have hSq : ‖q₁ - q₂‖ ^ 2 ≤ (svQ * L) ^ 2 := by
      rw [lp_norm_sq_eq_integral (q₁ - q₂)]
      have h1 : (∫ ξ in Q, ‖((q₁ - q₂ : Lp ℂ 2 (volume.restrict Q)) : Euc d → ℂ) ξ‖ ^ 2) ≤
          ∫ _ in Q, L ^ 2 := by
        refine integral_mono_ae (Lp.memLp (q₁ - q₂)).norm.integrable_sq (integrableOn_const (hs := hFinQ.ne)) ?_
        filter_upwards [Lp.coeFn_sub q₁ q₂, (hQdMem α₁).coeFn_toLp, (hQdMem α₂).coeFn_toLp,
          ae_restrict_mem hMeasQ] with ξ e1 e2 e3 hξQ
        rw [e1, Pi.sub_apply]
        change ‖(q₁ : Euc d → ℂ) ξ - (q₂ : Euc d → ℂ) ξ‖ ^ 2 ≤ L ^ 2
        rw [e2, e3]
        exact pow_le_pow_left₀ (norm_nonneg _) (hQLip α₁ α₂ β₂ ξ hξQ) 2
      have hConst : (∫ _ in Q, L ^ 2) = volQ * L ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [hConst] at h1
      calc _ ≤ volQ * L ^ 2 := h1
        _ ≤ svQ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hVolLe (sq_nonneg _)
        _ = (svQ * L) ^ 2 := by ring
    have hRes : ‖q₁ - q₂‖ ≤ svQ * L := by
      nlinarith only [hSq, norm_nonneg (q₁ - q₂), mul_nonneg hsvQ.le hL0]
    change ‖q₁ - q₂‖ ≤ _
    dsimp only [L] at hRes; linarith only [hRes]
  · filter_upwards [Lp.coeFn_add linβLp qbLp, hLinβMem.coeFn_toLp, hQBMem.coeFn_toLp] with ξ h1 h2 h3
    change ((linβLp + qbLp : Lp ℂ 2 (volume.restrict Q)) : Euc d → ℂ) ξ = _
    rw [h1, Pi.add_apply, h2, h3]
  · intro α; exact (hQdMem α).coeFn_toLp

/-- Abstract Banach `1/2`-contraction fixed-point helper on a closed ball `closedBall 0 r_d ⊆ H`. -/
private lemma banach_ball_fixed_point
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {r_d : ℝ} (hr_d : 0 < r_d) (T : H → H)
    (hT0 : ‖T 0‖ ≤ r_d / 2)
    (hTLip : ∀ y z : H, y ∈ Metric.closedBall (0 : H) r_d → z ∈ Metric.closedBall (0 : H) r_d →
      ‖T y - T z‖ ≤ (1 / 2 : ℝ) * ‖y - z‖) :
    ∃ yStar : H, ‖yStar‖ ≤ r_d ∧ T yStar = yStar := by
  have hTMaps : MapsTo T (Metric.closedBall (0 : H) r_d) (Metric.closedBall (0 : H) r_d) := by
    intro y hy
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hStep := hTLip y 0 (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      (by simp [Metric.mem_closedBall, hr_d.le])
    rw [sub_zero] at hStep
    calc ‖T y‖ = ‖(T y - T 0) + T 0‖ := by congr 1; abel
      _ ≤ ‖T y - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖y‖ + r_d / 2 := by linarith only [hStep, hT0]
      _ ≤ (1 / 2 : ℝ) * r_d + r_d / 2 := by linarith only [hy]
      _ = r_d := by ring
  let Ball := Metric.closedBall (0 : H) r_d
  have : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty Ball := ⟨⟨0, by simp [Ball, Metric.mem_closedBall, hr_d.le]⟩⟩
  let TB : Ball → Ball := fun y => ⟨T y.1, hTMaps y.2⟩
  have hContr : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    change dist (T y.1) (T z.1) ≤ (1 / 2 : ℝ) * dist y.1 z.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hTLip y.1 z.1 y.2 z.2
  let yStarB : Ball := ContractingWith.fixedPoint TB hContr
  refine ⟨yStarB.1, ?_, congrArg Subtype.val hContr.fixedPoint_isFixedPt⟩
  have hy : yStarB.1 ∈ Metric.closedBall (0 : H) r_d := yStarB.2
  rwa [Metric.mem_closedBall, dist_zero_right] at hy

/-- **Step 3 of Theorem 4(2):** Given `lam₁` with gaps in `[g_min, g_max]` and `2 b₁ g_max < 1`,
constructs Sidon seed `β₂` and compensating Banach shift `α` in `ℓ²(ℤ^d; ℝ)` solving the exact
nonlinear cancellation equation in `H_Q`, with `‖α‖ + ‖β₂‖ < (1 / 4) min g_min 1`. -/
theorem banach_contraction_Rd
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ g_min g_max : ℝ) (lam₁ : ℤ → ℝ)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hg_min : 0 < g_min) (hg_le : g_min ≤ g_max)
    (h2bg : 2 * b₁ * g_max < 1)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max) :
    let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
    let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
    let Q := axisSlab d a₁ b₁
    ∃ (Aadj : Ell2Zd d →L[ℝ] Lp ℂ 2 (volume.restrict Q))
      (α β₂ : Ell2Zd d),
      (∀ (γ : Ell2Zd d) (h : Lp ℂ 2 (volume.restrict Q)), h ∈ HermL2Rd d Q →
        (∫ ξ in Q, (Aadj γ : Euc d → ℂ) ξ * starRingEnd ℂ (h ξ)) =
          ∑' n : Fin d → ℤ, (γ n : ℂ) * starRingEnd ℂ (sampleCoordRd d Q (prodPoint d lam₁) h n)) ∧
      ‖α‖ + ‖β₂‖ < (1 / 4) * min g_min 1 ∧
      Function.Injective (fun n : Fin d → ℤ => (n i₁ : ℝ) + β₂ n) ∧
      (∀ n₁ n₂ n₃ n₄ : Fin d → ℤ,
        ((n₁ i₁ : ℝ) + β₂ n₁) + ((n₄ i₁ : ℝ) + β₂ n₄) =
          ((n₂ i₁ : ℝ) + β₂ n₂) + ((n₃ i₁ : ℝ) + β₂ n₃) →
        (n₁ = n₂ ∧ n₄ = n₃) ∨ (n₁ = n₃ ∧ n₄ = n₂)) ∧
      (∀ᵐ (ξ : Euc d) ∂(volume.restrict Q),
        (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ +
        (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ +
        quadBetaRd d hd (prodPoint d lam₁) β₂ ξ +
        quadOpRd d hd (prodPoint d lam₁) α β₂ ξ = 0) := by
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  let Q := axisSlab d a₁ b₁
  let svQ : ℝ := Real.sqrt (volume Q).toReal + 1
  have hsvQ : 0 < svQ := by dsimp only [svQ]; linarith [Real.sqrt_nonneg (volume Q).toReal]
  obtain ⟨hc_pos, hc_le_C, Aadj, R_d, hAadjMem, hAadjNorm, hAadjInner, hRProp⟩ :=
    tensor_frame_and_right_inverse_Rd d hd a₁ b₁ g_min g_max lam₁ ha₁ hab₁ hg_min hg_le h2bg hGap
  let c_tot : ℝ := (1 / g_max) * (1 - 2 * b₁ * g_max) ^ 2 * ((1 : ℝ) / 4) ^ (d - 1)
  let C_tot : ℝ := (1 / g_min) * (1 + 2 * b₁ * g_max) ^ 2 * ((9 : ℝ) / 4) ^ (d - 1)
  have hC_pos : 0 < C_tot := lt_of_lt_of_le hc_pos hc_le_C
  let CR : ℝ := 1 / (2 * Real.pi * a₁ * Real.sqrt c_tot)
  have hCR : 0 < CR := by dsimp only [CR]; positivity
  let s0 : ℝ := min g_min 1
  have hs0 : 0 < s0 := lt_min hg_min zero_lt_one
  let r_d : ℝ := min (s0 / (16 * CR)) (1 / (16 * svQ * (2 * Real.pi ^ 2 * b₁ ^ 2) * CR ^ 2))
  have hr_d : 0 < r_d := lt_min (by positivity) (by positivity)
  let K_G : ℝ := (Real.pi / 2) * Real.sqrt C_tot + svQ * (Real.pi ^ 2 / 8)
  have hKG : 0 < K_G := by dsimp only [K_G]; positivity
  let ε₀ : ℝ := min (min (s0 / 16) 1) (min (1 / (8 * svQ * Real.pi ^ 2 * b₁ * CR)) (r_d / (2 * K_G)))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by positivity) zero_lt_one) (lt_min (by positivity) (by positivity))
  -- Step 2: Sidon seed β₂ with ‖β₂‖ < ε₀
  obtain ⟨β₂fun, hβSum, hβSqLt, _, hβInj, hβSidon⟩ := exists_sidon_seed d hd ε₀ hε₀
  have hβMem : Memℓp β₂fun 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact hβSum
  let β₂ : Ell2Zd d := ⟨β₂fun, hβMem⟩
  have hβNorm : ‖β₂‖ < ε₀ := by
    have hHas := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β₂
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hHas
    have hSq : ‖β₂‖ ^ 2 < ε₀ ^ 2 := by rwa [← hHas.tsum_eq]
    nlinarith only [hSq, norm_nonneg β₂, hε₀]
  let H := hermL2SubmoduleRd d a₁ b₁
  have : CompleteSpace H := (isClosed_hermL2SubmoduleRd d a₁ b₁).completeSpace_coe
  obtain ⟨Gβ, QLp, hGβBnd, hQLp0, hQLpLip, hGβAe, hQLpAe⟩ :=
    lift_Gbeta_and_QLp_Rd d hd a₁ b₁ C_tot ε₀ lam₁ ha₁ hab₁ hC_pos hε₀ Aadj hAadjMem hAadjNorm β₂ hβNorm
  have hGβNorm : ‖Gβ‖ ≤ r_d / 2 := by
    have hε1 : ε₀ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεG : ε₀ ≤ r_d / (2 * K_G) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hSqLe : ε₀ ^ 2 ≤ ε₀ := by nlinarith only [hε₀, hε1]
    calc ‖Gβ‖ ≤ (Real.pi / 2) * Real.sqrt C_tot * ε₀ + svQ * (Real.pi ^ 2 / 8) * ε₀ ^ 2 := hGβBnd
      _ ≤ (Real.pi / 2) * Real.sqrt C_tot * ε₀ + svQ * (Real.pi ^ 2 / 8) * ε₀ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hSqLe (by positivity))
      _ = K_G * ε₀ := by dsimp only [K_G]; ring
      _ ≤ K_G * (r_d / (2 * K_G)) := mul_le_mul_of_nonneg_left hεG hKG.le
      _ = r_d / 2 := by field_simp [ne_of_gt hKG]
  -- Banach 1/2-contraction T(y) = -Gβ - QLp (R_d y.1) on closedBall 0 r_d ⊆ H
  let T : H → H := fun y => -Gβ - QLp (R_d y.1)
  have hRBound : ∀ y : H, ‖R_d y.1‖ ≤ CR * ‖y‖ := fun y => (hRProp y.1 y.2).2
  have hT0Norm : ‖T 0‖ ≤ r_d / 2 := by
    have hT0 : T 0 = -Gβ := by
      dsimp only [T]; have hR0 : R_d (0 : H).1 = 0 := map_zero R_d; rw [hR0, hQLp0, sub_zero]
    rw [hT0, norm_neg]; exact hGβNorm
  have hTLip : ∀ y z : H, y ∈ Metric.closedBall (0 : H) r_d → z ∈ Metric.closedBall (0 : H) r_d →
      ‖T y - T z‖ ≤ (1 / 2 : ℝ) * ‖y - z‖ := by
    intro y z hy hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hy hz
    have hSub : T y - T z = -(QLp (R_d y.1) - QLp (R_d z.1)) := by dsimp only [T]; abel
    rw [hSub, norm_neg]
    have hDiff : R_d y.1 - R_d z.1 = R_d (y - z).1 := (map_sub R_d y.1 z.1).symm
    have h1 : ‖R_d y.1‖ ≤ CR * r_d := le_trans (hRBound y) (mul_le_mul_of_nonneg_left hy hCR.le)
    have h2 : ‖R_d z.1‖ ≤ CR * r_d := le_trans (hRBound z) (mul_le_mul_of_nonneg_left hz hCR.le)
    have h3 : ‖R_d y.1 - R_d z.1‖ ≤ CR * ‖y - z‖ := by rw [hDiff]; exact hRBound (y - z)
    have hTerm1 : svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖R_d y.1‖ + ‖R_d z.1‖)) * CR ≤ 1 / 4 := by
      have hr2 : r_d ≤ 1 / (16 * svQ * (2 * Real.pi ^ 2 * b₁ ^ 2) * CR ^ 2) := min_le_right _ _
      calc svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖R_d y.1‖ + ‖R_d z.1‖)) * CR
          ≤ svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (CR * r_d + CR * r_d)) * CR := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) hsvQ.le) hCR.le
        _ = (2 * svQ * (2 * Real.pi ^ 2 * b₁ ^ 2) * CR ^ 2) * r_d := by ring
        _ ≤ (2 * svQ * (2 * Real.pi ^ 2 * b₁ ^ 2) * CR ^ 2) *
              (1 / (16 * svQ * (2 * Real.pi ^ 2 * b₁ ^ 2) * CR ^ 2)) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = 1 / 8 := by rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
        _ ≤ 1 / 4 := by norm_num
    have hTerm2 : svQ * (Real.pi ^ 2 * b₁ * ‖β₂‖) * CR ≤ 1 / 4 := by
      have hε2 : ε₀ ≤ 1 / (8 * svQ * Real.pi ^ 2 * b₁ * CR) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      calc svQ * (Real.pi ^ 2 * b₁ * ‖β₂‖) * CR
          ≤ svQ * (Real.pi ^ 2 * b₁ * ε₀) * CR :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hβNorm.le (by positivity)) hsvQ.le) hCR.le
        _ = (svQ * Real.pi ^ 2 * b₁ * CR) * ε₀ := by ring
        _ ≤ (svQ * Real.pi ^ 2 * b₁ * CR) * (1 / (8 * svQ * Real.pi ^ 2 * b₁ * CR)) :=
            mul_le_mul_of_nonneg_left hε2 (by positivity)
        _ = 1 / 8 := by rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
        _ ≤ 1 / 4 := by norm_num
    calc ‖QLp (R_d y.1) - QLp (R_d z.1)‖
        ≤ svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖R_d y.1‖ + ‖R_d z.1‖) + Real.pi ^ 2 * b₁ * ‖β₂‖) *
            ‖R_d y.1 - R_d z.1‖ := hQLpLip _ _
      _ ≤ svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖R_d y.1‖ + ‖R_d z.1‖) + Real.pi ^ 2 * b₁ * ‖β₂‖) *
            (CR * ‖y - z‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (svQ * (2 * Real.pi ^ 2 * b₁ ^ 2 * (‖R_d y.1‖ + ‖R_d z.1‖)) * CR +
            svQ * (Real.pi ^ 2 * b₁ * ‖β₂‖) * CR) * ‖y - z‖ := by ring
      _ ≤ (1 / 4 + 1 / 4) * ‖y - z‖ := mul_le_mul_of_nonneg_right (add_le_add hTerm1 hTerm2) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖y - z‖ := by ring
  obtain ⟨yStar, hyNorm, hyFix⟩ := banach_ball_fixed_point hr_d T hT0Norm hTLip
  let α : Ell2Zd d := R_d yStar.1
  have hαNorm : ‖α‖ ≤ s0 / 16 := by
    have hr1 : r_d ≤ s0 / (16 * CR) := min_le_left _ _
    calc ‖α‖ ≤ CR * ‖yStar‖ := hRBound yStar
      _ ≤ CR * r_d := mul_le_mul_of_nonneg_left hyNorm hCR.le
      _ ≤ CR * (s0 / (16 * CR)) := mul_le_mul_of_nonneg_left hr1 hCR.le
      _ = s0 / 16 := by field_simp [ne_of_gt hCR]
  have hSumNorm : ‖α‖ + ‖β₂‖ < (1 / 4) * min g_min 1 := by
    have hεS : ε₀ ≤ s0 / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
    have : ‖β₂‖ < s0 / 16 := lt_of_lt_of_le hβNorm hεS
    dsimp only [s0] at hαNorm this ⊢
    linarith only [hαNorm, this, hs0]
  refine ⟨Aadj, α, β₂, hAadjInner, hSumNorm, hβInj, hβSidon, ?_⟩
  have hLα : ∀ᵐ (ξ : Euc d) ∂(volume.restrict Q),
      (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ = (yStar.1 : Euc d → ℂ) ξ :=
    (hRProp yStar.1 yStar.2).1
  have hEqLp : yStar.1 + Gβ.1 + (QLp α).1 = 0 := by
    have h1 : yStar + Gβ + QLp α = 0 := by
      have hF : -Gβ - QLp α = yStar := hyFix
      calc yStar + Gβ + QLp α = (-Gβ - QLp α) + Gβ + QLp α := by rw [hF]
        _ = 0 := by abel
    exact congrArg Subtype.val h1
  filter_upwards [hLα, Lp.ext_iff.mp hEqLp,
    Lp.coeFn_add (yStar.1 + Gβ.1) (QLp α).1,
    Lp.coeFn_add yStar.1 Gβ.1, hGβAe, hQLpAe α,
    Lp.coeFn_zero ℂ 2 (volume.restrict Q)] with ξ eL e0 eA1 eA2 eG eQd eZ
  rw [eL]
  have hFull : (yStar.1 : Euc d → ℂ) ξ + (Gβ.1 : Euc d → ℂ) ξ + ((QLp α).1 : Euc d → ℂ) ξ = 0 := by
    have h1 : ((yStar.1 + Gβ.1 + (QLp α).1 : Lp ℂ 2 _) : Euc d → ℂ) ξ = 0 := by
      rw [e0, eZ, Pi.zero_apply]
    rw [eA1, Pi.add_apply, eA2, Pi.add_apply] at h1
    exact h1
  rw [eG, eQd] at hFull
  linear_combination hFull

/-! ### Part 5: Step 4 — Fourier Vanishing, Everywhere Schwartz Tiling, and Geometry -/

/-- `d`-dimensional bounded-density tail decay for any function with `‖F u‖ ≤ C / (1 + ‖u‖^{d+2})`. -/
lemma tiles_tail_Rd_of_boundedDensity_decay
    {d : ℕ} (_hd : 1 ≤ d) {Λ : Set (Euc d)} (hBD : BoundedDensityRd d Λ)
    {F : Euc d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ u : Euc d, ‖F u‖ ≤ C / (1 + ‖u‖ ^ (d + 2))) :
    (∀ x : Euc d, Summable (fun y : Λ => ‖F (x - (y : Euc d))‖)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : Euc d,
      (∑' y : {z : Λ // T < ‖(z : Euc d) - x‖}, ‖F (x - (y.1 : Euc d))‖) < ε) ∧
    (∀ K : Set (Euc d), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K,
      (∑' y : {z : Λ // R < ‖(z : Euc d)‖}, ‖F (x - (y.1 : Euc d))‖) < ε) := by
  classical
  obtain ⟨M, hM⟩ := hBD
  -- Count bound in cube {y | ∀ i, |y i - x i| ≤ r} for integer r ≥ 1: covered by (2r + 2)^d unit cubes
  have hCubeCard : ∀ (x : Euc d) (r : ℕ),
      (Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ (r : ℝ)}).Finite ∧
      (Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ (r : ℝ)}).ncard ≤ M * (2 * r + 2) ^ d := by
    intro x r
    let idx : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ) - 1) (r : ℤ)
    have hSub : Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ (r : ℝ)} ⊆
        ⋃ k ∈ idx, Λ ∩ unitCube d (WithLp.toLp 2 fun i => x i + (k i : ℝ)) := by
      intro y ⟨hyΛ, hyCube⟩
      refine Set.mem_biUnion (x := fun i => Int.floor (y i - x i)) ?_ ⟨hyΛ, fun i => ?_⟩
      · simp only [idx, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have habs := abs_le.mp (hyCube i)
        have hfl1 := Int.floor_le (y i - x i)
        have hfl2 := Int.lt_floor_add_one (y i - x i)
        have hLo : (-(r : ℤ) - 1 : ℤ) ≤ Int.floor (y i - x i) := by
          have : (-(r : ℤ) - 1 : ℝ) < (Int.floor (y i - x i) : ℝ) + 1 := by push_cast; linarith
          have h' : (-(r : ℤ) - 1 : ℤ) < Int.floor (y i - x i) + 1 := by exact_mod_cast this
          omega
        have hHi : Int.floor (y i - x i) ≤ (r : ℤ) := by
          have : (Int.floor (y i - x i) : ℝ) ≤ (r : ℝ) := by linarith
          exact_mod_cast this
        exact ⟨hLo, hHi⟩
      · exact ⟨by linarith [Int.floor_le (y i - x i)], by linarith [Int.lt_floor_add_one (y i - x i)]⟩
    have hFinU : (⋃ k ∈ idx, Λ ∩ unitCube d (WithLp.toLp 2 fun i => x i + (k i : ℝ))).Finite :=
      idx.finite_toSet.biUnion fun k _ => (hM _).1
    refine ⟨hFinU.subset hSub, ?_⟩
    have hCardIdx : idx.card = (2 * r + 2) ^ d := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have hUnionCard : (⋃ k ∈ idx, Λ ∩ unitCube d (WithLp.toLp 2 fun i => x i + (k i : ℝ))).ncard ≤
        idx.card * M := by
      clear hSub hFinU hCardIdx
      induction idx using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        calc ((Λ ∩ unitCube d _) ∪ ⋃ k ∈ s, Λ ∩ unitCube d _).ncard
            ≤ (Λ ∩ unitCube d _).ncard + (⋃ k ∈ s, Λ ∩ unitCube d _).ncard := Set.ncard_union_le _ _
          _ ≤ M + s.card * M := add_le_add (hM _).2 ih
          _ = (s.card + 1) * M := by ring
    calc (Λ ∩ _).ncard ≤ (⋃ k ∈ idx, _).ncard := Set.ncard_le_ncard hSub hFinU
      _ ≤ idx.card * M := hUnionCard
      _ = M * (2 * r + 2) ^ d := by rw [hCardIdx, mul_comm]
  -- Shell bound for N ≥ 1: ∑_{y ∈ s, ‖y - x‖ > N} ‖F(x - y)‖ ≤ M * 6^d * C * (2 / N)
  have hTailLe : ∀ N : ℕ, 1 ≤ N → (∑' k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
    intro N hN
    let g : ℕ → ℝ := fun k => 2 * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ))
    have hLeG : ∀ k : ℕ, 1 / ((k + N : ℕ) : ℝ) ^ 2 ≤ g k := fun k => by
      dsimp only [g]
      have h1Nat : 1 ≤ k + N := by omega
      have h1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
      have h2 : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      have hCast : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
      have hEq : 2 * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
          2 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
        field_simp [ne_of_gt h1, ne_of_gt h2]; linarith
      rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hGe1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast h1Nat
      nlinarith only [hCast, hGe1]
    have hHasSumG : HasSum g (2 / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => le_trans (by positivity) (hLeG k))]
      have hPart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k = 2 / (N : ℝ) - 2 / ((K + N : ℕ) : ℝ) := fun K => by
        induction K with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih]; dsimp only [g]
          have hEq : ((j + 1 + N : ℕ) : ℝ) = ((j + N + 1 : ℕ) : ℝ) := by congr 1; omega
          rw [hEq]; ring
      simp_rw [hPart]
      have hDen : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop := by
        have : (fun K : ℕ => ((K + N : ℕ) : ℝ)) = fun K : ℕ => (K : ℝ) + (N : ℝ) := by ext K; push_cast; ring
        rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [sub_zero] using (tendsto_const_nhds (x := 2 / (N : ℝ))).sub (tendsto_const_nhds.div_atTop hDen)
    have hSum : Summable (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hLeG hHasSumG.summable
    rw [← hHasSumG.tsum_eq]
    exact hSum.tsum_le_tsum hLeG hHasSumG.summable
  have hShellBound : ∀ (x : Euc d) (N : ℕ), 1 ≤ N →
      ∀ s : Finset Λ, (∀ y ∈ s, (N : ℝ) < ‖(y : Euc d) - x‖) →
      ∑ y ∈ s, ‖F (x - (y : Euc d))‖ ≤ (M : ℝ) * 6 ^ d * C * (2 / (N : ℝ)) := by
    intro x N hN s hs
    let shell : Λ → ℕ := fun y => Nat.floor ‖(y : Euc d) - x‖
    have hShellGe : ∀ y ∈ s, N ≤ shell y := fun y hy => Nat.le_floor (le_of_lt (hs y hy))
    let Kfin : Finset ℕ := s.image shell
    have hFiberCard : ∀ k : ℕ, 1 ≤ k → (s.filter (fun y => shell y = k)).card ≤ M * (6 * k) ^ d := by
      intro k hk
      have hSub : ((s.filter (fun y => shell y = k) : Set Λ).image Subtype.val) ⊆
          Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ ((k + 1 : ℕ) : ℝ)} := by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter] at hy
        refine ⟨y.2, fun i => ?_⟩
        have h1 : |(y : Euc d) i - x i| ≤ ‖(y : Euc d) - x‖ := by
          have := PiLp.norm_apply_le ((y : Euc d) - x) i
          simpa [Real.norm_eq_abs] using this
        have h2 : ‖(y : Euc d) - x‖ < (k : ℝ) + 1 := by
          rw [← hy.2]; exact Nat.lt_floor_add_one _
        push_cast; linarith
      have hCardEq : (s.filter (fun y => shell y = k)).card =
          ((s.filter (fun y => shell y = k) : Set Λ).image Subtype.val).ncard := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      rw [hCardEq]
      calc _ ≤ (Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ ((k + 1 : ℕ) : ℝ)}).ncard :=
            Set.ncard_le_ncard hSub (hCubeCard x (k + 1)).1
        _ ≤ M * (2 * (k + 1) + 2) ^ d := (hCubeCard x (k + 1)).2
        _ ≤ M * (6 * k) ^ d := Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) d)
    have hFiberSum : ∀ k ∈ Kfin,
        ∑ y ∈ s.filter (fun y => shell y = k), ‖F (x - (y : Euc d))‖ ≤
          (M : ℝ) * 6 ^ d * C * (1 / (k : ℝ) ^ 2) := by
      intro k hk
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hk
      have hk1 : 1 ≤ shell y₀ := le_trans hN (hShellGe y₀ hy₀)
      have hkPos : (0 : ℝ) < (shell y₀ : ℝ) := by exact_mod_cast hk1
      have hTerm : ∀ y ∈ s.filter (fun y => shell y = shell y₀),
          ‖F (x - (y : Euc d))‖ ≤ C / (shell y₀ : ℝ) ^ (d + 2) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hfl : (shell y₀ : ℝ) ≤ ‖x - (y : Euc d)‖ := by
          rw [norm_sub_rev, ← hy.2]; exact Nat.floor_le (norm_nonneg _)
        have hPow : (shell y₀ : ℝ) ^ (d + 2) ≤ ‖x - (y : Euc d)‖ ^ (d + 2) :=
          pow_le_pow_left₀ hkPos.le hfl (d + 2)
        exact le_trans (hF _) (div_le_div_of_nonneg_left hC (by positivity) (by linarith))
      calc ∑ y ∈ s.filter (fun y => shell y = shell y₀), ‖F (x - (y : Euc d))‖
          ≤ ∑ _ ∈ s.filter (fun y => shell y = shell y₀), (C / (shell y₀ : ℝ) ^ (d + 2)) :=
            Finset.sum_le_sum hTerm
        _ = ((s.filter (fun y => shell y = shell y₀)).card : ℝ) * (C / (shell y₀ : ℝ) ^ (d + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M * (6 * shell y₀) ^ d : ℕ) : ℝ) * (C / (shell y₀ : ℝ) ^ (d + 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hFiberCard (shell y₀) hk1) (by positivity)
        _ = (M : ℝ) * 6 ^ d * C * (1 / (shell y₀ : ℝ) ^ 2) := by
            push_cast; rw [mul_pow, pow_add]; field_simp [ne_of_gt hkPos]
    have hShiftSum : Summable (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff N).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    let Kshift : Finset ℕ := Kfin.image (fun k => k - N)
    calc ∑ y ∈ s, ‖F (x - (y : Euc d))‖
        = ∑ k ∈ Kfin, ∑ y ∈ s.filter (fun y => shell y = k), ‖F (x - (y : Euc d))‖ :=
          (Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem shell hy) _).symm
      _ ≤ ∑ k ∈ Kfin, (M : ℝ) * 6 ^ d * C * (1 / (k : ℝ) ^ 2) := Finset.sum_le_sum hFiberSum
      _ = (M : ℝ) * 6 ^ d * C * ∑ k ∈ Kfin, 1 / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (M : ℝ) * 6 ^ d * C * ∑ j ∈ Kshift, 1 / ((j + N : ℕ) : ℝ) ^ 2 := by
          congr 1
          refine Finset.sum_bij (fun k _ => k - N) (fun k hk => Finset.mem_image_of_mem _ hk)
            (fun k₁ hk₁ k₂ hk₂ heq => by
              obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hk₁
              obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hk₂
              have := hShellGe y₁ hy₁; have := hShellGe y₂ hy₂; omega)
            (fun j hj => by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, hk, rfl⟩)
            (fun k hk => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
              rw [Nat.sub_add_cancel (hShellGe y hy)])
      _ ≤ (M : ℝ) * 6 ^ d * C * ∑' j : ℕ, 1 / ((j + N : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (hShiftSum.sum_le_tsum Kshift fun _ _ => by positivity) (by positivity)
      _ ≤ (M : ℝ) * 6 ^ d * C * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hTailLe N hN) (by positivity)
  have hTailAll : ∀ (x : Euc d) (N : ℕ), 1 ≤ N →
      (∑' y : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖}, ‖F (x - (y.1 : Euc d))‖) ≤
        2 * (M : ℝ) * 6 ^ d * C / (N : ℝ) := by
    intro x N hN
    refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun s => ?_
    let sImg : Finset Λ := s.image Subtype.val
    have hEq : ∑ y ∈ s, ‖F (x - (y.1 : Euc d))‖ = ∑ z ∈ sImg, ‖F (x - (z : Euc d))‖ :=
      (Finset.sum_image (f := fun z : Λ => ‖F (x - (z : Euc d))‖) (fun a _ b _ hab => Subtype.ext hab)).symm
    rw [hEq]
    have h1 := hShellBound x N hN sImg fun z hz => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; exact y.2
    linarith [show (M : ℝ) * 6 ^ d * C * (2 / (N : ℝ)) = 2 * (M : ℝ) * 6 ^ d * C / (N : ℝ) by ring]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Summable everywhere
    intro x
    refine summable_of_sum_le (c := (M : ℝ) * 4 ^ d * C + 2 * (M : ℝ) * 6 ^ d * C)
      (fun _ => norm_nonneg _) fun s => ?_
    let sIn := s.filter (fun y : Λ => ‖(y : Euc d) - x‖ ≤ 1)
    let sOut := s.filter (fun y : Λ => ¬ ‖(y : Euc d) - x‖ ≤ 1)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun y : Λ => ‖(y : Euc d) - x‖ ≤ 1) _]
    have hInLe : ∑ y ∈ sIn, ‖F (x - (y : Euc d))‖ ≤ (M : ℝ) * 4 ^ d * C := by
      have hSub : ((sIn : Set Λ).image Subtype.val) ⊆
          Λ ∩ {y : Euc d | ∀ i : Fin d, |y i - x i| ≤ ((1 : ℕ) : ℝ)} := by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Finset.mem_coe, sIn, Finset.mem_filter] at hy
        refine ⟨y.2, fun i => ?_⟩
        have h1 : |(y : Euc d) i - x i| ≤ ‖(y : Euc d) - x‖ := by
          have := PiLp.norm_apply_le ((y : Euc d) - x) i; simpa [Real.norm_eq_abs] using this
        have h2 := le_trans h1 hy.2
        simpa using h2
      have hCard : sIn.card ≤ M * 4 ^ d := by
        have hEq : sIn.card = ((sIn : Set Λ).image Subtype.val).ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        rw [hEq]
        exact le_trans (Set.ncard_le_ncard hSub (hCubeCard x 1).1) (by simpa using (hCubeCard x 1).2)
      calc ∑ y ∈ sIn, ‖F (x - (y : Euc d))‖
          ≤ ∑ _ ∈ sIn, C := Finset.sum_le_sum fun y _ =>
            le_trans (hF _) (div_le_self hC (by linarith [pow_nonneg (norm_nonneg (x - (y : Euc d))) (d + 2)]))
        _ = (sIn.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M * 4 ^ d : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hC
        _ = (M : ℝ) * 4 ^ d * C := by push_cast; ring
    have hOutLe : ∑ y ∈ sOut, ‖F (x - (y : Euc d))‖ ≤ 2 * (M : ℝ) * 6 ^ d * C := by
      have h1 := hShellBound x 1 le_rfl sOut fun y hy => by
        simp only [sOut, Finset.mem_filter, not_le] at hy; simpa using hy.2
      linarith [show (M : ℝ) * 6 ^ d * C * (2 / (1 : ℝ)) = 2 * (M : ℝ) * 6 ^ d * C by ring]
    linarith
  · -- (2) Global centered tail decay
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * (M : ℝ) * 6 ^ d * C / ε))
    have hN1 : 1 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN).le
    refine ⟨(N : ℝ), by positivity, fun x => ?_⟩
    have h1 := hTailAll x N hN1
    have h2 : 2 * (M : ℝ) * 6 ^ d * C / (N : ℝ) < ε := by
      have hgt : 2 * (M : ℝ) * 6 ^ d * C / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]; linarith
    exact lt_of_le_of_lt h1 h2
  · -- (3) Uniform convergence on compact K
    intro K hK ε hε
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : Euc d)
    set B₀ := max B 0
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * (M : ℝ) * 6 ^ d * C / ε))
    have hN1 : 1 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN).le
    refine ⟨B₀ + (N : ℝ), by positivity, fun x hx => ?_⟩
    have hxB : ‖x‖ ≤ B₀ := by
      have h1 := hB hx; simp only [Metric.mem_closedBall, dist_zero_right] at h1
      exact le_trans h1 (le_max_left _ _)
    have hSumR : (∑' y : {z : Λ // B₀ + (N : ℝ) < ‖(z : Euc d)‖}, ‖F (x - (y.1 : Euc d))‖) ≤
        ∑' y : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖}, ‖F (x - (y.1 : Euc d))‖ := by
      have hSub : ∀ y : {z : Λ // B₀ + (N : ℝ) < ‖(z : Euc d)‖}, (N : ℝ) < ‖(y.1 : Euc d) - x‖ := fun y => by
        have htri : ‖(y.1 : Euc d)‖ - ‖x‖ ≤ ‖(y.1 : Euc d) - x‖ := norm_sub_norm_le _ _
        linarith [y.2]
      refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun s => ?_
      let emb : {z : Λ // B₀ + (N : ℝ) < ‖(z : Euc d)‖} → {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖} :=
        fun y => ⟨y.1, hSub y⟩
      have hInj : Function.Injective emb := fun a b hab =>
        Subtype.ext (congrArg (fun u : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖} => u.1) hab)
      have hSumAll : Summable (fun y : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖} => ‖F (x - (y.1 : Euc d))‖) :=
        summable_of_sum_le (fun _ => norm_nonneg _) fun t => by
          let tImg : Finset Λ := t.image Subtype.val
          have hEq : ∑ y ∈ t, ‖F (x - (y.1 : Euc d))‖ = ∑ z ∈ tImg, ‖F (x - (z : Euc d))‖ :=
            (Finset.sum_image (f := fun z : Λ => ‖F (x - (z : Euc d))‖) (fun a _ b _ hab => Subtype.ext hab)).symm
          rw [hEq]
          exact hShellBound x N hN1 tImg fun z hz => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; exact y.2
      calc ∑ y ∈ s, ‖F (x - (y.1 : Euc d))‖
          = ∑ z ∈ s.image emb, ‖F (x - (z.1 : Euc d))‖ :=
            (Finset.sum_image (f := fun z : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖} => ‖F (x - (z.1 : Euc d))‖)
              (fun a _ b _ hab => hInj hab)).symm
        _ ≤ ∑' z : {z : Λ // (N : ℝ) < ‖(z : Euc d) - x‖}, ‖F (x - (z.1 : Euc d))‖ :=
            hSumAll.sum_le_tsum _ fun _ _ => norm_nonneg _
    have h2 : 2 * (M : ℝ) * 6 ^ d * C / (N : ℝ) < ε := by
      have hgt : 2 * (M : ℝ) * 6 ^ d * C / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]; linarith
    exact lt_of_le_of_lt (le_trans hSumR (hTailAll x N hN1)) h2

/-- Schwartz decay helper in `ℝ^d`: `∀ F : 𝓢(Euc d, ℂ), ∃ C ≥ 0, ∀ u, ‖F u‖ ≤ C / (1 + ‖u‖^{d+2})`. -/
lemma schwartz_decay_Rd (d : ℕ) (F : 𝓢(Euc d, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Euc d, ‖F u‖ ≤ C / (1 + ‖u‖ ^ (d + 2)) := by
  obtain ⟨C₀, hC₀⟩ := F.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := F.decay' (d + 2) 0
  refine ⟨max C₀ 0 + max C₁ 0, by positivity, fun u => ?_⟩
  have h0 : ‖F u‖ ≤ max C₀ 0 := by
    have := hC₀ u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact le_trans this (le_max_left _ _)
  have h1 : ‖u‖ ^ (d + 2) * ‖F u‖ ≤ max C₁ 0 := by
    have := hC₁ u; simp only [norm_iteratedFDeriv_zero] at this
    exact le_trans this (le_max_left _ _)
  rw [le_div_iff₀ (by positivity : 0 < 1 + ‖u‖ ^ (d + 2))]
  nlinarith

/-- Distributional Fourier vanishing on `axisSlab d a₁ b₁` for the perturbed set
`Λ = {μ_n + α_n e₁ + β₂_n e₂}` constructed in Step 3. -/
theorem fourierVanishes_perturbed_Rd
    (d : ℕ) (hd : 2 ≤ d) (a₁ b₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (lam₁ : ℤ → ℝ)
    (Aadj : Ell2Zd d →L[ℝ] Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁)))
    (α β₂ : Ell2Zd d)
    (hMuInj : Function.Injective (prodPoint d lam₁))
    (hLamInj : Function.Injective (fun n : Fin d → ℤ =>
      prodPoint d lam₁ n +
        α n • EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1 +
        β₂ n • EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ 1))
    (hBD0 : BoundedDensityRd d (Set.range (prodPoint d lam₁)))
    (hBD : BoundedDensityRd d (Set.range (fun n : Fin d → ℤ =>
      prodPoint d lam₁ n +
        α n • EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1 +
        β₂ n • EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ 1)))
    (hVanish0 : FourierVanishesOnRd d (Set.range (prodPoint d lam₁)) (axisSlab d a₁ b₁))
    (hAadjInner : ∀ (γ : Ell2Zd d) (h : Lp ℂ 2 (volume.restrict (axisSlab d a₁ b₁))),
      h ∈ HermL2Rd d (axisSlab d a₁ b₁) →
      (∫ ξ in axisSlab d a₁ b₁, (Aadj γ : Euc d → ℂ) ξ * starRingEnd ℂ (h ξ)) =
        ∑' n : Fin d → ℤ, (γ n : ℂ) *
          starRingEnd ℂ (sampleCoordRd d (axisSlab d a₁ b₁) (prodPoint d lam₁) h n))
    (hEqAe : ∀ᵐ (ξ : Euc d) ∂(volume.restrict (axisSlab d a₁ b₁)),
      (-2 * Real.pi * Complex.I * (ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ : ℂ)) *
        (Aadj α : Euc d → ℂ) ξ +
      (-2 * Real.pi * Complex.I * (ξ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ : ℂ)) *
        (Aadj β₂ : Euc d → ℂ) ξ +
      quadBetaRd d hd (prodPoint d lam₁) β₂ ξ +
      quadOpRd d hd (prodPoint d lam₁) α β₂ ξ = 0) :
    FourierVanishesOnRd d
      (Set.range (fun n : Fin d → ℤ =>
        prodPoint d lam₁ n +
          α n • EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1 +
          β₂ n • EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ 1))
      (axisSlab d a₁ b₁) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  set i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  set i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  set e₁ : Euc d := EuclideanSpace.single i₀ 1
  set e₂ : Euc d := EuclideanSpace.single i₁ 1
  set mu : (Fin d → ℤ) → Euc d := prodPoint d lam₁
  set lamP : (Fin d → ℤ) → Euc d := fun n => mu n + α n • e₁ + β₂ n • e₂
  set Λ₀ : Set (Euc d) := Set.range mu
  set Λ : Set (Euc d) := Set.range lamP
  let Q := axisSlab d a₁ b₁
  have hMeasQ : MeasurableSet Q := measurableSet_axisSlab d a₁ b₁
  have hFinQ : volume Q < ⊤ := volume_axisSlab_lt_top hd1 a₁ b₁
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hFinQ⟩
  -- Helper: any χ ∈ C_c^∞(Euc d) has summable 𝓕 χ along mu and lamP
  have hSumAlong : ∀ χ : Euc d → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      Summable (fun n : Fin d → ℤ => 𝓕 χ (mu n)) ∧ Summable (fun n : Fin d → ℤ => 𝓕 χ (lamP n)) := by
    intro χ hχCD hχSupp
    let χS : 𝓢(Euc d, ℂ) := hχSupp.toSchwartzMap hχCD
    let Fχ : 𝓢(Euc d, ℂ) := 𝓕 χS
    obtain ⟨C, hC0, hC⟩ := schwartz_decay_Rd d Fχ
    have hEqF : ∀ y : Euc d, 𝓕 χ y = Fχ y := fun y => by
      change 𝓕 (χS : Euc d → ℂ) y = (𝓕 χS : 𝓢(Euc d, ℂ)) y
      rw [← SchwartzMap.fourier_coe]
    have hDec : ∀ u : Euc d, ‖𝓕 χ (-u)‖ ≤ C / (1 + ‖u‖ ^ (d + 2)) := fun u => by
      rw [hEqF (-u)]; simpa [norm_neg] using hC (-u)
    have hS0 := ((tiles_tail_Rd_of_boundedDensity_decay hd1 hBD0 hC0 hDec).1 0).of_norm
    have hSP := ((tiles_tail_Rd_of_boundedDensity_decay hd1 hBD hC0 hDec).1 0).of_norm
    have hS0' : Summable (fun y : Λ₀ => 𝓕 χ (y : Euc d)) :=
      hS0.congr fun y => by rw [zero_sub, neg_neg]
    have hSP' : Summable (fun y : Λ => 𝓕 χ (y : Euc d)) :=
      hSP.congr fun y => by rw [zero_sub, neg_neg]
    have h1 : Summable (fun n : Fin d → ℤ => 𝓕 χ (mu n)) :=
      (hS0'.comp_injective (Equiv.ofInjective mu hMuInj).injective).congr fun n => by
        simp only [Function.comp_apply, Equiv.ofInjective_apply]
    have h2 : Summable (fun n : Fin d → ℤ => 𝓕 χ (lamP n)) :=
      (hSP'.comp_injective (Equiv.ofInjective lamP hLamInj).injective).congr fun n => by
        simp only [Function.comp_apply, Equiv.ofInjective_apply]
    exact ⟨h1, h2⟩
  -- Helper: Hermitian φ ∈ C_c^∞(Q) has deltaHatEvalRd d Λ φ = 0
  have hVanishHerm : ∀ φ : Euc d → ℂ, IsSmoothCompactSupportIn Q φ →
      (∀ ξ : Euc d, φ (-ξ) = starRingEnd ℂ (φ ξ)) → deltaHatEvalRd d Λ φ = 0 := by
    intro φ ⟨hφCD, hφSupp, hφSub⟩ hφHerm
    obtain ⟨hSumMu, hSumLamP⟩ := hSumAlong φ hφCD hφSupp
    obtain ⟨Mφ, hMφ⟩ := hφSupp.exists_bound_of_continuous hφCD.continuous
    set Mφ₀ := max Mφ 0
    have hMφ' : ∀ ξ : Euc d, ‖φ ξ‖ ≤ Mφ₀ := fun ξ => le_trans (hMφ ξ) (le_max_left _ _)
    -- Helper: adjoint identity for linear term (-2πi ξ_j) * Aadj γ
    have hLinId : ∀ (j : Fin d) (γ : Ell2Zd d),
        (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) * (Aadj γ : Euc d → ℂ) ξ)) =
        ∑' n : Fin d → ℤ, (γ n : ℂ) *
          (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) := by
      intro j γ
      let hFun : Euc d → ℂ := fun ξ => starRingEnd ℂ ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) * φ ξ)
      have hFunCont : Continuous hFun :=
        Complex.continuous_conj.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)).mul hφCD.continuous)
      have hFunMem : MemLp hFun 2 (volume.restrict Q) := by
        obtain ⟨B, hB⟩ := (hφSupp.mul_left : HasCompactSupport (fun ξ => (-2 * Real.pi * Complex.I * (ξ j : ℂ)) * φ ξ)).exists_bound_of_continuous
          ((continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)).mul hφCD.continuous)
        refine MemLp.of_bound hFunCont.aestronglyMeasurable (max B 0) (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [hFun]; rw [Complex.norm_conj]; exact le_trans (hB ξ) (le_max_left _ _)
      have hMP := measurePreserving_neg_axisSlab d a₁ b₁
      have hFunHerm : hFunMem.toLp hFun ∈ HermL2Rd d Q := by
        filter_upwards [hFunMem.coeFn_toLp, hMP.quasiMeasurePreserving.ae hFunMem.coeFn_toLp] with ξ h1 h2
        simp only [MeasurableEquiv.neg_apply] at h2
        rw [h1, h2]; dsimp only [hFun]
        rw [hφHerm ξ, map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
        congr 1; simp only [PiLp.neg_apply, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.ofReal_neg]; ring
      have hAdj := hAadjInner γ (hFunMem.toLp hFun) hFunHerm
      have hLHS : (∫ ξ in Q, (Aadj γ : Euc d → ℂ) ξ * starRingEnd ℂ ((hFunMem.toLp hFun : Euc d → ℂ) ξ)) =
          ∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) * (Aadj γ : Euc d → ℂ) ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [hFunMem.coeFn_toLp] with ξ hξ
        rw [hξ]; dsimp only [hFun]; rw [starRingEnd_self_apply]; ring
      rw [← hLHS, hAdj]
      congr 1; ext n; congr 1
      unfold sampleCoordRd; rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hFunMem.coeFn_toLp] with ξ hξ
      rw [hξ, map_mul]; dsimp only [hFun]; rw [starRingEnd_self_apply, ← Complex.exp_conj]
      have hExp : Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)) := by
        congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hExp]; ring
    -- Summability of linear terms along mu
    have hSumLin : ∀ (j : Fin d) (γ : Ell2Zd d),
        Summable (fun n : Fin d → ℤ => (γ n : ℂ) *
          (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))) := by
      intro j γ
      let φ1 : Euc d → ℂ := fun ξ => (-2 * Real.pi * Complex.I * (ξ j : ℂ)) * φ ξ
      have hφ1CD : ContDiff ℝ (⊤ : ℕ∞) φ1 :=
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j).contDiff)).mul hφCD
      have hφ1Supp : HasCompactSupport φ1 := hφSupp.mul_left
      have hφ1SubQ : tsupport φ1 ⊆ Q := Subset.trans tsupport_mul_subset_right hφSub
      have hSum1 := (hSumAlong φ1 hφ1CD hφ1Supp).1
      have hEq1 : ∀ n : Fin d → ℤ,
          (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) = 𝓕 φ1 (mu n) := fun n => by
        rw [Real.fourier_eq, ← integral_indicator hMeasQ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ Q
        · rw [Set.indicator_of_mem hξ]; dsimp only
          rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
          dsimp only [φ1]
          have hExp : Complex.exp (↑(2 * Real.pi * -inner ℝ ξ (mu n)) * Complex.I) =
              Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)) := by
            rw [real_inner_comm]; congr 1; push_cast; ring
          rw [hExp]; ring
        · rw [Set.indicator_of_notMem hξ]
          have h0 : φ1 ξ = 0 := by by_contra hne; exact hξ (hφ1SubQ (subset_tsupport φ1 hne))
          simp [h0]
      simp_rw [hEq1]
      refine Summable.of_norm_bounded (hSum1.norm.mul_left ‖γ‖) fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_apply_le_norm_ell2Zd γ n) (norm_nonneg _)
    -- Helper: Fubini swap for quadBetaRd and quadOpRd paired with φ
    have hE1 : ∀ (n : Fin d → ℤ) (ξ : Euc d),
        ‖Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))‖ = 1 := fun n ξ => by
      have hEq : -2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ) =
          (((-2 * Real.pi * inner ℝ (mu n) ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    have hB2 := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β₂
    have hA2 := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hB2 hA2
    obtain ⟨hCSab, _⟩ := summable_abs_mul_ell2Zd α β₂
    have hQBSwap : (∫ ξ in Q, φ ξ * quadBetaRd d hd mu β₂ ξ) =
        ∑' n : Fin d → ℤ, ∫ ξ in Q, φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) := by
      have hTermBound : ∀ (n : Fin d → ℤ) (ξ : Euc d), ξ ∈ Q →
          ‖φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖ ≤
          Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2) := fun n ξ hξ => by
        rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
        refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
        have hξ1 : (ξ i₁) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.2 i₁ (by simp [i₁])).le 2
        calc _ ≤ (2 * Real.pi * ξ i₁ * β₂ n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * (ξ i₁) ^ 2 * |β₂ n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ 2 * |β₂ n| ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ1 (by positivity)) (by positivity)
          _ = Real.pi ^ 2 / 8 * |β₂ n| ^ 2 := by ring
      have hContQB : ∀ n : Fin d → ℤ, Continuous (fun ξ : Euc d =>
          φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) := fun n => by
        have hP : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₁).continuous).mul continuous_const)
        have hQ : Continuous (fun ξ : Euc d => quadKernel (2 * Real.pi * ξ i₁ * β₂ n)) := by
          unfold quadKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul hP)).sub continuous_const).add (continuous_const.mul hP)
        exact hφCD.continuous.mul (hQ.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
      have hSwap := integral_tsum_of_summable_integral_norm (μ := volume.restrict Q)
        (F := fun (n : Fin d → ℤ) (ξ : Euc d) => φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))
        (fun n => Integrable.mono' (integrableOn_const (hs := hFinQ.ne) (C := Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2)))
          (hContQB n).aestronglyMeasurable
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => hTermBound n ξ hξ)))
        (by
          refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
            (hB2.summable.mul_left ((volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8))))
          have h1 : (∫ ξ in Q, ‖φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
                Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖) ≤
              ∫ _ in Q, Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2) := by
            refine integral_mono_ae ?_ (integrableOn_const (hs := hFinQ.ne))
              ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => hTermBound n ξ hξ))
            exact (integrableOn_const (hs := hFinQ.ne) (C := Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2))).mono'
              (hContQB n).norm.aestronglyMeasurable
              ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hTermBound n ξ hξ))
          rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
          linarith [show (volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2)) =
            (volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8)) * |β₂ n| ^ 2 by ring])
      refine (setIntegral_congr_fun hMeasQ fun ξ _ => ?_).trans hSwap.symm
      unfold quadBetaRd; exact tsum_mul_left.symm
    have hQdSwap : (∫ ξ in Q, φ ξ * quadOpRd d hd mu α β₂ ξ) =
        ∑' n : Fin d → ℤ, ∫ ξ in Q, φ ξ *
          ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))) := by
      have hTermBound : ∀ (n : Fin d → ℤ) (ξ : Euc d), ξ ∈ Q →
          ‖φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖ ≤
          Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)) := fun n ξ hξ => by
        rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
        refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
        have h1 : ‖quadKernel (2 * Real.pi * ξ i₀ * α n)‖ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 := by
          have hξ0 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.1 (by omega)).2.le 2
          calc _ ≤ (2 * Real.pi * ξ i₀ * α n) ^ 2 / 2 := norm_quadKernel_le _
            _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
            _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (by positivity)
        have h2 : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)‖ ≤
            Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by
          rw [norm_mul]
          have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1‖ ≤
              2 * Real.pi * b₁ * |α n| := by
            rw [show -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ) by push_cast; ring]
            calc _ ≤ |2 * Real.pi * ξ i₀ * α n| := norm_cexp_neg_I_sub_one_le _
              _ = 2 * Real.pi * |ξ i₀| * |α n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              _ ≤ 2 * Real.pi * b₁ * |α n| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.1 (by omega)).2.le (by positivity)) (abs_nonneg _)
          have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1‖ ≤
              Real.pi / 2 * |β₂ n| := by
            rw [show -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ) by push_cast; ring]
            calc _ ≤ |2 * Real.pi * ξ i₁ * β₂ n| := norm_cexp_neg_I_sub_one_le _
              _ = 2 * Real.pi * |ξ i₁| * |β₂ n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              _ ≤ 2 * Real.pi * (1 / 4) * |β₂ n| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.2 i₁ (by simp [i₁])).le (by positivity)) (abs_nonneg _)
              _ = Real.pi / 2 * |β₂ n| := by ring
          calc _ ≤ (2 * Real.pi * b₁ * |α n|) * (Real.pi / 2 * |β₂ n|) := mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
            _ = Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by ring
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      have hContTerm : ∀ n : Fin d → ℤ, Continuous (fun ξ : Euc d =>
          φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) := fun n => by
        have hP0 : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₀).continuous).mul continuous_const)
        have hC0 : Continuous (fun ξ : Euc d => (ξ i₀ : ℂ)) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj i₀).continuous
        have hC1 : Continuous (fun ξ : Euc d => (ξ i₁ : ℂ)) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj i₁).continuous
        have hQ : Continuous (fun ξ : Euc d => quadKernel (2 * Real.pi * ξ i₀ * α n)) := by
          unfold quadKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul hP0)).sub continuous_const).add (continuous_const.mul hP0)
        exact hφCD.continuous.mul ((hQ.add (((Complex.continuous_exp.comp ((continuous_const.mul hC0).mul continuous_const)).sub
            continuous_const).mul ((Complex.continuous_exp.comp ((continuous_const.mul hC1).mul continuous_const)).sub continuous_const))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
      have hSwap := integral_tsum_of_summable_integral_norm (μ := volume.restrict Q)
        (F := fun (n : Fin d → ℤ) (ξ : Euc d) => φ ξ *
          ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))
        (fun n => Integrable.mono' (integrableOn_const (hs := hFinQ.ne)
            (C := Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|))))
          (hContTerm n).aestronglyMeasurable
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => hTermBound n ξ hξ)))
        (by
          refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
            (((hA2.summable.mul_left (2 * Real.pi ^ 2 * b₁ ^ 2)).add (hCSab.mul_left (Real.pi ^ 2 * b₁))).mul_left
              ((volume Q).toReal * Mφ₀))
          have h1 : (∫ ξ in Q, ‖φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
                (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
                (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
                Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖) ≤
              ∫ _ in Q, Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)) := by
            refine integral_mono_ae ?_ (integrableOn_const (hs := hFinQ.ne))
              ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => hTermBound n ξ hξ))
            exact (integrableOn_const (hs := hFinQ.ne)
                (C := Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)))).mono'
              (hContTerm n).norm.aestronglyMeasurable
              ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hTermBound n ξ hξ))
          rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
          linarith [show (volume Q).toReal * (Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|))) =
            (volume Q).toReal * Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)) by ring])
      refine (setIntegral_congr_fun hMeasQ fun ξ _ => ?_).trans hSwap.symm
      unfold quadOpRd; exact tsum_mul_left.symm
    -- Summability of quadBeta and quadOp integral series
    have hSumQB : Summable (fun n : Fin d → ℤ =>
        ∫ ξ in Q, φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) := by
      refine Summable.of_norm_bounded (hB2.summable.mul_left ((volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8)))) fun n => ?_
      have h1 : ‖∫ ξ in Q, φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖ ≤
          ∫ _ in Q, Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2) := by
        refine norm_integral_le_of_norm_le (integrableOn_const (hs := hFinQ.ne))
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
        rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
        refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
        have hξ1 : (ξ i₁) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.2 i₁ (by simp [i₁])).le 2
        calc _ ≤ (2 * Real.pi * ξ i₁ * β₂ n) ^ 2 / 2 := norm_quadKernel_le _
          _ = 2 * Real.pi ^ 2 * (ξ i₁) ^ 2 * |β₂ n| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 2 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ 2 * |β₂ n| ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ1 (by positivity)) (by positivity)
          _ = Real.pi ^ 2 / 8 * |β₂ n| ^ 2 := by ring
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      linarith [show (volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2)) =
        (volume Q).toReal * (Mφ₀ * (Real.pi ^ 2 / 8)) * |β₂ n| ^ 2 by ring]
    have hSumQd : Summable (fun n : Fin d → ℤ =>
        ∫ ξ in Q, φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) := by
      refine Summable.of_norm_bounded
        (((hA2.summable.mul_left (2 * Real.pi ^ 2 * b₁ ^ 2)).add (hCSab.mul_left (Real.pi ^ 2 * b₁))).mul_left
          ((volume Q).toReal * Mφ₀)) fun n => ?_
      have h1 : ‖∫ ξ in Q, φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))‖ ≤
          ∫ _ in Q, Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)) := by
        refine norm_integral_le_of_norm_le (integrableOn_const (hs := hFinQ.ne))
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
        rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
        refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
        have h1 : ‖quadKernel (2 * Real.pi * ξ i₀ * α n)‖ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 := by
          have hξ0 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.1 (by omega)).2.le 2
          calc _ ≤ (2 * Real.pi * ξ i₀ * α n) ^ 2 / 2 := norm_quadKernel_le _
            _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
            _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (by positivity)
        have h2 : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)‖ ≤
            Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by
          rw [norm_mul]
          have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1‖ ≤
              2 * Real.pi * b₁ * |α n| := by
            rw [show -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ) by push_cast; ring]
            calc _ ≤ |2 * Real.pi * ξ i₀ * α n| := norm_cexp_neg_I_sub_one_le _
              _ = 2 * Real.pi * |ξ i₀| * |α n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              _ ≤ 2 * Real.pi * b₁ * |α n| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.1 (by omega)).2.le (by positivity)) (abs_nonneg _)
          have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1‖ ≤
              Real.pi / 2 * |β₂ n| := by
            rw [show -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ) by push_cast; ring]
            calc _ ≤ |2 * Real.pi * ξ i₁ * β₂ n| := norm_cexp_neg_I_sub_one_le _
              _ = 2 * Real.pi * |ξ i₁| * |β₂ n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              _ ≤ 2 * Real.pi * (1 / 4) * |β₂ n| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.2 i₁ (by simp [i₁])).le (by positivity)) (abs_nonneg _)
              _ = Real.pi / 2 * |β₂ n| := by ring
          calc _ ≤ (2 * Real.pi * b₁ * |α n|) * (Real.pi / 2 * |β₂ n|) := mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
            _ = Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by ring
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      linarith [show (volume Q).toReal * (Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|))) =
        (volume Q).toReal * Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|)) by ring]
    -- Integral of the full PDE identity against φ is 0
    have hIntZero :
        (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ)) +
        (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ)) +
        (∫ ξ in Q, φ ξ * quadBetaRd d hd mu β₂ ξ) +
        (∫ ξ in Q, φ ξ * quadOpRd d hd mu α β₂ ξ) = 0 := by
      have hIntLin : ∀ (j : Fin d) (γ : Ell2Zd d),
          IntegrableOn (fun ξ => φ ξ * ((-2 * Real.pi * Complex.I * (ξ j : ℂ)) * (Aadj γ : Euc d → ℂ) ξ)) Q := fun j γ => by
        obtain ⟨B, hB⟩ := (hφSupp.mul_right : HasCompactSupport (fun ξ => φ ξ * (-2 * Real.pi * Complex.I * (ξ j : ℂ)))).exists_bound_of_continuous
          (hφCD.continuous.mul (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)))
        have hM1 : MemLp (fun ξ => φ ξ * (-2 * Real.pi * Complex.I * (ξ j : ℂ))) 2 (volume.restrict Q) :=
          MemLp.of_bound (hφCD.continuous.mul (continuous_const.mul
            (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous))).aestronglyMeasurable
            (max B 0) (Filter.Eventually.of_forall fun ξ => le_trans (hB ξ) (le_max_left _ _))
        exact (hM1.integrable_mul (Lp.memLp (Aadj γ))).congr
          (Filter.Eventually.of_forall fun ξ => by dsimp only [Pi.mul_apply]; ring)
      obtain ⟨hQBProps, hQ0, hQContHerm, hQLip⟩ := quad_ops_Rd_props d hd a₁ b₁ ha₁ hab₁ mu
      have hIntQB : IntegrableOn (fun ξ => φ ξ * quadBetaRd d hd mu β₂ ξ) Q :=
        (integrableOn_const (hs := hFinQ.ne) (C := Mφ₀ * (Real.pi ^ 2 / 8 * ‖β₂‖ ^ 2))).mono'
          (hφCD.continuous.aestronglyMeasurable.mul ((hQBProps β₂).1.aestronglyMeasurable hMeasQ))
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => by
            rw [norm_mul]; exact mul_le_mul (hMφ' ξ) ((hQBProps β₂).2.2 ξ hξ) (norm_nonneg _) (le_max_right _ _)))
      have hIntQd : IntegrableOn (fun ξ => φ ξ * quadOpRd d hd mu α β₂ ξ) Q :=
        (integrableOn_const (hs := hFinQ.ne)
            (C := Mφ₀ * ((2 * Real.pi ^ 2 * b₁ ^ 2 * ‖α‖ + Real.pi ^ 2 * b₁ * ‖β₂‖) * ‖α‖))).mono'
          (hφCD.continuous.aestronglyMeasurable.mul ((hQContHerm α β₂).1.aestronglyMeasurable hMeasQ))
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall fun ξ hξ => by
            rw [norm_mul]
            have h := hQLip α 0 β₂ ξ hξ
            rw [hQ0 β₂ ξ hξ, sub_zero, norm_zero, add_zero, sub_zero] at h
            exact mul_le_mul (hMφ' ξ) h (norm_nonneg _) (le_max_right _ _)))
      have hInt12 : IntegrableOn (fun ξ =>
          φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ) +
          φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ)) Q :=
        (hIntLin i₀ α).add (hIntLin i₁ β₂)
      have hInt123 : IntegrableOn (fun ξ =>
          φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ) +
          φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ) +
          φ ξ * quadBetaRd d hd mu β₂ ξ) Q :=
        hInt12.add hIntQB
      rw [← integral_add (hIntLin i₀ α) (hIntLin i₁ β₂), ← integral_add hInt12 hIntQB,
        ← integral_add hInt123 hIntQd]
      have hZero : (∫ ξ in Q, (0 : ℂ)) = 0 := integral_zero _ _
      rw [← hZero]
      refine integral_congr_ae ?_
      filter_upwards [hEqAe] with ξ hξ
      calc φ ξ * (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (Aadj α : Euc d → ℂ) ξ) +
            φ ξ * (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (Aadj β₂ : Euc d → ℂ) ξ) +
            φ ξ * quadBetaRd d hd mu β₂ ξ + φ ξ * quadOpRd d hd mu α β₂ ξ
          = φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * (Aadj α : Euc d → ℂ) ξ +
              (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * (Aadj β₂ : Euc d → ℂ) ξ +
              quadBetaRd d hd mu β₂ ξ + quadOpRd d hd mu α β₂ ξ) := by ring
        _ = φ ξ * 0 := by rw [hξ]
        _ = 0 := mul_zero _
    -- Term-by-term identity: sum of 4 terms at index n equals 𝓕 φ (lamP n) - 𝓕 φ (mu n)
    have hTermEq : ∀ n : Fin d → ℤ,
        (α n : ℂ) * (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
        (β₂ n : ℂ) * (∫ ξ in Q, φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
        (∫ ξ in Q, φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
        (∫ ξ in Q, φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) =
        𝓕 φ (lamP n) - 𝓕 φ (mu n) := by
      intro n
      have hFourQ : ∀ y : Euc d, 𝓕 φ y =
          ∫ ξ in Q, φ ξ * Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) := fun y => by
        rw [Real.fourier_eq, ← integral_indicator hMeasQ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ Q
        · rw [Set.indicator_of_mem hξ]; dsimp only
          rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
          congr 2; rw [real_inner_comm]; push_cast; ring
        · rw [Set.indicator_of_notMem hξ]
          have h0 : φ ξ = 0 := by by_contra hne; exact hξ (hφSub (subset_tsupport φ hne))
          simp [h0]
      have hIntContBnd : ∀ (f : Euc d → ℂ) (C : ℝ), Continuous f → (∀ ξ ∈ Q, ‖f ξ‖ ≤ C) →
          IntegrableOn f Q := fun f C hf hB =>
        (integrableOn_const (hs := hFinQ.ne) (C := C)).mono' hf.aestronglyMeasurable
          ((ae_restrict_iff' hMeasQ).mpr (Filter.Eventually.of_forall hB))
      have hIntE : ∀ y : Euc d, IntegrableOn (fun ξ => φ ξ *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ y ξ : ℝ) : ℂ))) Q := fun y =>
        hIntContBnd _ Mφ₀
          (hφCD.continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
          fun ξ _ => by
            rw [norm_mul]
            have hE : ‖Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ y ξ : ℝ) : ℂ))‖ = 1 := by
              rw [show -2 * Real.pi * Complex.I * ((inner ℝ y ξ : ℝ) : ℂ) =
                (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [hE, mul_one]; exact hMφ' ξ
      have hI1 : IntegrableOn (fun ξ => (α n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))) Q :=
        hIntContBnd _ (|α n| * (Mφ₀ * (2 * Real.pi * b₁)))
          (continuous_const.mul (hφCD.continuous.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i₀).continuous)).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))))
          fun ξ hξ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hE1 n ξ, mul_one]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)) (abs_nonneg _)
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one]
            exact mul_le_mul_of_nonneg_left (hξ.1 (by omega)).2.le (by positivity)
      have hI2 : IntegrableOn (fun ξ => (β₂ n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))) Q :=
        hIntContBnd _ (|β₂ n| * (Mφ₀ * (Real.pi / 2)))
          (continuous_const.mul (hφCD.continuous.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i₁).continuous)).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))))
          fun ξ hξ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hE1 n ξ, mul_one]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)) (abs_nonneg _)
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one]
            have hξ1 := (hξ.2 i₁ (by simp [i₁])).le; nlinarith only [hξ1, Real.pi_pos]
      have hI3 : IntegrableOn (fun ξ => φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) Q := by
        refine hIntContBnd _ (Mφ₀ * (Real.pi ^ 2 / 8 * |β₂ n| ^ 2)) ?_ fun ξ hξ => ?_
        · refine hφCD.continuous.mul ((Continuous.mul ?_ ?_))
          · unfold quadKernel
            have hP : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₁).continuous).mul continuous_const)
            exact ((Complex.continuous_exp.comp (continuous_const.mul hP)).sub continuous_const).add (continuous_const.mul hP)
          · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
        · rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
          refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
          have hξ1 : (ξ i₁) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.2 i₁ (by simp [i₁])).le 2
          calc _ ≤ (2 * Real.pi * ξ i₁ * β₂ n) ^ 2 / 2 := norm_quadKernel_le _
            _ = 2 * Real.pi ^ 2 * (ξ i₁) ^ 2 * |β₂ n| ^ 2 := by rw [sq_abs]; ring
            _ ≤ 2 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ 2 * |β₂ n| ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ1 (by positivity)) (by positivity)
            _ = Real.pi ^ 2 / 8 * |β₂ n| ^ 2 := by ring
      have hI4 : IntegrableOn (fun ξ => φ ξ * ((quadKernel (2 * Real.pi * ξ i₀ * α n) +
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) Q := by
        refine hIntContBnd _ (Mφ₀ * (2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 + Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|))) ?_ fun ξ hξ => ?_
        · have hP0 : Continuous (fun ξ : Euc d => ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((continuous_const.mul (EuclideanSpace.proj i₀).continuous).mul continuous_const)
          have hC0 := Complex.continuous_ofReal.comp (EuclideanSpace.proj i₀).continuous
          have hC1 := Complex.continuous_ofReal.comp (EuclideanSpace.proj i₁).continuous
          have hQ : Continuous (fun ξ : Euc d => quadKernel (2 * Real.pi * ξ i₀ * α n)) := by
            unfold quadKernel
            exact ((Complex.continuous_exp.comp (continuous_const.mul hP0)).sub continuous_const).add (continuous_const.mul hP0)
          exact hφCD.continuous.mul ((hQ.add (((Complex.continuous_exp.comp ((continuous_const.mul hC0).mul continuous_const)).sub
              continuous_const).mul ((Complex.continuous_exp.comp ((continuous_const.mul hC1).mul continuous_const)).sub continuous_const))).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
        · rw [norm_mul, norm_mul, hE1 n ξ, mul_one]
          refine mul_le_mul (hMφ' ξ) ?_ (norm_nonneg _) (le_max_right _ _)
          have h1 : ‖quadKernel (2 * Real.pi * ξ i₀ * α n)‖ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 := by
            have hξ0 : (ξ i₀) ^ 2 ≤ b₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ.1 (by omega)).2.le 2
            calc _ ≤ (2 * Real.pi * ξ i₀ * α n) ^ 2 / 2 := norm_quadKernel_le _
              _ = 2 * Real.pi ^ 2 * (ξ i₀) ^ 2 * |α n| ^ 2 := by rw [sq_abs]; ring
              _ ≤ 2 * Real.pi ^ 2 * b₁ ^ 2 * |α n| ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (by positivity)
          have h2 : ‖(Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1) *
              (Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1)‖ ≤
              Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by
            rw [norm_mul]
            have he1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) - 1‖ ≤
                2 * Real.pi * b₁ * |α n| := by
              rw [show -2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ) by push_cast; ring]
              calc _ ≤ |2 * Real.pi * ξ i₀ * α n| := norm_cexp_neg_I_sub_one_le _
                _ = 2 * Real.pi * |ξ i₀| * |α n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                _ ≤ 2 * Real.pi * b₁ * |α n| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.1 (by omega)).2.le (by positivity)) (abs_nonneg _)
            have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) - 1‖ ≤
                Real.pi / 2 * |β₂ n| := by
              rw [show -2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ) = -Complex.I * ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ) by push_cast; ring]
              calc _ ≤ |2 * Real.pi * ξ i₁ * β₂ n| := norm_cexp_neg_I_sub_one_le _
                _ = 2 * Real.pi * |ξ i₁| * |β₂ n| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                _ ≤ 2 * Real.pi * (1 / 4) * |β₂ n| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ.2 i₁ (by simp [i₁])).le (by positivity)) (abs_nonneg _)
                _ = Real.pi / 2 * |β₂ n| := by ring
            calc _ ≤ (2 * Real.pi * b₁ * |α n|) * (Real.pi / 2 * |β₂ n|) := mul_le_mul he1 he2 (norm_nonneg _) (by positivity)
              _ = Real.pi ^ 2 * b₁ * (|α n| * |β₂ n|) := by ring
          exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      have hI12 : IntegrableOn (fun ξ =>
          (α n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
          (β₂ n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ))))) Q :=
        hI1.add hI2
      have hI123 : IntegrableOn (fun ξ =>
          (α n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
          (β₂ n : ℂ) * (φ ξ * ((-2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) +
          φ ξ * (quadKernel (2 * Real.pi * ξ i₁ * β₂ n) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)))) Q :=
        hI12.add hI3
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2,
        ← integral_add hI12 hI3, ← integral_add hI123 hI4,
        hFourQ (lamP n), hFourQ (mu n), ← integral_sub (hIntE (lamP n)) (hIntE (mu n))]
      refine setIntegral_congr_fun hMeasQ fun ξ _ => ?_
      unfold quadKernel
      have hInner : inner ℝ (lamP n) ξ = inner ℝ (mu n) ξ + α n * ξ i₀ + β₂ n * ξ i₁ := by
        dsimp only [lamP, e₁, e₂]
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
        simp [EuclideanSpace.inner_single_left]
      have hExpP : Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (lamP n) ξ : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ (mu n) ξ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hInner]; congr 1; push_cast; ring
      rw [hExpP]
      have hE0 : Complex.exp (-Complex.I * ((2 * Real.pi * ξ i₀ * α n : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ i₀ : ℂ) * (α n : ℂ)) := by congr 1; push_cast; ring
      have hE1' : Complex.exp (-Complex.I * ((2 * Real.pi * ξ i₁ * β₂ n : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ i₁ : ℂ) * (β₂ n : ℂ)) := by congr 1; push_cast; ring
      rw [hE0, hE1']; push_cast; ring
    have hDelta0 : deltaHatEvalRd d Λ₀ φ = ∑' n : Fin d → ℤ, 𝓕 φ (mu n) := by
      unfold deltaHatEvalRd
      exact (Equiv.ofInjective mu hMuInj).tsum_eq (fun y => 𝓕 φ (y : Euc d)) |>.symm
    have hDeltaP : deltaHatEvalRd d Λ φ = ∑' n : Fin d → ℤ, 𝓕 φ (lamP n) := by
      unfold deltaHatEvalRd
      exact (Equiv.ofInjective lamP hLamInj).tsum_eq (fun y => 𝓕 φ (y : Euc d)) |>.symm
    have hSum12 := (hSumLin i₀ α).add (hSumLin i₁ β₂)
    have hSum123 := hSum12.add hSumQB
    have hDiffZero : (∑' n : Fin d → ℤ, 𝓕 φ (lamP n)) - (∑' n : Fin d → ℤ, 𝓕 φ (mu n)) = 0 := by
      rw [← hSumLamP.tsum_sub hSumMu]
      simp_rw [← hTermEq]
      rw [hSum123.tsum_add hSumQd, hSum12.tsum_add hSumQB, (hSumLin i₀ α).tsum_add (hSumLin i₁ β₂),
        ← hLinId i₀ α, ← hLinId i₁ β₂, ← hQBSwap, ← hQdSwap, hIntZero]
    have hV0 : ∑' n : Fin d → ℤ, 𝓕 φ (mu n) = 0 := by
      rw [← hDelta0]; exact hVanish0 φ ⟨hφCD, hφSupp, hφSub⟩
    rw [hDeltaP]
    linear_combination hDiffZero + hV0
  -- Extend from Hermitian φ to arbitrary φ ∈ C_c^∞(Q) by φ = φ₊ + I • φ₋
  intro φ ⟨hφCD, hφSupp, hφSub⟩
  let φp : Euc d → ℂ := fun ξ => (1 / 2 : ℂ) * (φ ξ + starRingEnd ℂ (φ (-ξ)))
  let φm : Euc d → ℂ := fun ξ => (-Complex.I / 2 : ℂ) * (φ ξ - starRingEnd ℂ (φ (-ξ)))
  have hSymQ : ∀ ξ : Euc d, ξ ∈ Q → -ξ ∈ Q := fun ξ h => by
    exact ⟨fun hd0 => by simpa [PiLp.neg_apply, abs_neg] using h.1 hd0,
      fun i hi => by simpa [PiLp.neg_apply, abs_neg] using h.2 i hi⟩
  have hSubNeg : tsupport (fun ξ => starRingEnd ℂ (φ (-ξ))) ⊆ Q := by
    have h1 : tsupport (fun ξ => starRingEnd ℂ (φ (-ξ))) ⊆ (Neg.neg) ⁻¹' (tsupport φ) := by
      refine closure_minimal (fun ξ hξ => ?_) (isClosed_closure.preimage continuous_neg)
      simp only [Function.mem_support, ne_eq, map_eq_zero] at hξ
      exact subset_closure hξ
    exact Subset.trans h1 fun ξ hξ => by have := hSymQ (-ξ) (hφSub hξ); rwa [neg_neg] at this
  have hφpSm : IsSmoothCompactSupportIn Q φp :=
    ⟨contDiff_const.mul (hφCD.add (Complex.conjCLE.contDiff.comp (hφCD.comp contDiff_neg))),
      (hφSupp.add ((hφSupp.comp_homeomorph (Homeomorph.neg (Euc d))).comp_left (map_zero _))).mul_left,
      Subset.trans tsupport_mul_subset_right (Subset.trans (tsupport_add _ _) (union_subset hφSub hSubNeg))⟩
  have hφmSm : IsSmoothCompactSupportIn Q φm :=
    ⟨contDiff_const.mul (hφCD.sub (Complex.conjCLE.contDiff.comp (hφCD.comp contDiff_neg))),
      (hφSupp.sub ((hφSupp.comp_homeomorph (Homeomorph.neg (Euc d))).comp_left (map_zero _))).mul_left,
      Subset.trans tsupport_mul_subset_right (Subset.trans (tsupport_sub _ _) (union_subset hφSub hSubNeg))⟩
  have hφpHerm : ∀ ξ : Euc d, φp (-ξ) = starRingEnd ℂ (φp ξ) := fun ξ => by
    dsimp only [φp]; rw [neg_neg, map_mul, map_add, starRingEnd_self_apply]
    simp only [map_div₀, map_one, map_ofNat]; ring
  have hφmHerm : ∀ ξ : Euc d, φm (-ξ) = starRingEnd ℂ (φm ξ) := fun ξ => by
    dsimp only [φm]; rw [neg_neg, map_mul, map_sub, starRingEnd_self_apply]
    simp only [map_div₀, map_neg, map_ofNat, Complex.conj_I]; ring
  have hDecomp : φ = fun ξ => φp ξ + Complex.I * φm ξ := by
    ext ξ; dsimp only [φp, φm]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [← mul_assoc, hI]; ring
  have hFourDecomp : ∀ y : Euc d, 𝓕 φ y = 𝓕 φp y + Complex.I * 𝓕 φm y := fun y => by
    rw [hDecomp]
    have hIntP : Integrable φp volume := hφpSm.1.continuous.integrable_of_hasCompactSupport hφpSm.2.1
    have hIntM : Integrable φm volume := hφmSm.1.continuous.integrable_of_hasCompactSupport hφmSm.2.1
    have hContE : Continuous (fun ξ : Euc d => (Real.fourierChar (-(inner ℝ ξ y)) : ℂ)) := by
      have hEq : (fun ξ : Euc d => (Real.fourierChar (-(inner ℝ ξ y)) : ℂ)) =
          fun ξ => Complex.exp (((2 * Real.pi * -(inner ℝ ξ y) : ℝ) : ℂ) * Complex.I) := by
        ext ξ; rw [Real.fourierChar_apply]
      rw [hEq]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const).neg)).mul
          continuous_const)
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    · exact hIntP.norm.mono'
        (hContE.aestronglyMeasurable.mul hφpSm.1.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
    · exact hIntM.norm.mono'
        (continuous_const.aestronglyMeasurable.mul
          (hContE.aestronglyMeasurable.mul hφmSm.1.continuous.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_I, one_mul, Circle.smul_def, smul_eq_mul, norm_mul,
            Circle.norm_coe, one_mul])
  have hSumP : Summable (fun y : Λ => 𝓕 φp (y : Euc d)) := by
    have h := (hSumAlong φp hφpSm.1 hφpSm.2.1).2
    exact (Equiv.ofInjective lamP hLamInj).summable_iff.mp h
  have hSumM : Summable (fun y : Λ => 𝓕 φm (y : Euc d)) := by
    have h := (hSumAlong φm hφmSm.1 hφmSm.2.1).2
    exact (Equiv.ofInjective lamP hLamInj).summable_iff.mp h
  have hVP := hVanishHerm φp hφpSm hφpHerm
  have hVM := hVanishHerm φm hφmSm hφmHerm
  unfold deltaHatEvalRd at hVP hVM ⊢
  simp_rw [hFourDecomp]
  rw [hSumP.tsum_add (hSumM.mul_left Complex.I), tsum_mul_left, hVP, hVM, mul_zero, add_zero]

/-- Any real even `F ∈ 𝒮(ℝ^d)` with `tsupport (𝓕 F) ⊆ axisSlab d a₁ b₁` tiles `ℝ^d` at level `0`
everywhere with centered tail decay whenever `Λ` has bounded density and `δ̂_Λ = 0` on `axisSlab d a₁ b₁`. -/
theorem tiles_everywhere_Rd_of_vanishes
    {d : ℕ} (hd : 1 ≤ d) {a₁ b₁ : ℝ} {Λ : Set (Euc d)}
    (hBD : BoundedDensityRd d Λ) (hVanish : FourierVanishesOnRd d Λ (axisSlab d a₁ b₁))
    (F : 𝓢(Euc d, ℂ)) (hSupp : tsupport (𝓕 (F : Euc d → ℂ)) ⊆ axisSlab d a₁ b₁) :
    TilesEverywhereWithTailRd d (fun x => F x) Λ 0 := by
  obtain ⟨CF, hCF0, hCF⟩ := schwartz_decay_Rd d F
  obtain ⟨hTileSum, hTileTail, hTileComp⟩ := tiles_tail_Rd_of_boundedDensity_decay hd hBD hCF0 hCF
  refine ⟨fun x => ⟨hTileSum x, ?_⟩, hTileTail, hTileComp⟩
  let gS : 𝓢(Euc d, ℂ) := 𝓕 F
  have hgEq : (gS : Euc d → ℂ) = 𝓕 (F : Euc d → ℂ) := SchwartzMap.fourier_coe F
  have hgCD : ContDiff ℝ (⊤ : ℕ∞) (gS : Euc d → ℂ) := gS.smooth ⊤
  have hBoxComp : IsCompact ((WithLp.ofLp : Euc d → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d => if i.val = 0 then Icc (-b₁) b₁ else Icc (-(1 / 4 : ℝ)) (1 / 4))) := by
    have hPiComp : IsCompact (Set.univ.pi fun i : Fin d =>
        if i.val = 0 then Icc (-b₁) b₁ else Icc (-(1 / 4 : ℝ)) (1 / 4)) :=
      isCompact_univ_pi fun _ => by split_ifs <;> exact isCompact_Icc
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.isCompact_preimage.mpr hPiComp
  have hgSupp : HasCompactSupport (gS : Euc d → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact hBoxComp
      (Subset.trans subset_closure (Subset.trans (by rwa [hgEq]) (axisSlab_subset_box hd a₁ b₁)))
  let φx : Euc d → ℂ := fun ξ =>
    (gS : Euc d → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))
  have hφxSm : IsSmoothCompactSupportIn (axisSlab d a₁ b₁) φx :=
    ⟨hgCD.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ x).contDiff))),
      hgSupp.mul_right,
      Subset.trans tsupport_mul_subset_left (by rwa [hgEq])⟩
  have hFourEq : ∀ y : Euc d, 𝓕 φx y = F (x - y) := fun y => by
    have hInv : F (x - y) = 𝓕⁻ (gS : Euc d → ℂ) (x - y) := by
      have h1 : 𝓕⁻ gS = F := FourierTransform.fourierInv_fourier_eq F
      rw [← h1, SchwartzMap.fourierInv_coe]
    rw [hInv, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [φx]
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (Complex.exp _) (gS ξ), mul_assoc, ← Complex.exp_add, mul_comm (gS ξ)]
    congr 2
    rw [inner_neg_right, inner_sub_right, real_inner_comm x ξ]
    push_cast; ring
  have hV := hVanish φx hφxSm
  unfold deltaHatEvalRd at hV
  simpa [hFourEq] using hV

/-- Geometric consequences of a Sidon coordinate-2 projection on `Λ = Set.range p`:
`ZeroParallelogram Λ`, `¬ IsAffineProductImage d Λ`, `HasTrivialTranslationSymmetry d Λ`,
and every hyperplane `{x_2 = c}` meets `Λ` in at most one point. -/
theorem zeroParallelogram_consequences
    {d : ℕ} (hd : 2 ≤ d)
    (p : (Fin d → ℤ) → Euc d)
    (hCoord1Inj : Function.Injective (fun n : Fin d → ℤ =>
      p n ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩))
    (hCoord1Sidon : ∀ n₁ n₂ n₃ n₄ : Fin d → ℤ,
      p n₁ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ + p n₄ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ =
        p n₂ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ + p n₃ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ →
      (n₁ = n₂ ∧ n₄ = n₃) ∨ (n₁ = n₃ ∧ n₄ = n₂)) :
    let Λ : Set (Euc d) := Set.range p
    ZeroParallelogram Λ ∧
    ¬ IsAffineProductImage d Λ ∧
    HasTrivialTranslationSymmetry d Λ ∧
    (∀ c : ℝ, Set.Subsingleton
      {x : Euc d | x ∈ Λ ∧ x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ = c}) := by
  set i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
  set Λ : Set (Euc d) := Set.range p
  have hpInj : Function.Injective p := fun n₁ n₂ h =>
    hCoord1Inj (congrArg (fun x : Euc d => x i₁) h)
  have hZP : ZeroParallelogram Λ := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ _ ⟨n₃, rfl⟩ _ ⟨n₄, rfl⟩ hSum
    have hC := congrArg (fun x : Euc d => x i₁) hSum
    simp only [PiLp.add_apply] at hC
    rcases hCoord1Sidon n₁ n₂ n₃ n₄ hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hNoAff : ¬ IsAffineProductImage d Λ := by
    rintro ⟨d₁, d₂, _, _, _, A, v, Γ₁, Γ₂, ⟨u₁, hu₁, u₂, hu₂, huNe⟩, ⟨w₁, hw₁, w₂, hw₂, hwNe⟩, hEq⟩
    have hMem : ∀ u ∈ Γ₁, ∀ w ∈ Γ₂, A (u, w) + v ∈ Λ := fun u hu w hw => by
      rw [hEq]; exact ⟨(u, w), ⟨hu, hw⟩, rfl⟩
    have hSum : (A (u₁, w₁) + v) + (A (u₂, w₂) + v) = (A (u₁, w₂) + v) + (A (u₂, w₁) + v) := by
      have hLin : A (u₁, w₁) + A (u₂, w₂) = A (u₁, w₂) + A (u₂, w₁) := by
        rw [← map_add, ← map_add]
        congr 1; ext <;> simp [add_comm]
      calc (A (u₁, w₁) + v) + (A (u₂, w₂) + v)
          = (A (u₁, w₁) + A (u₂, w₂)) + (v + v) := by abel
        _ = (A (u₁, w₂) + A (u₂, w₁)) + (v + v) := by rw [hLin]
        _ = (A (u₁, w₂) + v) + (A (u₂, w₁) + v) := by abel
    rcases hZP _ (hMem u₁ hu₁ w₁ hw₁) _ (hMem u₁ hu₁ w₂ hw₂) _ (hMem u₂ hu₂ w₁ hw₁) _ (hMem u₂ hu₂ w₂ hw₂) hSum
      with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hA : A (u₁, w₁) = A (u₁, w₂) := add_right_cancel h1
      have hPair : (u₁, w₁) = (u₁, w₂) := A.injective hA
      exact hwNe (congrArg Prod.snd hPair)
    · have hA : A (u₁, w₁) = A (u₂, w₁) := add_right_cancel h1
      have hPair : (u₁, w₁) = (u₂, w₁) := A.injective hA
      exact huNe (congrArg Prod.fst hPair)
  have hTriv : HasTrivialTranslationSymmetry d Λ := by
    intro v hTrans
    by_contra hv
    let x₁ : Euc d := p (fun _ => 0)
    let x₂ : Euc d := p (fun _ => 1)
    have hx₁ : x₁ ∈ Λ := ⟨fun _ => 0, rfl⟩
    have hx₂ : x₂ ∈ Λ := ⟨fun _ => 1, rfl⟩
    have hxNe : x₁ ≠ x₂ := fun h => by
      have h0 : (fun _ : Fin d => (0 : ℤ)) = fun _ => 1 := hpInj h
      have := congrFun h0 i₁; omega
    have hx₁v : x₁ + v ∈ Λ := by rw [← hTrans]; exact ⟨x₁, hx₁, rfl⟩
    have hx₂v : x₂ + v ∈ Λ := by rw [← hTrans]; exact ⟨x₂, hx₂, rfl⟩
    have hSum : x₁ + (x₂ + v) = (x₁ + v) + x₂ := by abel
    rcases hZP x₁ hx₁ (x₁ + v) hx₁v x₂ hx₂ (x₂ + v) hx₂v hSum with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : v = 0 := by
        have h := congrArg (fun z : Euc d => z - x₁) h1
        simp only [sub_self, add_sub_cancel_left] at h
        exact h.symm
      exact hv this
    · exact hxNe h1
  have hHyp : ∀ c : ℝ, Set.Subsingleton {x : Euc d | x ∈ Λ ∧ x i₁ = c} := by
    rintro c _ ⟨⟨n₁, rfl⟩, h1⟩ _ ⟨⟨n₂, rfl⟩, h2⟩
    have hn : n₁ = n₂ := hCoord1Inj (h1.trans h2.symm)
    rw [hn]
  exact ⟨hZP, hNoAff, hTriv, hHyp⟩

end Lane1
end KLLevelZero
end
