/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import KLLevelZero.Defs.SpectralObjects
public import KLLevelZero.Defs.ExternalInputs
public import KLLevelZero.Proofs.Lane2.Basic

/-!
# Proof of Proposition 3.5 (Linearization and Plateau Half-Integer Aliasing Obstructions)

1. Part (1): For any uniformly discrete injective `lam : ℤ → ℝ` and `J = [-b, -a] ∪ [a, b]`
   (`0 < a < b`), `sampleCoord J lam` automatically satisfies a Bessel upper bound on `L²(J)`
   (via Plancherel + 1D Sobolev on disjoint `δ`-intervals), and the orthogonal Hermitian
   decomposition `g = g₁ + i g₂` shows lower frame boundedness on `HermL2 J` is equivalent to
   `IsSamplingSetPW J lam`. Applying `LandauNecessaryDensity` yields `b - a ≤ D⁻(range lam) / 2`.
2. Part (2): Plateau half-integer aliasing wall (`(k/2) D ∈ (a, b) ⇒ ¬ IsSamplingSetPW J lam`),
   including the automatic fiber-multiplicity bound under `IsSamplingSetPW` (without assuming
   `lam` injective).
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Part 1 Helpers: `L¹ ∩ L²` Plancherel, Bessel Upper Bound & Hermitian Decomposition -/

lemma measurableSet_symBand (a b : ℝ) : MeasurableSet (symBand a b) :=
  measurableSet_Icc.union measurableSet_Icc

lemma neg_mem_symBand_iff {a b ξ : ℝ} : -ξ ∈ symBand a b ↔ ξ ∈ symBand a b := by
  simp only [symBand, mem_union, mem_Icc]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

lemma symBand_subset_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    symBand a b ⊆ Icc (-b) b := by
  rintro ξ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨h1, by linarith⟩
  · exact ⟨by linarith, h2⟩

lemma volume_symBand_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    volume (symBand a b) = ENNReal.ofReal (2 * (b - a)) := by
  have hdisj : Disjoint (Icc (-b) (-a)) (Icc a b) := by
    rw [Set.disjoint_iff]; intro x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
  rw [symBand, measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

lemma integrableOn_of_Lp_symBand {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    IntegrableOn (g : ℝ → ℂ) (symBand a b) volume := by
  have : IsFiniteMeasure (volume.restrict (symBand a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_symBand_eq ha hab]; exact ENNReal.ofReal_lt_top⟩
  exact (Lp.memLp g).integrable one_le_two

lemma fourierInv_eq_integral_cexp (φ : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ φ x = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * φ ξ := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_cexp]
  congr 1; ext ξ; congr 2; push_cast; ring

lemma lp_integral_norm_sq_eq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    Integrable (fun x : ℝ => ‖(f : ℝ → ℂ) x‖ ^ 2) μ ∧
    (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hint : Integrable (fun x : ℝ => ‖(f : ℝ → ℂ) x‖ ^ 2) μ :=
    (Lp.memLp f).norm.integrable_sq
  refine ⟨hint, ?_⟩
  have hinner : inner ℂ f f = ∫ x : ℝ, inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x) ∂μ :=
    L2.inner_def f f
  have hpt : ∀ z : ℂ, inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hi : Integrable (fun x : ℝ => inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x)) μ :=
    hint.ofReal.congr (Eventually.of_forall fun x => (hpt _).symm)
  have hre_int : (∫ x : ℝ, inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x) ∂μ).re =
      ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ := by
    have hcomm := (Complex.reCLM.integral_comp_comm hi).symm
    change (∫ x : ℝ, inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x) ∂μ).re =
      ∫ x : ℝ, (inner ℂ ((f : ℝ → ℂ) x) ((f : ℝ → ℂ) x)).re ∂μ at hcomm
    rw [hcomm]
    congr 1; ext x; rw [hpt, Complex.ofReal_re]
  have hre_self : (inner ℂ f f).re = ‖f‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using (@inner_self_eq_norm_sq ℂ _ _ _ _ f)
  rw [← hre_int, ← hinner, hre_self]

/-- `L¹ ∩ L²` Plancherel for the inverse Fourier transform `𝓕⁻`:
if `h ∈ L¹(ℝ) ∩ L²(ℝ)`, then `𝓕⁻ h ∈ L²(ℝ)` and `∫ ‖𝓕⁻ h‖² = ∫ ‖h‖²`. -/
lemma integral_norm_sq_fourierInv_eq {h : ℝ → ℂ} (h1 : Integrable h volume) (h2 : MemLp h 2 volume) :
    Integrable (fun x : ℝ => ‖𝓕⁻ h x‖ ^ 2) volume ∧
    (∫ x : ℝ, ‖𝓕⁻ h x‖ ^ 2) = ∫ ξ : ℝ, ‖h ξ‖ ^ 2 := by
  let hLp : Lp ℂ 2 volume := h2.toLp h
  let FLp : Lp ℂ 2 volume := 𝓕⁻ hLp
  have hF_cont : Continuous (𝓕⁻ h) := by
    have hmem1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr h1
    have heq : 𝓕⁻ h = fun x => Real.Lp.fourierTransform hmem1.toLp (-x) := by
      ext x
      rw [Real.fourierInv_eq_fourier_neg]
      exact (congrFun (Real.fourierTransform_toLp hmem1) (-x)).symm
    rw [heq]
    exact (Real.Lp.fourierTransform hmem1.toLp).continuous.comp continuous_neg
  have hF_loc : LocallyIntegrable (fun x : ℝ => (FLp : ℝ → ℂ) x - 𝓕⁻ h x) volume :=
    ((Lp.memLp FLp).locallyIntegrable one_le_two).sub hF_cont.locallyIntegrable
  have hae : (FLp : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ h := by
    suffices hzero : (fun x : ℝ => (FLp : ℝ → ℂ) x - 𝓕⁻ h x) =ᵐ[volume] 0 by
      filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc (fun φ hφ_diff hφ_supp => ?_)
    let φC : ℝ → ℂ := fun x => (φ x : ℂ)
    have hφC_diff : ContDiff ℝ (⊤ : ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ_diff
    have hφC_supp : HasCompactSupport φC := hφ_supp.comp_left Complex.ofReal_zero
    let φS : 𝓢(ℝ, ℂ) := hφC_supp.toSchwartzMap hφC_diff
    have hInt_F : (∫ x : ℝ, φ x • (FLp : ℝ → ℂ) x) = ∫ ξ : ℝ, h ξ * 𝓕⁻ (φS : ℝ → ℂ) ξ := by
      have h1' : (Lp.toTemperedDistribution FLp) φS = ∫ x : ℝ, (φS x) • (FLp : ℝ → ℂ) x :=
        MeasureTheory.Lp.toTemperedDistribution_apply FLp φS
      have h2' : (Lp.toTemperedDistribution FLp) φS = (𝓕⁻ (Lp.toTemperedDistribution hLp)) φS :=
        (congrArg (fun T : 𝓢'(ℝ, ℂ) => T φS) (MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq hLp)).symm
      have h3' : (𝓕⁻ (Lp.toTemperedDistribution hLp)) φS = (Lp.toTemperedDistribution hLp) (𝓕⁻ φS) := rfl
      have h4' : (Lp.toTemperedDistribution hLp) (𝓕⁻ φS) = ∫ ξ : ℝ, (𝓕⁻ (φS : ℝ → ℂ) ξ) • (hLp : ℝ → ℂ) ξ := by
        rw [MeasureTheory.Lp.toTemperedDistribution_apply hLp (𝓕⁻ φS), SchwartzMap.fourierInv_coe]
      have h5' : (∫ ξ : ℝ, (𝓕⁻ (φS : ℝ → ℂ) ξ) • (hLp : ℝ → ℂ) ξ) =
          ∫ ξ : ℝ, h ξ * 𝓕⁻ (φS : ℝ → ℂ) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp] with ξ hξ
        rw [hξ, smul_eq_mul, mul_comm]
      have h0' : (∫ x : ℝ, φ x • (FLp : ℝ → ℂ) x) = ∫ x : ℝ, (φS x) • (FLp : ℝ → ℂ) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [φS, φC, Complex.real_smul]
      rw [h0', ← h1', h2', h3', h4', h5']
    have hInt_pt : (∫ x : ℝ, φ x • (𝓕⁻ h x)) = ∫ ξ : ℝ, h ξ * 𝓕⁻ (φS : ℝ → ℂ) ξ := by
      have h0' : (∫ x : ℝ, φ x • (𝓕⁻ h x)) = ∫ x : ℝ, φC x * 𝓕⁻ h x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [φC, Complex.real_smul]
      rw [h0']
      have hFub_int : Integrable (fun p : ℝ × ℝ =>
          φC p.1 * (Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) * h p.2))
          (volume.prod volume) := by
        have hφC_int : Integrable φC volume := hφC_diff.continuous.integrable_of_hasCompactSupport hφC_supp
        refine Integrable.mono' (hφC_int.norm.mul_prod h1.norm) ?_ (Eventually.of_forall fun p => ?_)
        · have hc : Continuous (fun p : ℝ × ℝ =>
              Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) :=
            Complex.continuous_exp.comp
              (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
                (Complex.continuous_ofReal.comp continuous_fst)))
          exact (hφC_diff.continuous.comp continuous_fst).aestronglyMeasurable.mul
            (hc.aestronglyMeasurable.mul (h1.aestronglyMeasurable.comp_snd))
        · rw [norm_mul, norm_mul]
          have harg : 2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
              ((2 * Real.pi * p.2 * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc (∫ x : ℝ, φC x * 𝓕⁻ h x)
          = ∫ x : ℝ, ∫ ξ : ℝ, φC x * (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * h ξ) := by
            congr 1; ext x; rw [fourierInv_eq_integral_cexp, ← integral_const_mul]
        _ = ∫ ξ : ℝ, ∫ x : ℝ, φC x * (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * h ξ) :=
            integral_integral_swap hFub_int
        _ = ∫ ξ : ℝ, h ξ * 𝓕⁻ (φS : ℝ → ℂ) ξ := by
            congr 1; ext ξ
            rw [fourierInv_eq_integral_cexp, ← integral_const_mul]
            congr 1; ext x
            have : (φS : ℝ → ℂ) x = φC x := rfl
            rw [this]
            have hcomm : 2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) =
                2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) := by ring
            rw [hcomm]; ring
    have hsub_int : (∫ x : ℝ, φ x • ((FLp : ℝ → ℂ) x - 𝓕⁻ h x)) =
        (∫ x : ℝ, φ x • (FLp : ℝ → ℂ) x) - ∫ x : ℝ, φ x • (𝓕⁻ h x) := by
      have hi1 : Integrable (fun x : ℝ => φ x • (FLp : ℝ → ℂ) x) volume :=
        ((Lp.memLp FLp).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
          hφ_diff.continuous hφ_supp
      have hi2 : Integrable (fun x : ℝ => φ x • (𝓕⁻ h x)) volume :=
        hF_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          hφ_diff.continuous hφ_supp
      simp_rw [smul_sub]
      exact integral_sub hi1 hi2
    rw [hsub_int, hInt_F, hInt_pt, sub_self]
  have hF_sq := lp_integral_norm_sq_eq FLp
  have hh_sq := lp_integral_norm_sq_eq hLp
  have hnorm_isom : ‖FLp‖ = ‖hLp‖ := (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map hLp
  refine ⟨hF_sq.1.congr (by filter_upwards [hae] with x hx; rw [hx]), ?_⟩
  calc (∫ x : ℝ, ‖𝓕⁻ h x‖ ^ 2)
      = ∫ x : ℝ, ‖(FLp : ℝ → ℂ) x‖ ^ 2 := integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    _ = ‖FLp‖ ^ 2 := hF_sq.2
    _ = ‖hLp‖ ^ 2 := by rw [hnorm_isom]
    _ = ∫ ξ : ℝ, ‖(hLp : ℝ → ℂ) ξ‖ ^ 2 := hh_sq.2.symm
    _ = ∫ ξ : ℝ, ‖h ξ‖ ^ 2 := integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with ξ hξ; rw [hξ])

/-- Automatic Bessel upper bound on `symBand a b` for any uniformly discrete injective `lam : ℤ → ℝ`. -/
lemma bessel_upper_bound_of_uniformlyDiscrete
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {lam : ℤ → ℝ} (hUD : UniformlyDiscrete1D (Set.range lam)) (hInj : Function.Injective lam) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Lp ℂ 2 (volume.restrict (symBand a b)),
      Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ≤ B * ‖g‖ ^ 2 := by
  rcases hUD with ⟨δ, hδ, hsep⟩
  set J := symBand a b
  have hJ_meas : MeasurableSet J := measurableSet_symBand a b
  refine ⟨2 / δ + 4 * Real.pi ^ 2 * b ^ 2 * δ, by positivity, fun g => ?_⟩
  have hg_int : IntegrableOn (g : ℝ → ℂ) J volume := integrableOn_of_Lp_symBand ha hab g
  let gInd : ℝ → ℂ := J.indicator (g : ℝ → ℂ)
  let gInd' : ℝ → ℂ := J.indicator (fun ξ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * (g : ℝ → ℂ) ξ)
  let f : ℝ → ℂ := 𝓕⁻ gInd
  let f' : ℝ → ℂ := 𝓕⁻ gInd'
  have hf_eq : ∀ x : ℝ, f x = ∫ ξ in J, (g : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    intro x
    dsimp only [f]
    rw [fourierInv_eq_integral_cexp, ← integral_indicator hJ_meas]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ J
    · simp only [gInd, Set.indicator_of_mem hξ]; rw [mul_comm]; congr 2; ring
    · simp [gInd, Set.indicator_of_notMem hξ]
  have hf'_eq : ∀ x : ℝ, f' x = ∫ ξ in J, (2 * Real.pi * Complex.I * (ξ : ℂ)) * (g : ℝ → ℂ) ξ *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    intro x
    dsimp only [f']
    rw [fourierInv_eq_integral_cexp, ← integral_indicator hJ_meas]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ J
    · simp only [gInd', Set.indicator_of_mem hξ]
      have hcomm : 2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) = 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) := by ring
      rw [hcomm]; ring
    · simp [gInd', Set.indicator_of_notMem hξ]
  have hsample : ∀ n : ℤ, sampleCoord J lam g n = f (lam n) := fun n => by
    rw [sampleCoord, hf_eq]
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hf_fun : f = fun t : ℝ => ∫ ξ in J, (g : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) :=
      funext hf_eq
    rw [hf_fun, hf'_eq x]
    let F : ℝ → ℝ → ℂ := fun t ξ => (g : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
    let F' : ℝ → ℝ → ℂ := fun t ξ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * (g : ℝ → ℂ) ξ *
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
    have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) (volume.restrict J) :=
      Eventually.of_forall fun t => hg_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    have hF_int : Integrable (F x) (volume.restrict J) := by
      refine Integrable.mono' hg_int.norm (hF_meas.self_of_nhds) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]
      have harg : 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) = ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict J) := by
      have hc1 : Continuous (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ))) :=
        continuous_const.mul Complex.continuous_ofReal
      have hc2 : Continuous (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact (hc1.aestronglyMeasurable.mul hg_int.aestronglyMeasurable).mul hc2.aestronglyMeasurable
    have hbound_int : Integrable (fun ξ : ℝ => (2 * Real.pi * b) * ‖(g : ℝ → ℂ) ξ‖) (volume.restrict J) :=
      hg_int.norm.const_mul (2 * Real.pi * b)
    have hbound : ∀ᵐ ξ ∂(volume.restrict J), ∀ t ∈ Metric.ball x 1, ‖F' t ξ‖ ≤ (2 * Real.pi * b) * ‖(g : ℝ → ℂ) ξ‖ := by
      filter_upwards [ae_restrict_mem hJ_meas] with ξ hξ t _
      have hξb : |ξ| ≤ b := abs_le.mpr (symBand_subset_Icc ha hab hξ)
      dsimp [F']
      rw [norm_mul, norm_mul]
      have harg : 2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ) = ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm_pref : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
        simp [abs_of_pos Real.pi_pos, mul_assoc]
      rw [hnorm_pref]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξb (by positivity)) (norm_nonneg _)
    have hdiff_pt : ∀ᵐ ξ ∂(volume.restrict J), ∀ t ∈ Metric.ball x 1, HasDerivAt (fun s => F s ξ) (F' t ξ) t := by
      filter_upwards with ξ t _
      have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ))
          (2 * Real.pi * Complex.I * (ξ : ℂ)) t := by
        have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have := (hid.const_mul (2 * Real.pi * Complex.I)).mul_const (ξ : ℂ)
        simpa [mul_assoc] using this
      have h2 := h1.cexp.const_mul ((g : ℝ → ℂ) ξ)
      convert h2 using 1; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff_pt).2
  -- Plancherel bounds for f and f'
  have hgInd_int : Integrable gInd volume := (integrable_indicator_iff hJ_meas).mpr hg_int
  have hgInd_mem2 : MemLp gInd 2 volume := (memLp_indicator_iff_restrict hJ_meas.nullMeasurableSet).mpr (Lp.memLp g)
  have hgInd'_int : Integrable gInd' volume := by
    rw [integrable_indicator_iff hJ_meas]
    refine Integrable.mono' (hg_int.norm.const_mul (2 * Real.pi * b)) ?_ ?_
    · exact ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul hg_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hJ_meas] with ξ hξ
      have hξb : |ξ| ≤ b := abs_le.mpr (symBand_subset_Icc ha hab hξ)
      rw [norm_mul]
      have hnorm_pref : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
        simp [abs_of_pos Real.pi_pos, mul_assoc]
      rw [hnorm_pref]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξb (by positivity)) (norm_nonneg _)
  have hgInd'_mem2 : MemLp gInd' 2 volume := by
    refine MemLp.mono' (hgInd_mem2.norm.const_mul (2 * Real.pi * b)) hgInd'_int.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ J
    · have hξb : |ξ| ≤ b := abs_le.mpr (symBand_subset_Icc ha hab hξ)
      simp only [gInd', gInd, Set.indicator_of_mem hξ, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have h1 : 2 * Real.pi * |ξ| ≤ 2 * Real.pi * b := by gcongr
      nlinarith [norm_nonneg ((g : ℝ → ℂ) ξ)]
    · simp [gInd', gInd, Set.indicator_of_notMem hξ]
  obtain ⟨hf_sq_int, hf_sq_eq⟩ := integral_norm_sq_fourierInv_eq hgInd_int hgInd_mem2
  obtain ⟨hf'_sq_int, hf'_sq_eq⟩ := integral_norm_sq_fourierInv_eq hgInd'_int hgInd'_mem2
  have hg_norm_sq : (∫ ξ : ℝ, ‖gInd ξ‖ ^ 2) = ‖g‖ ^ 2 := by
    have h4 : (∫ ξ : ℝ, ‖gInd ξ‖ ^ 2) = ∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ ^ 2 := by
      rw [← integral_indicator hJ_meas]
      congr 1; ext ξ
      by_cases hξ : ξ ∈ J <;> simp [gInd, hξ]
    rw [h4, (lp_integral_norm_sq_eq g).2]
  have hf'_bound : (∫ x : ℝ, ‖f' x‖ ^ 2) ≤ (2 * Real.pi * b) ^ 2 * ‖g‖ ^ 2 := by
    rw [hf'_sq_eq, ← hg_norm_sq, ← integral_const_mul]
    refine integral_mono hgInd'_mem2.norm.integrable_sq (hgInd_mem2.norm.integrable_sq.const_mul _) (fun ξ => ?_)
    by_cases hξ : ξ ∈ J
    · have hξb : |ξ| ≤ b := abs_le.mpr (symBand_subset_Icc ha hab hξ)
      simp only [gInd', gInd, Set.indicator_of_mem hξ, norm_mul, mul_pow, Complex.norm_I, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ| ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg ξ) hξb 2
      have hpi : 0 ≤ 2 ^ 2 * Real.pi ^ 2 := by positivity
      have h1 : 2 ^ 2 * Real.pi ^ 2 * |ξ| ^ 2 ≤ 2 ^ 2 * Real.pi ^ 2 * b ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hpi
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖(g : ℝ → ℂ) ξ‖)
      linarith
    · simp [gInd', gInd, Set.indicator_of_notMem hξ]
  -- Continuity of f' (bounded Fourier integral of L¹ function)
  have hf'_cont : Continuous f' := by
    have hmem1 : MemLp gInd' 1 volume := memLp_one_iff_integrable.mpr hgInd'_int
    have heq : f' = fun x => Real.Lp.fourierTransform hmem1.toLp (-x) := by
      ext x; dsimp only [f']; rw [Real.fourierInv_eq_fourier_neg]
      exact (congrFun (Real.fourierTransform_toLp hmem1) (-x)).symm
    rw [heq]; exact (Real.Lp.fourierTransform hmem1.toLp).continuous.comp continuous_neg
  -- Per-interval 1D Sobolev bound on I_n = Ioo (lam n - δ / 2) (lam n + δ / 2)
  have hSobolev : ∀ n : ℤ,
      ‖f (lam n)‖ ^ 2 ≤ (2 / δ) * (∫ x in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f x‖ ^ 2) +
        δ * (∫ t in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f' t‖ ^ 2) := by
    intro n
    set c := lam n
    set In := Ioo (c - δ / 2) (c + δ / 2)
    have hpt : ∀ x ∈ In, ‖f c‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + δ * (∫ t in In, ‖f' t‖ ^ 2) := by
      intro x hx
      have hftc : ∫ t in c..x, f' t = f x - f c :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_f t) (hf'_cont.intervalIntegrable c x)
      have hfc : f c = f x - ∫ t in c..x, f' t := by linear_combination hftc
      have htri : ‖f c‖ ≤ ‖f x‖ + ‖∫ t in c..x, f' t‖ := by
        rw [hfc]; exact norm_sub_le _ _
      have hcs : ‖∫ t in c..x, f' t‖ ^ 2 ≤ (δ / 2) * (∫ t in In, ‖f' t‖ ^ 2) := by
        have hIoc_cs : ∀ a' b' : ℝ, a' ≤ b' → b' - a' ≤ δ / 2 → Ioc a' b' ⊆ In →
            (∫ t in Ioc a' b', ‖f' t‖) ^ 2 ≤ (δ / 2) * (∫ t in In, ‖f' t‖ ^ 2) := by
          intro a' b' hab' hlen hsub
          by_cases heq : a' = b'
          · subst heq
            simp only [Ioc_self, setIntegral_empty, sq, mul_zero]
            exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo (fun _ _ => mul_self_nonneg _))
          · have hLpos : 0 < b' - a' := lt_of_le_of_ne (sub_nonneg.mpr hab') (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
            set L := b' - a'
            set S := Ioc a' b'
            set I1 := ∫ t in S, ‖f' t‖
            set I2 := ∫ t in S, ‖f' t‖ ^ 2
            set A := I1 / L
            have hi1 : IntegrableOn (fun t : ℝ => ‖f' t‖) S volume := hf'_cont.norm.integrableOn_Ioc
            have hi2 : IntegrableOn (fun t : ℝ => ‖f' t‖ ^ 2) S volume := hf'_sq_int.integrableOn
            have hvolS : (volume S).toReal = L := by
              rw [Real.volume_Ioc, ENNReal.toReal_ofReal hLpos.le]
            have hsq_nn : 0 ≤ ∫ t in S, (‖f' t‖ - A) ^ 2 :=
              setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)
            have hexp : (fun t : ℝ => (‖f' t‖ - A) ^ 2) =
                fun t : ℝ => (‖f' t‖ ^ 2 - 2 * A * ‖f' t‖) + A ^ 2 := by ext t; ring
            have hadd1 := integral_add (hi2.sub (hi1.const_mul (2 * A)))
              (integrableOn_const (C := A ^ 2) (hs := measure_Ioc_lt_top.ne))
            have hsub1 := integral_sub hi2 (hi1.const_mul (2 * A))
            dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
            rw [hexp, hadd1, hsub1, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, hvolS] at hsq_nn
            have hI1_sq : I1 ^ 2 ≤ L * I2 := by
              have hsimp : I2 - 2 * (I1 / L) * I1 + L * (I1 / L) ^ 2 = I2 - I1 ^ 2 / L := by
                field_simp [hLpos.ne']; ring
              have hge : 0 ≤ I2 - I1 ^ 2 / L := by
                have : I2 - 2 * A * I1 + L * A ^ 2 = I2 - I1 ^ 2 / L := hsimp
                linarith
              have hle : I1 ^ 2 / L ≤ I2 := by linarith
              have := (div_le_iff₀ hLpos).mp hle
              linarith
            have hI2_le : I2 ≤ ∫ t in In, ‖f' t‖ ^ 2 :=
              setIntegral_mono_set hf'_sq_int.integrableOn
                (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
            calc I1 ^ 2 ≤ L * I2 := hI1_sq
              _ ≤ (δ / 2) * (∫ t in In, ‖f' t‖ ^ 2) :=
                  mul_le_mul hlen hI2_le (setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)) (by positivity)
        by_cases hcx : c ≤ x
        · have hle : ‖∫ t in c..x, f' t‖ ≤ ∫ t in Ioc c x, ‖f' t‖ := by
            rw [intervalIntegral.integral_of_le hcx]
            exact norm_integral_le_integral_norm _
          have hsub : Ioc c x ⊆ In := fun t ⟨ht1, ht2⟩ => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc ‖∫ t in c..x, f' t‖ ^ 2
              ≤ (∫ t in Ioc c x, ‖f' t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ ≤ (δ / 2) * (∫ t in In, ‖f' t‖ ^ 2) := hIoc_cs c x hcx (by linarith [hx.2]) hsub
        · push Not at hcx
          have hle : ‖∫ t in c..x, f' t‖ ≤ ∫ t in Ioc x c, ‖f' t‖ := by
            rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hcx.le]
            exact norm_integral_le_integral_norm _
          have hsub : Ioc x c ⊆ In := fun t ⟨ht1, ht2⟩ => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc ‖∫ t in c..x, f' t‖ ^ 2
              ≤ (∫ t in Ioc x c, ‖f' t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ ≤ (δ / 2) * (∫ t in In, ‖f' t‖ ^ 2) := hIoc_cs x c hcx.le (by linarith [hx.1]) hsub
      have hsq_tri : ‖f c‖ ^ 2 ≤ (‖f x‖ + ‖∫ t in c..x, f' t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2sq : (‖f x‖ + ‖∫ t in c..x, f' t‖) ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖∫ t in c..x, f' t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f x‖ - ‖∫ t in c..x, f' t‖)]
      linarith
    have hint_f : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2) In volume := hf_sq_int.integrableOn
    have hvol : (volume In).toReal = δ := by
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hint_le : (∫ _ in In, ‖f c‖ ^ 2) ≤
        ∫ x in In, (2 * ‖f x‖ ^ 2 + δ * (∫ t in In, ‖f' t‖ ^ 2)) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((hint_f.const_mul 2).add (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
        measurableSet_Ioo hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol,
      integral_add (hint_f.const_mul 2) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, hvol] at hint_le
    have hdiv := div_le_div_of_nonneg_right hint_le hδ.le
    have hlhs : δ * ‖f c‖ ^ 2 / δ = ‖f c‖ ^ 2 := by field_simp [hδ.ne']
    have hrhs : (2 * (∫ x in In, ‖f x‖ ^ 2) + δ * (δ * (∫ t in In, ‖f' t‖ ^ 2))) / δ =
        (2 / δ) * (∫ x in In, ‖f x‖ ^ 2) + δ * (∫ t in In, ‖f' t‖ ^ 2) := by field_simp [hδ.ne']
    linarith
  -- Disjointness of I_n = Ioo (lam n - δ / 2) (lam n + δ / 2)
  have hdisj : Pairwise (fun m n : ℤ =>
      Disjoint (Ioo (lam m - δ / 2) (lam m + δ / 2)) (Ioo (lam n - δ / 2) (lam n + δ / 2))) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    intro x ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩
    have hne : lam m ≠ lam n := fun h => hmn (hInj h)
    have hge : δ ≤ |lam m - lam n| := hsep (lam m) ⟨m, rfl⟩ (lam n) ⟨n, rfl⟩ hne
    have hlt : |lam m - lam n| < δ := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  have hfin_bound : ∀ F : Finset ℤ,
      ∑ n ∈ F, ‖sampleCoord J lam g n‖ ^ 2 ≤ (2 / δ + 4 * Real.pi ^ 2 * b ^ 2 * δ) * ‖g‖ ^ 2 := by
    intro F
    simp_rw [hsample]
    have hsum1 : (∑ n ∈ F, ∫ x in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f x‖ ^ 2) ≤ ‖g‖ ^ 2 := by
      rw [← integral_biUnion_finset F (fun _ _ => measurableSet_Ioo)
        (fun m _ n _ hmn => hdisj hmn) (fun _ _ => hf_sq_int.integrableOn)]
      rw [← hg_norm_sq, ← hf_sq_eq]
      exact setIntegral_le_integral hf_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
    have hsum2 : (∑ n ∈ F, ∫ t in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f' t‖ ^ 2) ≤
        (2 * Real.pi * b) ^ 2 * ‖g‖ ^ 2 := by
      rw [← integral_biUnion_finset F (fun _ _ => measurableSet_Ioo)
        (fun m _ n _ hmn => hdisj hmn) (fun _ _ => hf'_sq_int.integrableOn)]
      exact (setIntegral_le_integral hf'_sq_int (Eventually.of_forall fun _ => sq_nonneg _)).trans hf'_bound
    calc ∑ n ∈ F, ‖f (lam n)‖ ^ 2
        ≤ ∑ n ∈ F, ((2 / δ) * (∫ x in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f x‖ ^ 2) +
            δ * (∫ t in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f' t‖ ^ 2)) :=
          Finset.sum_le_sum (fun n _ => hSobolev n)
      _ = (2 / δ) * (∑ n ∈ F, ∫ x in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f x‖ ^ 2) +
            δ * (∑ n ∈ F, ∫ t in Ioo (lam n - δ / 2) (lam n + δ / 2), ‖f' t‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (2 / δ) * ‖g‖ ^ 2 + δ * ((2 * Real.pi * b) ^ 2 * ‖g‖ ^ 2) := by
          gcongr
      _ = (2 / δ + 4 * Real.pi ^ 2 * b ^ 2 * δ) * ‖g‖ ^ 2 := by ring
  have hsumm : Summable (fun n : ℤ => ‖sampleCoord J lam g n‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-! ### Hermitian Decomposition (`g = g₁ + i g₂`) and Proof of Proposition 3.5(1) -/

/-- Negation preserves the restricted Lebesgue measure on the symmetric band `J = symBand a b`. -/
lemma measurePreserving_neg_symBand (a b : ℝ) :
    MeasurePreserving (fun ξ : ℝ => -ξ) (volume.restrict (symBand a b)) (volume.restrict (symBand a b)) := by
  have hpre : (fun ξ : ℝ => -ξ) ⁻¹' (symBand a b) = symBand a b := by
    ext ξ; exact neg_mem_symBand_iff
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  simpa [hpre] using hmp.restrict_preimage (measurableSet_symBand a b)

/-- Every `g ∈ L²(J)` decomposes orthogonally as `g = g₁ + I • g₂` with `g₁, g₂ ∈ HermL2 J`,
`‖g‖² = ‖g₁‖² + ‖g₂‖²`, and `‖sampleCoord J lam g n‖² = ‖sampleCoord J lam g₁ n‖² + ‖sampleCoord J lam g₂ n‖²`. -/
lemma setIntegral_comp_neg_symBand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (F : ℝ → E) :
    (∫ ξ in symBand a b, F (-ξ)) = ∫ ξ in symBand a b, F ξ := by
  rw [← integral_indicator (measurableSet_symBand a b), ← integral_indicator (measurableSet_symBand a b)]
  have heq : (fun ξ : ℝ => (symBand a b).indicator (fun t => F (-t)) ξ) =
      fun ξ : ℝ => (symBand a b).indicator F (-ξ) := by
    ext ξ
    by_cases hξ : ξ ∈ symBand a b
    · simp [Set.indicator_of_mem hξ, Set.indicator_of_mem (neg_mem_symBand_iff.mpr hξ)]
    · simp [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt neg_mem_symBand_iff.mp hξ)]
  rw [heq]
  simpa using Measure.integral_comp_mul_left ((symBand a b).indicator F) (-1)

lemma hermitian_decomp_symBand {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (lam : ℤ → ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    ∃ g₁ g₂ : Lp ℂ 2 (volume.restrict (symBand a b)),
      g₁ ∈ HermL2 (symBand a b) ∧ g₂ ∈ HermL2 (symBand a b) ∧
      ‖g‖ ^ 2 = ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 ∧
      ∀ n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2 =
        ‖sampleCoord (symBand a b) lam g₁ n‖ ^ 2 + ‖sampleCoord (symBand a b) lam g₂ n‖ ^ 2 := by
  let J := symBand a b
  have hJ_meas : MeasurableSet J := measurableSet_symBand a b
  have hmp := measurePreserving_neg_symBand a b
  let gNeg : ℝ → ℂ := fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))
  have hgNeg_mem : MemLp gNeg 2 (volume.restrict J) := by
    have hcomp : MemLp (fun ξ => (g : ℝ → ℂ) (-ξ)) 2 (volume.restrict J) :=
      (Lp.memLp g).comp_measurePreserving hmp
    refine MemLp.mono' hcomp.norm (Complex.continuous_conj.comp_aestronglyMeasurable hcomp.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ξ => by simp [gNeg]
  let f₁ : ℝ → ℂ := fun ξ => ((1 / 2 : ℝ) : ℂ) * ((g : ℝ → ℂ) ξ + gNeg ξ)
  let f₂ : ℝ → ℂ := fun ξ => (-Complex.I / 2) * ((g : ℝ → ℂ) ξ - gNeg ξ)
  have hf₁_mem : MemLp f₁ 2 (volume.restrict J) :=
    ((Lp.memLp g).add hgNeg_mem).const_mul _
  have hf₂_mem : MemLp f₂ 2 (volume.restrict J) :=
    ((Lp.memLp g).sub hgNeg_mem).const_mul _
  let g₁ : Lp ℂ 2 (volume.restrict J) := hf₁_mem.toLp f₁
  let g₂ : Lp ℂ 2 (volume.restrict J) := hf₂_mem.toLp f₂
  have hf₁_herm : ∀ ξ : ℝ, f₁ (-ξ) = starRingEnd ℂ (f₁ ξ) := fun ξ => by
    simp only [f₁, gNeg, neg_neg, map_mul, map_add, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  have hf₂_herm : ∀ ξ : ℝ, f₂ (-ξ) = starRingEnd ℂ (f₂ ξ) := fun ξ => by
    simp only [f₂, gNeg, neg_neg, map_mul, map_sub, map_div₀, map_neg, Complex.conj_I,
      map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hg₁_herm : g₁ ∈ HermL2 J := by
    have h1 := hf₁_mem.coeFn_toLp
    have h2 : (fun ξ => (g₁ : ℝ → ℂ) (-ξ)) =ᵐ[volume.restrict J] (fun ξ => f₁ (-ξ)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ2, hξ1, hf₁_herm ξ]
  have hg₂_herm : g₂ ∈ HermL2 J := by
    have h1 := hf₂_mem.coeFn_toLp
    have h2 : (fun ξ => (g₂ : ℝ → ℂ) (-ξ)) =ᵐ[volume.restrict J] (fun ξ => f₂ (-ξ)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ2, hξ1, hf₂_herm ξ]
  have hrecon : ∀ ξ : ℝ, (g : ℝ → ℂ) ξ = f₁ ξ + Complex.I * f₂ ξ := fun ξ => by
    dsimp [f₁, f₂]
    have hI2 : Complex.I * (-Complex.I) = 1 := by simp
    calc (g : ℝ → ℂ) ξ
        = (1 / 2 : ℂ) * ((g : ℝ → ℂ) ξ + gNeg ξ) + (1 / 2 : ℂ) * ((g : ℝ → ℂ) ξ - gNeg ξ) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * ((g : ℝ → ℂ) ξ + gNeg ξ) +
            Complex.I * ((-Complex.I / 2) * ((g : ℝ → ℂ) ξ - gNeg ξ)) := by
          push_cast; linear_combination -(((g : ℝ → ℂ) ξ - gNeg ξ) / 2) * hI2
  have hnorm_sq_Lp : ∀ h : Lp ℂ 2 (volume.restrict J), (∫ ξ in J, ‖(h : ℝ → ℂ) ξ‖ ^ 2) = ‖h‖ ^ 2 :=
    fun h => (lp_integral_norm_sq_eq h).2
  have hcross_zero : (∫ ξ in J, (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re) = 0 := by
    have hodd : ∀ ξ : ℝ, (f₁ (-ξ) * starRingEnd ℂ (Complex.I * f₂ (-ξ))).re =
        -(f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re := by
      intro ξ
      rw [hf₁_herm ξ, hf₂_herm ξ]
      have hconj_eq : starRingEnd ℂ (f₁ ξ) * starRingEnd ℂ (Complex.I * starRingEnd ℂ (f₂ ξ)) =
          -(starRingEnd ℂ (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ))) := by
        simp only [map_mul, map_neg, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rw [hconj_eq, Complex.neg_re, Complex.conj_re]
    have hneg_eq : (∫ ξ in J, (f₁ (-ξ) * starRingEnd ℂ (Complex.I * f₂ (-ξ))).re) =
        ∫ ξ in J, (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re :=
      setIntegral_comp_neg_symBand a b (fun ξ => (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re)
    have hneg_eq2 : (∫ ξ in J, (f₁ (-ξ) * starRingEnd ℂ (Complex.I * f₂ (-ξ))).re) =
        -(∫ ξ in J, (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re) := by
      simp_rw [hodd, integral_neg]
    linarith
  have hnorm_eq : ‖g‖ ^ 2 = ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 := by
    rw [← hnorm_sq_Lp g, ← hnorm_sq_Lp g₁, ← hnorm_sq_Lp g₂]
    have h1 : (∫ ξ in J, ‖(g₁ : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ in J, ‖f₁ ξ‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hf₁_mem.coeFn_toLp] with ξ hξ; rw [hξ])
    have h2 : (∫ ξ in J, ‖(g₂ : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ in J, ‖f₂ ξ‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hf₂_mem.coeFn_toLp] with ξ hξ; rw [hξ])
    rw [h1, h2]
    have hpt : ∀ ξ : ℝ, ‖(g : ℝ → ℂ) ξ‖ ^ 2 =
        ‖f₁ ξ‖ ^ 2 + ‖f₂ ξ‖ ^ 2 + 2 * (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re := by
      intro ξ
      rw [hrecon ξ]
      have hsq : ∀ z w : ℂ, ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * starRingEnd ℂ w).re := by
        intro z w
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add]
      rw [hsq (f₁ ξ) (Complex.I * f₂ ξ), norm_mul (Complex.I) (f₂ ξ), Complex.norm_I, one_mul]
    have hi1 : Integrable (fun ξ => ‖f₁ ξ‖ ^ 2) (volume.restrict J) := hf₁_mem.norm.integrable_sq
    have hi2 : Integrable (fun ξ => ‖f₂ ξ‖ ^ 2) (volume.restrict J) := hf₂_mem.norm.integrable_sq
    have hi3 : Integrable (fun ξ => 2 * (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re) (volume.restrict J) := by
      have heq3 : (fun ξ => 2 * (f₁ ξ * starRingEnd ℂ (Complex.I * f₂ ξ)).re) =
          fun ξ => ‖(g : ℝ → ℂ) ξ‖ ^ 2 - (‖f₁ ξ‖ ^ 2 + ‖f₂ ξ‖ ^ 2) := by
        ext ξ; linarith [hpt ξ]
      rw [heq3]
      exact (Lp.memLp g).norm.integrable_sq.sub (hi1.add hi2)
    simp_rw [hpt]
    have hadd1 := integral_add (hi1.add hi2) hi3
    have hadd2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, hcross_zero, mul_zero, add_zero]
  have hreal_sample : ∀ f : ℝ → ℂ, (∀ ξ, f (-ξ) = starRingEnd ℂ (f ξ)) →
      ∀ n : ℤ, (sampleCoord J lam f n).im = 0 := by
    intro f hf n
    have hconj : starRingEnd ℂ (sampleCoord J lam f n) = sampleCoord J lam f n := by
      rw [sampleCoord, ← integral_conj]
      have h1 : (fun ξ : ℝ => starRingEnd ℂ (f ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)))) =
          fun ξ : ℝ => f (-ξ) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((-ξ : ℝ) : ℂ)) := by
        ext ξ
        rw [map_mul, ← hf ξ, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [h1]
      exact setIntegral_comp_neg_symBand a b
        (fun ξ => f ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)))
    exact Complex.conj_eq_iff_im.mp hconj
  refine ⟨g₁, g₂, hg₁_herm, hg₂_herm, hnorm_eq, fun n => ?_⟩
  have hs1 : sampleCoord J lam (g₁ : ℝ → ℂ) n = sampleCoord J lam f₁ n := by
    refine integral_congr_ae ?_
    filter_upwards [hf₁_mem.coeFn_toLp] with ξ hξ; rw [hξ]
  have hs2 : sampleCoord J lam (g₂ : ℝ → ℂ) n = sampleCoord J lam f₂ n := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂_mem.coeFn_toLp] with ξ hξ; rw [hξ]
  have hs_add : sampleCoord J lam (g : ℝ → ℂ) n =
      sampleCoord J lam f₁ n + Complex.I * sampleCoord J lam f₂ n := by
    rw [sampleCoord, sampleCoord, sampleCoord, ← integral_const_mul]
    have : IsFiniteMeasure (volume.restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_symBand_eq ha hab]; exact ENNReal.ofReal_lt_top⟩
    have hi_exp : ∀ f : ℝ → ℂ, IntegrableOn f J volume →
        IntegrableOn (fun ξ => f ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) J volume := by
      intro f hf
      refine Integrable.mono' hf.norm ?_ (Eventually.of_forall fun ξ => ?_)
      · exact hf.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      · rw [norm_mul]
        have harg : 2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ) =
            ((2 * Real.pi * lam n * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := hi_exp f₁ (hf₁_mem.integrable one_le_two)
    have h2 := (hi_exp f₂ (hf₂_mem.integrable one_le_two)).const_mul Complex.I
    rw [← integral_add h1 h2]
    congr 1; ext ξ; rw [hrecon ξ]; ring
  rw [hs_add, hs1, hs2]
  have him1 := hreal_sample f₁ hf₁_herm n
  have him2 := hreal_sample f₂ hf₂_herm n
  set z₁ := sampleCoord J lam f₁ n
  set z₂ := sampleCoord J lam f₂ n
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, him1, him2]
  ring

/-- **Proposition 3.5 (Part 1):** Real-Hermitian sampling lower bound iff `IsSamplingSetPW J lam`,
and Landau's density bound `b - a ≤ D⁻(range lam) / 2`. -/
theorem prop_3_5_part1
    (a b : ℝ) (lam : ℤ → ℝ) (ha : 0 < a) (hab : a < b)
    (hUD : UniformlyDiscrete1D (Set.range lam)) (hInj : Function.Injective lam) :
    ((∃ A : ℝ, 0 < A ∧ ∀ g : Lp ℂ 2 (volume.restrict (symBand a b)),
        g ∈ HermL2 (symBand a b) →
        Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
        A * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2)) ↔
      IsSamplingSetPW (symBand a b) lam) ∧
    (LandauNecessaryDensity →
      IsSamplingSetPW (symBand a b) lam →
      b - a ≤ lowerBeurlingDensity1D (Set.range lam) / 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA, hlow⟩
    obtain ⟨B₀, hB₀, hBessel⟩ := bessel_upper_bound_of_uniformlyDiscrete ha hab hUD hInj
    refine ⟨A, max A B₀, hA, le_max_left _ _, fun g => ?_⟩
    obtain ⟨g₁, g₂, hg₁, hg₂, hnorm, hcoord⟩ := hermitian_decomp_symBand ha hab lam g
    have hs1 := (hlow g₁ hg₁).1
    have hs2 := (hlow g₂ hg₂).1
    have hlow1 := (hlow g₁ hg₁).2
    have hlow2 := (hlow g₂ hg₂).2
    have hB := hBessel g
    refine ⟨hB.1, ?_, hB.2.trans (mul_le_mul_of_nonneg_right (le_max_right A B₀) (sq_nonneg _))⟩
    simp_rw [hcoord]
    rw [hs1.tsum_add hs2, hnorm]
    linarith
  · rintro ⟨A, _, hA, _, hS⟩
    exact ⟨A, hA, fun g _ => ⟨(hS g).1, (hS g).2.1⟩⟩
  · intro hLandau hS
    have h1 := hLandau a b ha hab lam hUD hInj hS
    linarith

/-! ### Part 2: Plateau Half-Integer Aliasing Wall -/

/-- Under `IsSamplingSetPW (symBand a b) lam` (with upper frame bound `B`), every fiber
`{n : ℤ | lam n = x}` is finite of size at most `⌈B / (2 (b - a))⌉₊`. -/
lemma fiber_card_le_of_isSamplingSetPW
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {lam : ℤ → ℝ}
    {A B : ℝ}
    (hFrame : ∀ g : Lp ℂ 2 (volume.restrict (symBand a b)),
      Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
      A * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ≤ B * ‖g‖ ^ 2)
    (x : ℝ) :
    {n : ℤ | lam n = x}.Finite ∧ {n : ℤ | lam n = x}.ncard ≤ Nat.ceil (B / (2 * (b - a))) := by
  set J := symBand a b
  have hJ_meas : MeasurableSet J := measurableSet_symBand a b
  have : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_symBand_eq ha hab]; exact ENNReal.ofReal_lt_top⟩
  let gx_fn : ℝ → ℂ := fun ξ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
  have hgx_norm1 : ∀ ξ : ℝ, ‖gx_fn ξ‖ = 1 := fun ξ => by
    have harg : -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) = ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [gx_fn]; rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hgx_mem : MemLp gx_fn 2 (volume.restrict J) :=
    MemLp.of_bound (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      1 (Eventually.of_forall fun ξ => by rw [hgx_norm1])
  let gx : Lp ℂ 2 (volume.restrict J) := hgx_mem.toLp gx_fn
  have hgx_norm_sq : ‖gx‖ ^ 2 = 2 * (b - a) := by
    rw [← (lp_integral_norm_sq_eq gx).2]
    have hae : (fun ξ : ℝ => ‖(gx : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume.restrict J] (fun _ => (1 : ℝ)) := by
      filter_upwards [hgx_mem.coeFn_toLp] with ξ hξ; rw [hξ, hgx_norm1]; norm_num
    rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, volume_symBand_eq ha hab,
      ENNReal.toReal_ofReal (by linarith)]
    simp
  have hsample_eq : ∀ n : ℤ, lam n = x → ‖sampleCoord J lam (gx : ℝ → ℂ) n‖ = 2 * (b - a) := by
    intro n hn
    have hae : (fun ξ : ℝ => (gx : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =ᵐ[volume.restrict J]
        (fun _ => (1 : ℂ)) := by
      filter_upwards [hgx_mem.coeFn_toLp] with ξ hξ
      rw [hξ, hn]; dsimp only [gx_fn]; rw [← Complex.exp_add]
      have : -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [sampleCoord, integral_congr_ae hae, setIntegral_const, Measure.real_def, volume_symBand_eq ha hab,
      ENNReal.toReal_ofReal (by linarith)]
    rw [Complex.real_smul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2 * (b - a) by linarith)]
  obtain ⟨hsumm, _, hupper⟩ := hFrame gx
  rw [hgx_norm_sq] at hupper
  have hfin_card : ∀ F : Finset ℤ, (∀ n ∈ F, lam n = x) → F.card ≤ Nat.ceil (B / (2 * (b - a))) := by
    intro F hF
    have hsum_le : (F.card : ℝ) * (2 * (b - a)) ^ 2 ≤ B * (2 * (b - a)) := by
      calc (F.card : ℝ) * (2 * (b - a)) ^ 2
          = ∑ _n ∈ F, (2 * (b - a)) ^ 2 := by simp
        _ = ∑ n ∈ F, ‖sampleCoord J lam (gx : ℝ → ℂ) n‖ ^ 2 :=
            Finset.sum_congr rfl (fun n hn => by rw [hsample_eq n (hF n hn)])
        _ ≤ ∑' n : ℤ, ‖sampleCoord J lam (gx : ℝ → ℂ) n‖ ^ 2 :=
            hsumm.sum_le_tsum F (fun _ _ => sq_nonneg _)
        _ ≤ B * (2 * (b - a)) := hupper
    have hpos : 0 < 2 * (b - a) := by linarith
    have hle : (F.card : ℝ) ≤ B / (2 * (b - a)) := by
      rw [le_div_iff₀ hpos]
      have : (F.card : ℝ) * (2 * (b - a)) * (2 * (b - a)) ≤ B * (2 * (b - a)) := by linarith
      exact le_of_mul_le_mul_right this hpos
    have hceil_le : (F.card : ℝ) ≤ (Nat.ceil (B / (2 * (b - a))) : ℝ) := hle.trans (Nat.le_ceil _)
    exact_mod_cast hceil_le
  have hfin : {n : ℤ | lam n = x}.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.ceil (B / (2 * (b - a))) + 1)
    have hle := hfin_card F (fun n hn => hFsub hn)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hfin_card hfin.toFinset (fun n hn => hfin.mem_toFinset.mp hn)

/-- Helper for Proposition 3.5 Part 2: sum a `(1 + |lam n - c|)^(-2)` bound over `ℤ`
using a uniform unit-bin index-cardinality bound `K`. -/
lemma tsum_le_of_bin_card_decay_sq
    {lam : ℤ → ℝ} {K : ℕ}
    (hIdx_bin : ∀ u : ℝ, {n : ℤ | lam n ∈ Ico u (u + 1)}.Finite ∧ {n : ℤ | lam n ∈ Ico u (u + 1)}.ncard ≤ K)
    {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) {C : ℝ} (hC : 0 ≤ C) (c : ℝ)
    (hg_bd : ∀ n : ℤ, g n ≤ C / (1 + |lam n - c|) ^ 2) :
    (∑' n : ℤ, g n) ≤ (K : ℝ) * (4 * C) * (∑' m : ℤ, (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by
  let f : ℤ → ℤ := fun n => Int.floor (lam n - c)
  have hfiber_fin : ∀ m : ℤ, Finite {n : ℤ // f n = m} := by
    intro m
    have hbin := (hIdx_bin (c + m)).1
    let emb : {n : ℤ // f n = m} → ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) :=
      fun ⟨n, hn⟩ => ⟨n, by
        have h1 : (m : ℝ) ≤ lam n - c := hn ▸ Int.floor_le (lam n - c)
        have h2 : lam n - c < (m : ℝ) + 1 := hn ▸ Int.lt_floor_add_one (lam n - c)
        exact ⟨by linarith, by linarith⟩⟩
    have hinj : Function.Injective emb := fun a b hab =>
      Subtype.ext (congrArg (fun p : ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) => (p : ℤ)) hab)
    have : Finite ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) := hbin.to_subtype
    exact Finite.of_injective emb hinj
  have hfiber_sum : ∀ m : ℤ,
      (∑' n : {q : ℤ // f q = m}, g n.1) ≤ (K : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by
    intro m
    let : Fintype {q : ℤ // f q = m} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hpt : ∀ n : {q : ℤ // f q = m},
        g n.1 ≤ (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by
      intro n
      have hge := one_add_abs_ge_half_of_floor (x := c) (y := lam n.1) n.2
      rw [abs_sub_comm] at hge
      have hpos : 0 < (1 + |(m : ℝ)|) / 2 := by positivity
      have hsq : ((1 + |(m : ℝ)|) / 2) ^ 2 ≤ (1 + |lam n.1 - c|) ^ 2 :=
        pow_le_pow_left₀ hpos.le hge 2
      calc g n.1
          ≤ C / (1 + |lam n.1 - c|) ^ 2 := hg_bd n.1
        _ ≤ C / ((1 + |(m : ℝ)|) / 2) ^ 2 :=
            div_le_div_of_nonneg_left hC (pow_pos hpos 2) hsq
        _ = (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by
            have hne : (1 + |(m : ℝ)|) ≠ 0 := by positivity
            field_simp [hne]; ring
    have hcard : Fintype.card {q : ℤ // f q = m} ≤ K := by
      have hbin := hIdx_bin (c + m)
      let emb : {q : ℤ // f q = m} → ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) :=
        fun ⟨n, hn⟩ => ⟨n, by
          have h1 : (m : ℝ) ≤ lam n - c := hn ▸ Int.floor_le (lam n - c)
          have h2 : lam n - c < (m : ℝ) + 1 := hn ▸ Int.lt_floor_add_one (lam n - c)
          exact ⟨by linarith, by linarith⟩⟩
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (congrArg (fun p : ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) => (p : ℤ)) hab)
      let : Fintype ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) := hbin.1.fintype
      calc Fintype.card {q : ℤ // f q = m}
          ≤ Fintype.card ({n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)} : Set ℤ) :=
            Fintype.card_le_of_injective emb hinj
        _ = {n : ℤ | lam n ∈ Ico (c + m) (c + m + 1)}.ncard := by
            rw [Set.ncard_eq_toFinset_card _ hbin.1]
            exact (Set.Finite.card_toFinset _).symm
        _ ≤ K := hbin.2
    calc ∑ n : {q : ℤ // f q = m}, g n.1
        ≤ ∑ _n : {q : ℤ // f q = m}, (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) :=
          Finset.sum_le_sum (fun n _ => hpt n)
      _ = (Fintype.card {q : ℤ // f q = m} : ℝ) * ((4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2)) := by simp
      _ ≤ (K : ℝ) * ((4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = (K : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := by ring
  have hsum_m : Summable (fun m : ℤ => ∑' n : {q : ℤ // f q = m}, g n.1) := by
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => hg_nn _)) hfiber_sum ?_
    exact summable_inv_one_add_abs_int_sq.mul_left _
  have hsum_sigma : Summable (fun p : (m : ℤ) × {q : ℤ // f q = m} => g p.2.1) :=
    (summable_sigma_of_nonneg (fun _ => hg_nn _)).mpr
      ⟨fun m => by have := hfiber_fin m; exact Summable.of_finite, hsum_m⟩
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq]
  have heq_s : (fun p : (m : ℤ) × {q : ℤ // f q = m} => g ((Equiv.sigmaFiberEquiv f) p)) =
      fun p : (m : ℤ) × {q : ℤ // f q = m} => g p.2.1 := rfl
  rw [heq_s, hsum_sigma.tsum_sigma' (fun m => by have := hfiber_fin m; exact Summable.of_finite)]
  calc _ ≤ ∑' m : ℤ, (K : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) :=
        hsum_m.tsum_le_tsum hfiber_sum (summable_inv_one_add_abs_int_sq.mul_left _)
    _ = (K : ℝ) * (4 * C) * (∑' m : ℤ, (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2) := tsum_mul_left

/-- **Proposition 3.5 (Part 2):** Plateau half-integer aliasing wall (`main.tex` L1085–1092). -/
theorem prop_3_5_part2
    (a b D : ℝ) (k : ℕ) (lam : ℤ → ℝ)
    (ha : 0 < a) (hab : a < b) (hD : 0 < D) (hk : 1 ≤ k)
    (hBD : BoundedDensity1D (Set.range lam))
    (hxi_lo : a < ((k : ℝ) / 2) * D) (hxi_hi : ((k : ℝ) / 2) * D < b)
    (hPlat : ∃ (c τ L : ℕ → ℝ), Tendsto L atTop atTop ∧
      ∀ j : ℕ, ∀ n : ℤ, |lam n - c j| ≤ L j / 2 → ∃ m : ℤ, lam n = τ j + (m : ℝ) / D) :
    ¬ IsSamplingSetPW (symBand a b) lam := by
  rintro ⟨A, B, hA, hAB, hFrame⟩
  rcases hBD with ⟨M, hM⟩
  rcases hPlat with ⟨c, τ, L, hL_top, hPlat_eq⟩
  set J := symBand a b
  have hJ_meas : MeasurableSet J := measurableSet_symBand a b
  set Kmult : ℕ := Nat.ceil (B / (2 * (b - a)))
  -- Count of indices n : ℤ with lam n ∈ Ico u (u + 1) is ≤ M * Kmult
  have hIdx_bin : ∀ u : ℝ,
      {n : ℤ | lam n ∈ Ico u (u + 1)}.Finite ∧ {n : ℤ | lam n ∈ Ico u (u + 1)}.ncard ≤ M * Kmult := by
    intro u
    set V : Set ℝ := Set.range lam ∩ Ico u (u + 1)
    have hVfin : V.Finite := (hM u).1
    have hVcard : V.ncard ≤ M := (hM u).2
    have hEq : {n : ℤ | lam n ∈ Ico u (u + 1)} = ⋃ x ∈ V, {n : ℤ | lam n = x} := by
      ext n
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hn; exact ⟨lam n, ⟨⟨n, rfl⟩, hn⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx⟩, hnx⟩; rwa [hnx]
    rw [hEq]
    have hfin : (⋃ x ∈ V, {n : ℤ | lam n = x}).Finite :=
      hVfin.biUnion (fun x _ => (fiber_card_le_of_isSamplingSetPW ha hab hFrame x).1)
    refine ⟨hfin, ?_⟩
    have hEq_fin : (⋃ x ∈ V, {n : ℤ | lam n = x}) = ⋃ x ∈ hVfin.toFinset, {n : ℤ | lam n = x} := by
      ext n; simp [Set.Finite.mem_toFinset]
    rw [hEq_fin]
    have hle_sum : (⋃ x ∈ hVfin.toFinset, {n : ℤ | lam n = x}).ncard ≤
        ∑ x ∈ hVfin.toFinset, {n : ℤ | lam n = x}.ncard := by
      induction hVfin.toFinset using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx]
        have hu : (⋃ y ∈ insert x s, {n : ℤ | lam n = y}) =
            {n : ℤ | lam n = x} ∪ (⋃ y ∈ s, {n : ℤ | lam n = y}) := by ext n; simp
        rw [hu]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    calc _ ≤ ∑ x ∈ hVfin.toFinset, {n : ℤ | lam n = x}.ncard := hle_sum
      _ ≤ ∑ _x ∈ hVfin.toFinset, Kmult :=
          Finset.sum_le_sum (fun x _ => (fiber_card_le_of_isSamplingSetPW ha hab hFrame x).2)
      _ = hVfin.toFinset.card * Kmult := by simp
      _ = V.ncard * Kmult := by rw [Set.ncard_eq_toFinset_card V hVfin]
      _ ≤ M * Kmult := Nat.mul_le_mul_right Kmult hVcard
  -- Choose bump ψ ∈ C_c^∞((-δ, δ)) real even with ∫ ψ = 1 and ∫ ψ² > 0
  set ξ₀ : ℝ := ((k : ℝ) / 2) * D
  set δ : ℝ := min (ξ₀ - a) (b - ξ₀) / 2
  have hδ : 0 < δ := by
    dsimp [δ, ξ₀]; positivity
  obtain ⟨ψ, hψ_diff, hψ_supp, hψ_tsupp, hψ_nn, hψ_even, hψ_int⟩ := exists_smooth_even_bump hδ
  have hψ_sq_pos : 0 < ∫ t : ℝ, (ψ t) ^ 2 := by
    have hint_sq : Integrable (fun t : ℝ => (ψ t) ^ 2) := by
      have hs : HasCompactSupport (fun t : ℝ => (ψ t) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact
          (fun t ht => subset_tsupport ψ (fun h0 => ht (by simp [h0])))
      exact (hψ_diff.continuous.pow 2).integrable_of_hasCompactSupport hs
    refine (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg (ψ t)) hint_sq).mpr ?_
    have hex : ∃ t₀ : ℝ, 0 < ψ t₀ := by
      by_contra hall; push Not at hall
      have hz : ∀ t, ψ t = 0 := fun t => le_antisymm (hall t) (hψ_nn t)
      simp [hz] at hψ_int
    obtain ⟨t₀, ht₀⟩ := hex
    have hopen : IsOpen {t : ℝ | 0 < ψ t} := isOpen_lt continuous_const hψ_diff.continuous
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨t₀, ht₀⟩)
      (measure_mono (fun t ht => pow_ne_zero 2 (ne_of_gt ht)))
  -- Build Schwartz function ψS and decay bound ‖𝓕 ψS t‖ ≤ C₄ / (1 + |t|)^4
  let ψC : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hψC_diff : ContDiff ℝ (⊤ : ℕ∞) ψC := Complex.ofRealCLM.contDiff.comp hψ_diff
  have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
  let ψS : 𝓢(ℝ, ℂ) := hψC_supp.toSchwartzMap hψC_diff
  let ψHat : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ ψS
  obtain ⟨C₀', hC₀'⟩ := ψHat.decay' 0 0
  obtain ⟨C₃', hC₃'⟩ := ψHat.decay' 3 0
  set C₃ : ℝ := 8 * (max 0 C₀' + max 0 C₃')
  have hC₃_nn : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hψHat_dec3 : ∀ t : ℝ, ‖𝓕 ψC t‖ ≤ C₃ / (1 + |t|) ^ 3 := by
    intro t
    have h0 : ‖ψHat t‖ ≤ max 0 C₀' := (show ‖ψHat.toFun t‖ ≤ C₀' by simpa using hC₀' t).trans (le_max_right 0 C₀')
    have h3 : |t| ^ 3 * ‖ψHat t‖ ≤ max 0 C₃' :=
      (show |t| ^ 3 * ‖ψHat.toFun t‖ ≤ C₃' by simpa [Real.norm_eq_abs] using hC₃' t).trans (le_max_right 0 C₃')
    have hpow : (1 + |t|) ^ 3 ≤ 8 * (1 + |t| ^ 3) := by nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
    have hprod : (1 + |t|) ^ 3 * ‖ψHat t‖ ≤ C₃ :=
      calc (1 + |t|) ^ 3 * ‖ψHat t‖ ≤ 8 * (1 + |t| ^ 3) * ‖ψHat t‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = 8 * (‖ψHat t‖ + |t| ^ 3 * ‖ψHat t‖) := by ring
        _ ≤ C₃ := by dsimp [C₃]; linarith
    have heq : ψHat t = 𝓕 ψC t := rfl
    rw [← heq]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  -- For any j with L j ≥ 4, test g_j on J and get contradiction for large L j!
  set S₂ : ℝ := ∑' m : ℤ, (1 : ℝ) / (1 + |(m : ℝ)|) ^ 2
  set E_const : ℝ := (M * Kmult : ℝ) * (4 * (16 * C₃ ^ 2)) * S₂
  have hE_nn : 0 ≤ E_const := by
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg (fun _ => by positivity)
    dsimp [E_const]; positivity
  -- Choose j with L j large enough that L j ≥ 16 (so s ≥ 4) and (A / 2) * √(L j) * ∫ ψ² > E_const / √(L j)
  set L_thresh : ℝ := max 16 ((2 * (E_const + 1)) / (A * ∫ t : ℝ, (ψ t) ^ 2) + 1)
  obtain ⟨j, hjL⟩ := (hL_top.eventually_ge_atTop L_thresh).exists
  have hLj_ge16 : 16 ≤ L j := (le_max_left _ _).trans hjL
  have hLj_pos : 0 < L j := by linarith
  set s := Real.sqrt (L j)
  have hs_ge4 : 4 ≤ s := by
    have : Real.sqrt 16 ≤ Real.sqrt (L j) := Real.sqrt_le_sqrt hLj_ge16
    have h16 : Real.sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = L j := Real.sq_sqrt hLj_pos.le
  -- Define g_j supported on (ξ₀ - δ/s, ξ₀ + δ/s) ∪ (-ξ₀ - δ/s, -ξ₀ + δ/s) ⊆ J
  let gPos : ℝ → ℂ := fun ξ =>
    ((s : ℂ) / (2 * Complex.I)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * τ j + (ξ - ξ₀) * c j : ℝ) : ℂ)) *
      ψC (s * (ξ - ξ₀))
  let gNeg : ℝ → ℂ := fun ξ =>
    -((s : ℂ) / (2 * Complex.I)) *
      Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * τ j - (ξ + ξ₀) * c j : ℝ) : ℂ)) *
      ψC (s * (ξ + ξ₀))
  let gj_fn : ℝ → ℂ := fun ξ => gPos ξ + gNeg ξ
  have hgPos_supp : ∀ ξ : ℝ, ξ ∉ Ioo a b → gPos ξ = 0 := by
    intro ξ hξ
    have hout : s * (ξ - ξ₀) ∉ Ioo (-δ) δ := by
      intro hmem
      have habs : |s * (ξ - ξ₀)| < δ := abs_lt.mpr hmem
      rw [abs_mul, abs_of_pos hs_pos] at habs
      have h1 : |ξ - ξ₀| < δ := by nlinarith [abs_nonneg (ξ - ξ₀)]
      have h2 := abs_lt.mp h1
      have hδ1 : δ ≤ (ξ₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (ξ₀ - a) (b - ξ₀)]
      have hδ2 : δ ≤ (b - ξ₀) / 2 := by dsimp [δ]; linarith [min_le_right (ξ₀ - a) (b - ξ₀)]
      exact hξ ⟨by linarith, by linarith⟩
    have h0 : ψ (s * (ξ - ξ₀)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hout (hψ_tsupp h))
    simp [gPos, ψC, h0]
  have hgNeg_supp : ∀ ξ : ℝ, ξ ∉ Ioo (-b) (-a) → gNeg ξ = 0 := by
    intro ξ hξ
    have hout : s * (ξ + ξ₀) ∉ Ioo (-δ) δ := by
      intro hmem
      have habs : |s * (ξ + ξ₀)| < δ := abs_lt.mpr hmem
      rw [abs_mul, abs_of_pos hs_pos] at habs
      have h1 : |ξ + ξ₀| < δ := by nlinarith [abs_nonneg (ξ + ξ₀)]
      have h2 := abs_lt.mp h1
      have hδ1 : δ ≤ (ξ₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (ξ₀ - a) (b - ξ₀)]
      have hδ2 : δ ≤ (b - ξ₀) / 2 := by dsimp [δ]; linarith [min_le_right (ξ₀ - a) (b - ξ₀)]
      exact hξ ⟨by linarith, by linarith⟩
    have h0 : ψ (s * (ξ + ξ₀)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hout (hψ_tsupp h))
    simp [gNeg, ψC, h0]
  have hgPos_cont : Continuous gPos := by
    refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).mul
      (hψC_diff.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)))
  have hgNeg_cont : Continuous gNeg := by
    refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).mul
      (hψC_diff.continuous.comp (continuous_const.mul (continuous_id.add continuous_const)))
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub ((continuous_id.add continuous_const).mul continuous_const)))
  have : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_symBand_eq ha hab]; exact ENNReal.ofReal_lt_top⟩
  have hgj_mem : MemLp gj_fn 2 (volume.restrict J) := by
    have hcompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
    obtain ⟨B_g, hB_g⟩ := hcompJ.exists_bound_of_continuousOn (hgPos_cont.add hgNeg_cont).continuousOn
    refine MemLp.of_bound (hgPos_cont.add hgNeg_cont).aestronglyMeasurable B_g ?_
    filter_upwards [ae_restrict_mem hJ_meas] with ξ hξ
    exact hB_g ξ hξ
  let gj : Lp ℂ 2 (volume.restrict J) := hgj_mem.toLp gj_fn
  -- Exact L² norm of gj: ‖gj‖² = (s / 2) * ∫ ψ²
  have hgj_norm_sq : ‖gj‖ ^ 2 = (s / 2) * (∫ t : ℝ, (ψ t) ^ 2) := by
    rw [← (lp_integral_norm_sq_eq gj).2]
    have hae : (∫ ξ in J, ‖(gj : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ in J, ‖gj_fn ξ‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hgj_mem.coeFn_toLp] with ξ hξ; rw [hξ])
    rw [hae]
    have hdisj : Disjoint (Icc (-b) (-a)) (Icc a b) := by
      rw [Set.disjoint_iff]; intro ξ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
    have hint_all : Integrable (fun ξ : ℝ => ‖gj_fn ξ‖ ^ 2) (volume.restrict J) :=
      hgj_mem.norm.integrable_sq
    rw [show J = Icc (-b) (-a) ∪ Icc a b from rfl,
      setIntegral_union hdisj measurableSet_Icc
        (IntegrableOn.mono_set hint_all subset_union_left)
        (IntegrableOn.mono_set hint_all subset_union_right)]
    have hnorm_pos : ∀ ξ : ℝ, ‖gPos ξ‖ ^ 2 = (s ^ 2 / 4) * (ψ (s * (ξ - ξ₀))) ^ 2 := fun ξ => by
      dsimp [gPos, ψC]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, norm_mul, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Real.norm_eq_abs, abs_of_pos hs_pos]
      have harg : -2 * Real.pi * Complex.I * ((ξ₀ * τ j + (ξ - ξ₀) * c j : ℝ) : ℂ) =
          ((-2 * Real.pi * (ξ₀ * τ j + (ξ - ξ₀) * c j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, div_pow, sq_abs]; ring
    have hnorm_neg : ∀ ξ : ℝ, ‖gNeg ξ‖ ^ 2 = (s ^ 2 / 4) * (ψ (s * (ξ + ξ₀))) ^ 2 := fun ξ => by
      dsimp [gNeg, ψC]
      rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, norm_mul, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Real.norm_eq_abs, abs_of_pos hs_pos]
      have harg : 2 * Real.pi * Complex.I * ((ξ₀ * τ j - (ξ + ξ₀) * c j : ℝ) : ℂ) =
          ((2 * Real.pi * (ξ₀ * τ j - (ξ + ξ₀) * c j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, div_pow, sq_abs]; ring
    have hI1 : (∫ ξ in Icc a b, ‖gj_fn ξ‖ ^ 2) = (s / 4) * ∫ t : ℝ, (ψ t) ^ 2 := by
      have heq1 : (∫ ξ in Icc a b, ‖gj_fn ξ‖ ^ 2) = ∫ ξ in Icc a b, ‖gPos ξ‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc (fun ξ hξ => ?_)
        have hnot : ξ ∉ Ioo (-b) (-a) := fun h => by linarith [h.2, hξ.1]
        simp [gj_fn, hgNeg_supp ξ hnot]
      rw [heq1, setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
        have hnot : ξ ∉ Ioo a b := fun h => hξ ⟨h.1.le, h.2.le⟩
        simp [hgPos_supp ξ hnot])]
      simp_rw [hnorm_pos]
      rw [integral_const_mul]
      have hsub := Measure.integral_comp_mul_left (fun t : ℝ => (ψ t) ^ 2) s
      have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun ξ : ℝ => (ψ (s * ξ)) ^ 2) ξ₀
      rw [hshift, hsub, abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul]
      field_simp [hs_pos.ne']
    have hI2 : (∫ ξ in Icc (-b) (-a), ‖gj_fn ξ‖ ^ 2) = (s / 4) * ∫ t : ℝ, (ψ t) ^ 2 := by
      have heq2 : (∫ ξ in Icc (-b) (-a), ‖gj_fn ξ‖ ^ 2) = ∫ ξ in Icc (-b) (-a), ‖gNeg ξ‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc (fun ξ hξ => ?_)
        have hnot : ξ ∉ Ioo a b := fun h => by linarith [h.1, hξ.2]
        simp [gj_fn, hgPos_supp ξ hnot]
      rw [heq2, setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
        have hnot : ξ ∉ Ioo (-b) (-a) := fun h => hξ ⟨h.1.le, h.2.le⟩
        simp [hgNeg_supp ξ hnot])]
      simp_rw [hnorm_neg]
      rw [integral_const_mul]
      have hsub := Measure.integral_comp_mul_left (fun t : ℝ => (ψ t) ^ 2) s
      have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun ξ : ℝ => (ψ (s * ξ)) ^ 2) ξ₀
      rw [hshift, hsub, abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul]
      field_simp [hs_pos.ne']
    rw [hI1, hI2]; ring
  -- Compute sampleCoord J lam gj n = sin(2π ξ₀ (lam n - τ j)) * 𝓕 ψC ((lam n - c j) / s)
  have hsample_gj : ∀ n : ℤ,
      sampleCoord J lam (gj : ℝ → ℂ) n =
        (Real.sin (2 * Real.pi * ξ₀ * (lam n - τ j)) : ℂ) * 𝓕 ψC ((lam n - c j) / s) := by
    intro n
    have hae : sampleCoord J lam (gj : ℝ → ℂ) n = sampleCoord J lam gj_fn n := by
      refine integral_congr_ae ?_
      filter_upwards [hgj_mem.coeFn_toLp] with ξ hξ; rw [hξ]
    rw [hae, sampleCoord]
    have hcompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
    have hexp_cont : Continuous (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hi1 : IntegrableOn (fun ξ => gPos ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) J volume :=
      (hgPos_cont.mul hexp_cont).continuousOn.integrableOn_compact hcompJ
    have hi2 : IntegrableOn (fun ξ => gNeg ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) J volume :=
      (hgNeg_cont.mul hexp_cont).continuousOn.integrableOn_compact hcompJ
    have hadd_fn : (fun ξ => gj_fn ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =
        fun ξ => gPos ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)) +
          gNeg ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)) := by
      ext ξ; simp [gj_fn, add_mul]
    rw [hadd_fn, integral_add hi1 hi2]
    -- Evaluate first integral (over ℝ, since gPos vanishes outside Ioo a b ⊆ J)
    have hJ1 : (∫ ξ in J, gPos ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =
        (Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) / (2 * Complex.I)) *
          𝓕 ψC ((lam n - c j) / s) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
        have hnot : ξ ∉ Ioo a b := fun h => hξ (Or.inr ⟨h.1.le, h.2.le⟩)
        simp [hgPos_supp ξ hnot])]
      rw [← MeasureTheory.integral_add_right_eq_self (μ := volume) _ ξ₀]
      have heq1 : (fun ξ : ℝ => gPos (ξ + ξ₀) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ + ξ₀ : ℝ) : ℂ))) =
          fun ξ : ℝ => (Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) / (2 * Complex.I)) *
            ((s : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((s * ξ : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC (s * ξ))) := by
        ext ξ
        dsimp [gPos]
        have hsimp : ξ + ξ₀ - ξ₀ = ξ := by ring
        rw [hsimp]
        calc ((s : ℂ) / (2 * Complex.I)) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * τ j + ξ * c j : ℝ) : ℂ)) *
                ψC (s * ξ) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ + ξ₀ : ℝ) : ℂ))
            = ((s : ℂ) / (2 * Complex.I)) *
                (Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * τ j + ξ * c j : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ + ξ₀ : ℝ) : ℂ))) * ψC (s * ξ) := by ring
          _ = ((s : ℂ) / (2 * Complex.I)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((s * ξ : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ))) *
                ψC (s * ξ) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 3; push_cast; field_simp [hs_pos.ne']; ring
          _ = _ := by ring
      rw [heq1, integral_const_mul, integral_const_mul]
      congr 1
      have hsub := Measure.integral_comp_mul_left
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) s
      rw [hsub, abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, ← mul_assoc]
      have hsc : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
      rw [hsc, one_mul]
      -- Since ψ is even, 𝓕⁻ ψC = 𝓕 ψC!
      rw [← fourierInv_eq_integral_cexp]
      rw [fourierInv_eq_integral_cexp, fourier_eq_integral_cexp]
      have hneg_fn : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) =
          fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC (-t) := by
        ext t; simp only [ψC, hψ_even t]; congr 2; push_cast; ring
      rw [hneg_fn]
      simpa using Measure.integral_comp_mul_left
        (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) (-1)
    -- Evaluate second integral (over ℝ, since gNeg vanishes outside Ioo (-b) (-a) ⊆ J)
    have hJ2 : (∫ ξ in J, gNeg ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =
        -(Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) / (2 * Complex.I)) *
          𝓕 ψC ((lam n - c j) / s) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
        have hnot : ξ ∉ Ioo (-b) (-a) := fun h => hξ (Or.inl ⟨h.1.le, h.2.le⟩)
        simp [hgNeg_supp ξ hnot])]
      rw [← MeasureTheory.integral_sub_right_eq_self (μ := volume) _ ξ₀]
      have heq2 : (fun ξ : ℝ => gNeg (ξ - ξ₀) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ - ξ₀ : ℝ) : ℂ))) =
          fun ξ : ℝ => -(Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) / (2 * Complex.I)) *
            ((s : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((s * ξ : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC (s * ξ))) := by
        ext ξ
        dsimp [gNeg]
        have hsimp : ξ - ξ₀ + ξ₀ = ξ := by ring
        rw [hsimp]
        calc -((s : ℂ) / (2 * Complex.I)) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * τ j - ξ * c j : ℝ) : ℂ)) *
                ψC (s * ξ) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ - ξ₀ : ℝ) : ℂ))
            = -((s : ℂ) / (2 * Complex.I)) *
                (Complex.exp (2 * Real.pi * Complex.I * ((ξ₀ * τ j - ξ * c j : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((ξ - ξ₀ : ℝ) : ℂ))) * ψC (s * ξ) := by ring
          _ = -((s : ℂ) / (2 * Complex.I)) *
                (Complex.exp (-2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((s * ξ : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ))) *
                ψC (s * ξ) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 3; push_cast; field_simp [hs_pos.ne']; ring
          _ = _ := by ring
      rw [heq2, integral_const_mul, integral_const_mul]
      congr 1
      have hsub := Measure.integral_comp_mul_left
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) s
      rw [hsub, abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, ← mul_assoc]
      have hsc : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
      rw [hsc, one_mul]
      rw [← fourierInv_eq_integral_cexp]
      rw [fourierInv_eq_integral_cexp, fourier_eq_integral_cexp]
      have hneg_fn : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) =
          fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC (-t) := by
        ext t; simp only [ψC, hψ_even t]; congr 2; push_cast; ring
      rw [hneg_fn]
      simpa using Measure.integral_comp_mul_left
        (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (((lam n - c j) / s : ℝ) : ℂ)) * ψC t) (-1)
    rw [hJ1, hJ2, ← add_mul]
    congr 1
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ) =
        ((2 * Real.pi * ξ₀ * (lam n - τ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -2 * Real.pi * Complex.I * ((ξ₀ * (lam n - τ j) : ℝ) : ℂ) =
        -((2 * Real.pi * ξ₀ * (lam n - τ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    have hIinv : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
      rw [mul_inv, Complex.inv_I]; ring
    simp only [div_eq_mul_inv, hIinv]
    ring
  -- Bound ∑' n : ℤ, ‖sampleCoord J lam gj n‖² ≤ E_const / s!
  have hpoint_bound : ∀ n : ℤ,
      ‖sampleCoord J lam (gj : ℝ → ℂ) n‖ ^ 2 ≤
        (16 * C₃ ^ 2 / s) / (1 + |lam n - c j|) ^ 2 := by
    intro n
    rw [hsample_gj n]
    by_cases hin : |lam n - c j| ≤ L j / 2
    · obtain ⟨m, hm⟩ := hPlat_eq j n hin
      have harg : 2 * Real.pi * ξ₀ * (lam n - τ j) = ((k * m : ℤ) : ℝ) * Real.pi := by
        rw [hm, add_sub_cancel_left]
        dsimp [ξ₀]
        push_cast
        field_simp [hD.ne']
      rw [harg, Real.sin_int_mul_pi]
      simp; positivity
    · push Not at hin
      have hsin_le : ‖(Real.sin (2 * Real.pi * ξ₀ * (lam n - τ j)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
      have hdec := hψHat_dec3 ((lam n - c j) / s)
      have hnorm_le : ‖(Real.sin (2 * Real.pi * ξ₀ * (lam n - τ j)) : ℂ) * 𝓕 ψC ((lam n - c j) / s)‖ ≤
          C₃ / (1 + |lam n - c j| / s) ^ 3 := by
        rw [norm_mul]
        calc _ ≤ 1 * ‖𝓕 ψC ((lam n - c j) / s)‖ := mul_le_mul_of_nonneg_right hsin_le (norm_nonneg _)
          _ = ‖𝓕 ψC ((lam n - c j) / s)‖ := one_mul _
          _ ≤ C₃ / (1 + |(lam n - c j) / s|) ^ 3 := hdec
          _ = C₃ / (1 + |lam n - c j| / s) ^ 3 := by rw [abs_div, abs_of_pos hs_pos]
      have hden_ge : s * (1 + |lam n - c j|) ^ 2 / 16 ≤ (1 + |lam n - c j| / s) ^ 6 := by
        set u := |lam n - c j|
        have hu_gt : s ^ 2 / 2 < u := by linarith [hs_sq]
        have hu_ge2 : 2 ≤ u := by nlinarith
        have h1u : 1 + u ≤ 2 * u := by linarith
        have h1u_sq : (1 + u) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
        have hu_div_s2 : 1 / 2 ≤ u / s ^ 2 := (div_le_div_iff₀ (by norm_num) (pow_pos hs_pos 2)).mpr (by linarith)
        have hu_ge_2s : 2 * s ≤ u := by nlinarith
        have hpow6 : (u / s) ^ 6 = u ^ 2 * (u / s ^ 2) ^ 3 * u := by
          field_simp [hs_pos.ne']
        have hbase : u / s ≤ 1 + u / s := by linarith
        calc s * (1 + u) ^ 2 / 16
            ≤ s * (4 * u ^ 2) / 16 := by gcongr
          _ = u ^ 2 * (1 / 2) ^ 3 * (2 * s) := by ring
          _ ≤ u ^ 2 * (u / s ^ 2) ^ 3 * u := by
              have h3 : (1 / 2 : ℝ) ^ 3 ≤ (u / s ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hu_div_s2 3
              have h12 : u ^ 2 * (1 / 2 : ℝ) ^ 3 ≤ u ^ 2 * (u / s ^ 2) ^ 3 :=
                mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
              exact mul_le_mul h12 hu_ge_2s (by positivity) (by positivity)
          _ = (u / s) ^ 6 := hpow6.symm
          _ ≤ (1 + u / s) ^ 6 := pow_le_pow_left₀ (by positivity) hbase 6
      calc ‖(Real.sin (2 * Real.pi * ξ₀ * (lam n - τ j)) : ℂ) * 𝓕 ψC ((lam n - c j) / s)‖ ^ 2
          ≤ (C₃ / (1 + |lam n - c j| / s) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = C₃ ^ 2 / (1 + |lam n - c j| / s) ^ 6 := by rw [div_pow, ← pow_mul]
        _ ≤ C₃ ^ 2 / (s * (1 + |lam n - c j|) ^ 2 / 16) :=
            div_le_div_of_nonneg_left (sq_nonneg C₃) (by positivity) hden_ge
        _ = (16 * C₃ ^ 2 / s) / (1 + |lam n - c j|) ^ 2 := by
            have hne1 : s ≠ 0 := hs_pos.ne'
            have hne2 : (1 + |lam n - c j|) ≠ 0 := by positivity
            field_simp [hne1, hne2]
  -- Sum over n : ℤ via fibers using helper lemma
  have htot_upper : (∑' n : ℤ, ‖sampleCoord J lam (gj : ℝ → ℂ) n‖ ^ 2) ≤ E_const / s := by
    have hle := tsum_le_of_bin_card_decay_sq hIdx_bin
      (g := fun n => ‖sampleCoord J lam (gj : ℝ → ℂ) n‖ ^ 2)
      (fun _ => sq_nonneg _) (by positivity) (c j) hpoint_bound
    calc (∑' n : ℤ, ‖sampleCoord J lam (gj : ℝ → ℂ) n‖ ^ 2)
        ≤ ((M * Kmult : ℕ) : ℝ) * (4 * (16 * C₃ ^ 2 / s)) * S₂ := hle
      _ = E_const / s := by dsimp [E_const]; push_cast; ring
  have hlow := (hFrame gj).2.1
  rw [hgj_norm_sq] at hlow
  -- A * ((s / 2) * ∫ ψ²) ≤ E_const / s ⇒ L j * (A * ∫ ψ²) ≤ 2 * E_const, contradicting L j ≥ L_thresh!
  have hmul : A * ((s / 2) * (∫ t : ℝ, (ψ t) ^ 2)) * s ≤ E_const := by
    have h1 := hlow.trans htot_upper
    have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at h2
  have hlhs_eq : A * ((s / 2) * (∫ t : ℝ, (ψ t) ^ 2)) * s = (L j / 2) * (A * (∫ t : ℝ, (ψ t) ^ 2)) := by
    have hss : s * s = L j := by rw [← sq, hs_sq]
    calc A * ((s / 2) * (∫ t : ℝ, (ψ t) ^ 2)) * s
        = ((s * s) / 2) * (A * (∫ t : ℝ, (ψ t) ^ 2)) := by ring
      _ = (L j / 2) * (A * (∫ t : ℝ, (ψ t) ^ 2)) := by rw [hss]
  have hL_gt : (2 * (E_const + 1)) / (A * ∫ t : ℝ, (ψ t) ^ 2) < L j := by
    have hle : (2 * (E_const + 1)) / (A * ∫ t : ℝ, (ψ t) ^ 2) + 1 ≤ L j := (le_max_right _ _).trans hjL
    exact lt_of_lt_of_le (lt_add_one _) hle
  have hpos_Apsi : 0 < A * ∫ t : ℝ, (ψ t) ^ 2 := mul_pos hA hψ_sq_pos
  have hcontra := (div_lt_iff₀ hpos_Apsi).mp hL_gt
  linarith only [hmul, hlhs_eq, hcontra]

end KLLevelZero.Lane2
end