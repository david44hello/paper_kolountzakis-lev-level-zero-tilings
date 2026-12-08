/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.PSeries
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
public import KLLevelZero.Proofs.Lane1.BumpAndCycle
public import KLLevelZero.Proofs.Lane1.PoissonResidual

/-!
# Two-Sided Frame Bounds and Uniform Right Inverse (Lemma 2.3)

100%-unconditional proof of Lemma 2.3 (`lem_2_3_frame_proof`):
- Part 1: Smooth cutoffs, `C_c^∞` density in `L²(J)`, Plancherel for `C_c^∞`, and dense extension
  of two-sided sampling frame bounds;
- Part 2: Half-window frame bound via autocorrelation, two-step non-stationary Poisson summation,
  and Riemann–Lebesgue boundary vanishing (`lem_2_3_part1`);
- Part 3: 1D Wirtinger inequality via anti-periodic 4-piece reflection and `AddCircle` Parseval,
  Bernstein inequality, and explicit `C₀`-independent frame bound (`lem_2_3_part2`);
- Part 4: Real Hilbert subspace `HermL2`, Hilbert adjoint `Aadj`, Neumann-series inversion of
  `S = A† A`, and uniform right inverse `R` (`lem_2_3_part3`).
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set
open scoped FourierTransform SchwartzMap

/-! ### Part 1: L² Norm Identity, Smooth Cutoffs, `C_c^∞` Density, Plancherel, and Dense Extension -/

/-- For any `f : Lp ℂ 2 μ`, `‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ`. -/
lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x : α, ‖f x‖ ^ 2 ∂μ := by
  have h := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def (μ := μ) f f)
  rw [← integral_re (MeasureTheory.L2.integrable_inner f f)] at h
  have h1 : RCLike.re (inner ℂ f f) = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← h1, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- For `g : ℝ → ℂ` in `MemLp g 2 μ`, `‖hg.toLp‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ`. -/
lemma memLp_toLp_norm_sq_eq_integral {μ : Measure ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- Smooth cutoff on an open interval `(p, q)` equal to `1` on `[p + 2δ, q - 2δ]` and supported
inside `[p + δ, q - δ]`. -/
noncomputable def intervalCutoff (p q δ x : ℝ) : ℝ :=
  bumpEta0 ((x - (p + δ)) / δ) * bumpEta0 (((q - δ) - x) / δ)

lemma contDiff_intervalCutoff (p q δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (intervalCutoff p q δ) :=
  (contDiff_bumpEta0.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_bumpEta0.comp ((contDiff_const.sub contDiff_id).div_const δ))

lemma intervalCutoff_bounds (p q δ x : ℝ) :
    0 ≤ intervalCutoff p q δ x ∧ intervalCutoff p q δ x ≤ 1 := by
  unfold intervalCutoff
  have h1 := bumpEta0_bounds ((x - (p + δ)) / δ)
  have h2 := bumpEta0_bounds (((q - δ) - x) / δ)
  refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
  calc bumpEta0 ((x - (p + δ)) / δ) * bumpEta0 (((q - δ) - x) / δ)
      ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
    _ = 1 := one_mul 1

lemma intervalCutoff_eq_one {p q δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc (p + 2 * δ) (q - 2 * δ)) : intervalCutoff p q δ x = 1 := by
  unfold intervalCutoff
  have h1 : 1 ≤ (x - (p + δ)) / δ := (one_le_div hδ).mpr (by linarith [hx.1])
  have h2 : 1 ≤ ((q - δ) - x) / δ := (one_le_div hδ).mpr (by linarith [hx.2])
  rw [bumpEta0_eq_one_of_one_le h1, bumpEta0_eq_one_of_one_le h2, mul_one]

lemma intervalCutoff_eq_zero_of_not_mem {p q δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Ioo (p + δ) (q - δ)) : intervalCutoff p q δ x = 0 := by
  unfold intervalCutoff
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h1 | h2
  · have : (x - (p + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [bumpEta0_eq_zero_of_nonpos this, zero_mul]
  · have : ((q - δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [bumpEta0_eq_zero_of_nonpos this, mul_zero]

lemma tsupport_intervalCutoff_subset {p q δ : ℝ} (hδ : 0 < δ) :
    tsupport (intervalCutoff p q δ) ⊆ Icc (p + δ) (q - δ) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hnot
  apply hx
  exact intervalCutoff_eq_zero_of_not_mem hδ (fun h => hnot (Ioo_subset_Icc_self h))

/-- Smooth cutoff on `symBandOpen a b = (-b, -a) ∪ (a, b)`. -/
noncomputable def symBandCutoff (a b δ x : ℝ) : ℝ :=
  intervalCutoff (-b) (-a) δ x + intervalCutoff a b δ x

lemma contDiff_symBandCutoff (a b δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (symBandCutoff a b δ) :=
  (contDiff_intervalCutoff (-b) (-a) δ).add (contDiff_intervalCutoff a b δ)

lemma symBandCutoff_bounds {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ symBandCutoff a b δ x ∧ symBandCutoff a b δ x ≤ 1 := by
  unfold symBandCutoff
  have h1 := intervalCutoff_bounds (-b) (-a) δ x
  have h2 := intervalCutoff_bounds a b δ x
  constructor
  · linarith
  · by_cases hx : x ≤ 0
    · have h0 : intervalCutoff a b δ x = 0 :=
        intervalCutoff_eq_zero_of_not_mem hδ (fun h => by linarith [h.1])
      linarith
    · have h0 : intervalCutoff (-b) (-a) δ x = 0 :=
        intervalCutoff_eq_zero_of_not_mem hδ (fun h => by linarith [h.2])
      linarith

lemma symBandCutoff_eq_one {a b δ x : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hx : x ∈ Icc (-b + 2 * δ) (-a - 2 * δ) ∪ Icc (a + 2 * δ) (b - 2 * δ)) :
    symBandCutoff a b δ x = 1 := by
  unfold symBandCutoff
  rcases hx with hL | hR
  · have h1 := intervalCutoff_eq_one hδ hL
    have h2 : intervalCutoff a b δ x = 0 :=
      intervalCutoff_eq_zero_of_not_mem hδ (fun h => by linarith [hL.2, h.1])
    linarith
  · have h1 : intervalCutoff (-b) (-a) δ x = 0 :=
      intervalCutoff_eq_zero_of_not_mem hδ (fun h => by linarith [hR.1, h.2])
    have h2 := intervalCutoff_eq_one hδ hR
    linarith

lemma tsupport_symBandCutoff_subset {a b δ : ℝ} (hδ : 0 < δ) :
    tsupport (symBandCutoff a b δ) ⊆ Icc (-b + δ) (-a - δ) ∪ Icc (a + δ) (b - δ) := by
  refine closure_minimal ?_ (isClosed_Icc.union isClosed_Icc)
  intro x hx
  simp only [Function.mem_support, symBandCutoff] at hx
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  have h1 : intervalCutoff (-b) (-a) δ x = 0 :=
    intervalCutoff_eq_zero_of_not_mem hδ (fun h => hnot.1 (Ioo_subset_Icc_self h))
  have h2 : intervalCutoff a b δ x = 0 :=
    intervalCutoff_eq_zero_of_not_mem hδ (fun h => hnot.2 (Ioo_subset_Icc_self h))
  exact hx (by linarith)

/-- Step 1 of smooth approximation: find a cutoff index `n` with `‖g - (K n).indicator g‖ < ε`. -/
lemma exists_cutoff_index_near {J : Set ℝ}
    (K : ℕ → Set ℝ) (hKMeas : ∀ n, MeasurableSet (K n))
    (hCov : ∀ᵐ x ∂(volume.restrict J), ∃ N : ℕ, ∀ n ≥ N, x ∈ K n)
    (g : Lp ℂ 2 (volume.restrict J)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ x in J, ‖(g : ℝ → ℂ) x - (K n).indicator (g : ℝ → ℂ) x‖ ^ 2) < ε ^ 2 := by
  have hTendsto0 : Tendsto (fun n : ℕ => ∫ x in J, ‖(g : ℝ → ℂ) x - (K n).indicator (g : ℝ → ℂ) x‖ ^ 2)
      atTop (𝓝 0) := by
    have hDom : Integrable (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2) (volume.restrict J) := by
      have h1 := (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      simp
    have h0 : (0 : ℝ) = ∫ _ in J, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2) ?_ hDom ?_ ?_
    · intro n
      have hgm : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict J) := Lp.aestronglyMeasurable g
      exact ((hgm.sub (hgm.indicator (hKMeas n))).norm.pow 2)
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K n
      · rw [Set.indicator_of_mem hx, sub_self, norm_zero, zero_pow (by norm_num)]
        exact sq_nonneg _
      · rw [Set.indicator_of_notMem hx, sub_zero]
    · filter_upwards [hCov] with x ⟨N, hN⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [Set.indicator_of_mem (hN n hn), sub_self, norm_zero, zero_pow (by norm_num)]
  exact (hTendsto0.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists

/-- Step 2 of smooth approximation: multiplying an `L²(ℝ)` approximation `h` by a cutoff `χ`
supported in `U` and equal to `1` on `K` cannot increase the `L²(J)` distance to `K.indicator g`. -/
private lemma smooth_cutoff_mul_norm_le {J K : Set ℝ} {g0 h : ℝ → ℂ} {χ : ℝ → ℝ}
    (hχBnd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχOne : ∀ x ∈ K, χ x = 1)
    (hIndMemJ : MemLp (K.indicator g0) 2 (volume.restrict J))
    (hφMem : MemLp (fun x => (χ x : ℂ) * h x) 2 (volume.restrict J))
    {δ : ℝ} (hδ : 0 < δ)
    (hhDist : eLpNorm (K.indicator g0 - h) 2 volume ≤ ENNReal.ofReal δ) :
    ‖hIndMemJ.toLp (K.indicator g0) - hφMem.toLp (fun x => (χ x : ℂ) * h x)‖ ≤ δ := by
  let φ : ℝ → ℂ := fun x => (χ x : ℂ) * h x
  have hPt : ∀ x : ℝ, ‖(K.indicator g0 - φ) x‖ ≤ ‖(K.indicator g0 - h) x‖ := by
    intro x
    simp only [Pi.sub_apply, φ]
    by_cases hx : x ∈ K
    · rw [hχOne x hx, Complex.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hx, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχBnd x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχBnd x).2
  have hELp : eLpNorm (K.indicator g0 - φ) 2 (volume.restrict J) ≤
      eLpNorm (K.indicator g0 - h) 2 volume :=
    le_trans (eLpNorm_mono (hIndMemJ.aestronglyMeasurable.sub hφMem.aestronglyMeasurable) hPt)
      (eLpNorm_restrict_le _ _ _ _)
  have hEqLp : ‖hIndMemJ.toLp (K.indicator g0) - hφMem.toLp φ‖ =
      (eLpNorm (K.indicator g0 - φ) 2 (volume.restrict J)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hIndMemJ.toLp _) (hφMem.toLp φ),
      hIndMemJ.coeFn_toLp, hφMem.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, Pi.sub_apply]
    change (hIndMemJ.toLp _ : ℝ → ℂ) x - (hφMem.toLp φ : ℝ → ℂ) x = _
    rw [h2, h3]
  rw [hEqLp]
  calc (eLpNorm (K.indicator g0 - φ) 2 (volume.restrict J)).toReal
      ≤ (eLpNorm (K.indicator g0 - h) 2 volume).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhDist) hELp
    _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhDist
    _ = δ := ENNReal.toReal_ofReal hδ.le

/-- General smooth compactly supported approximation inside an open set `U ⊆ J` when `J` is
approximated in measure from inside by compact sets supporting smooth cutoffs. -/
lemma exists_smooth_approx_of_cutoffs {J U : Set ℝ}
    (hSub : U ⊆ J)
    (K : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ)
    (hKMeas : ∀ n, MeasurableSet (K n))
    (hKSub : ∀ n, K n ⊆ U)
    (hχCD : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n))
    (hχSupp : ∀ n, HasCompactSupport (χ n))
    (hχTsupp : ∀ n, tsupport (χ n) ⊆ U)
    (hχBnd : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχOne : ∀ n, ∀ x ∈ K n, χ n x = 1)
    (hCov : ∀ᵐ x ∂(volume.restrict J), ∃ N : ℕ, ∀ n ≥ N, x ∈ K n)
    (g : Lp ℂ 2 (volume.restrict J)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ → ℂ) (hMem : MemLp φ 2 (volume.restrict J)),
      IsSmoothCompactSupportIn U φ ∧ ‖g - hMem.toLp φ‖ < ε := by
  obtain ⟨n, hn⟩ := exists_cutoff_index_near K hKMeas hCov g (by positivity : 0 < ε / 2)
  have hIndMemJ : MemLp ((K n).indicator (g : ℝ → ℂ)) 2 (volume.restrict J) :=
    (Lp.memLp g).indicator (hKMeas n).nullMeasurableSet
  have hIndMemVol : MemLp ((K n).indicator (g : ℝ → ℂ)) 2 volume := by
    have hSubJ : K n ⊆ J := Subset.trans (hKSub n) hSub
    rw [memLp_indicator_iff_restrict (hKMeas n).nullMeasurableSet]
    have h1 := hIndMemJ
    rw [memLp_indicator_iff_restrict (hKMeas n).nullMeasurableSet, Measure.restrict_restrict (hKMeas n),
      inter_eq_self_of_subset_left hSubJ] at h1
    exact h1
  obtain ⟨h, hhSupp, hhCD, hhDist⟩ :=
    MemLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) hIndMemVol (by positivity : 0 < ε / 3)
  let φ : ℝ → ℂ := fun x => (χ n x : ℂ) * h x
  have hφCD : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Complex.ofRealCLM.contDiff.comp (hχCD n)).mul hhCD
  have hφSupp : HasCompactSupport φ := ((hχSupp n).comp_left Complex.ofReal_zero).mul_right
  have hφTsupp : tsupport φ ⊆ U := by
    refine Subset.trans ?_ (hχTsupp n)
    exact closure_mono fun x hx => by
      simp only [Function.mem_support, φ] at hx ⊢
      intro h0; exact hx (by simp [h0])
  have hφMem : MemLp φ 2 (volume.restrict J) :=
    (hφCD.continuous.memLp_of_hasCompactSupport hφSupp).restrict J
  set gInd : Lp ℂ 2 (volume.restrict J) := hIndMemJ.toLp ((K n).indicator (g : ℝ → ℂ))
  have hNorm1 : ‖g - gInd‖ < ε / 2 := by
    have hSq : ‖g - gInd‖ ^ 2 =
        ∫ x in J, ‖(g : ℝ → ℂ) x - (K n).indicator (g : ℝ → ℂ) x‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g gInd, hIndMemJ.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply]; change ‖(g : ℝ → ℂ) x - (hIndMemJ.toLp _ : ℝ → ℂ) x‖ ^ 2 = _; rw [h2]
    have hLt : ‖g - gInd‖ ^ 2 < (ε / 2) ^ 2 := hSq ▸ hn
    nlinarith [norm_nonneg (g - gInd)]
  have hNorm2 : ‖gInd - hφMem.toLp φ‖ ≤ ε / 3 :=
    smooth_cutoff_mul_norm_le (hχBnd n) (hχOne n) hIndMemJ hφMem (by positivity) hhDist
  have hFinal : ‖g - hφMem.toLp φ‖ < ε := by
    have hSubEq : g - hφMem.toLp φ = (g - gInd) + (gInd - hφMem.toLp φ) :=
      (sub_add_sub_cancel g gInd _).symm
    calc ‖g - hφMem.toLp φ‖
        = ‖(g - gInd) + (gInd - hφMem.toLp φ)‖ := by rw [hSubEq]
      _ ≤ ‖g - gInd‖ + ‖gInd - hφMem.toLp φ‖ := norm_add_le _ _
      _ < ε / 2 + ε / 3 := by linarith
      _ < ε := by linarith
  exact ⟨φ, hφMem, ⟨hφCD, hφSupp, hφTsupp⟩, hFinal⟩

/-- `C_c^∞(symBandOpen a b)` is dense in `Lp ℂ 2 (volume.restrict (symBand a b))`. -/
lemma exists_smooth_compact_approx_symBand {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (g : Lp ℂ 2 (volume.restrict (symBand a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ → ℂ) (hMem : MemLp φ 2 (volume.restrict (symBand a b))),
      IsSmoothCompactSupportIn (symBandOpen a b) φ ∧ ‖g - hMem.toLp φ‖ < ε := by
  have hMeasJ : MeasurableSet (symBand a b) := measurableSet_Icc.union measurableSet_Icc
  have hSubU : symBandOpen a b ⊆ symBand a b := union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
  let δ : ℕ → ℝ := fun n => (b - a) / (5 * ((n : ℝ) + 1))
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  let K : ℕ → Set ℝ := fun n => Icc (-b + 2 * δ n) (-a - 2 * δ n) ∪ Icc (a + 2 * δ n) (b - 2 * δ n)
  let χ : ℕ → ℝ → ℝ := fun n => symBandCutoff a b (δ n)
  have hNullBdy : volume ({-b, -a, a, b} : Set ℝ) = 0 := by
    simp [Set.Finite.measure_zero (Set.toFinite _)]
  have hCov : ∀ᵐ x ∂(volume.restrict (symBand a b)), ∃ N : ℕ, ∀ n ≥ N, x ∈ K n := by
    have hAe1 : ∀ᵐ x ∂(volume.restrict (symBand a b)), x ∈ symBand a b := ae_restrict_mem hMeasJ
    have hAe2 : ∀ᵐ x ∂(volume.restrict (symBand a b)), x ∉ ({-b, -a, a, b} : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hNullBdy)
    filter_upwards [hAe1, hAe2] with x hxJ hxNot
    have hxU : x ∈ symBandOpen a b := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxNot
      rcases hxJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hxNot.1), lt_of_le_of_ne h2 hxNot.2.1⟩
      · exact Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hxNot.2.2.1), lt_of_le_of_ne h2 hxNot.2.2.2⟩
    have hDistPos : ∃ r > 0, (x ∈ Ioo (-b) (-a) → -b + r ≤ x ∧ x ≤ -a - r) ∧
        (x ∈ Ioo a b → a + r ≤ x ∧ x ≤ b - r) := by
      rcases hxU with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨min (x - (-b)) (-a - x), lt_min (by linarith) (by linarith),
          fun _ => ⟨by linarith [min_le_left (x - (-b)) (-a - x)],
            by linarith [min_le_right (x - (-b)) (-a - x)]⟩,
          fun h => by linarith [h.1]⟩
      · refine ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith),
          fun h => by linarith [h.2],
          fun _ => ⟨by linarith [min_le_left (x - a) (b - x)],
            by linarith [min_le_right (x - a) (b - x)]⟩⟩
    obtain ⟨r, hr, hL, hR⟩ := hDistPos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (b - a) / (5 * r))
    refine ⟨N, fun n hn => ?_⟩
    have hδle : 2 * δ n ≤ r := by
      dsimp only [δ]
      have hNat : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 2 * (b - a) / (5 * r) < (n : ℝ) + 1 := by linarith
      have h2 : 2 * (b - a) < ((n : ℝ) + 1) * (5 * r) := (div_lt_iff₀ (by positivity : 0 < 5 * r)).mp h1
      rw [show 2 * ((b - a) / (5 * ((n : ℝ) + 1))) = 2 * (b - a) / (5 * ((n : ℝ) + 1)) by ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    rcases hxU with hU | hU
    · exact Or.inl ⟨by linarith [(hL hU).1], by linarith [(hL hU).2]⟩
    · exact Or.inr ⟨by linarith [(hR hU).1], by linarith [(hR hU).2]⟩
  exact exists_smooth_approx_of_cutoffs hSubU K χ
    (fun _ => measurableSet_Icc.union measurableSet_Icc)
    (fun n x hx => by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith [hδpos n], by linarith [hδpos n]⟩
      · exact Or.inr ⟨by linarith [hδpos n], by linarith [hδpos n]⟩)
    (fun n => contDiff_symBandCutoff a b (δ n))
    (fun n => HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc)
      (Subset.trans subset_closure (tsupport_symBandCutoff_subset (hδpos n))))
    (fun n => Subset.trans (tsupport_symBandCutoff_subset (hδpos n)) fun x hx => by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith [hδpos n], by linarith [hδpos n]⟩
      · exact Or.inr ⟨by linarith [hδpos n], by linarith [hδpos n]⟩)
    (fun n x => symBandCutoff_bounds ha (hδpos n) x)
    (fun n x hx => symBandCutoff_eq_one ha (hδpos n) hx)
    hCov g hε

/-- `C_c^∞((-b, b))` is dense in `Lp ℂ 2 (volume.restrict (Icc (-b) b))`. -/
lemma exists_smooth_compact_approx_Icc {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume.restrict (Icc (-b) b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ → ℂ) (hMem : MemLp φ 2 (volume.restrict (Icc (-b) b))),
      IsSmoothCompactSupportIn (Ioo (-b) b) φ ∧ ‖g - hMem.toLp φ‖ < ε := by
  let δ : ℕ → ℝ := fun n => b / (5 * ((n : ℝ) + 1))
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  let K : ℕ → Set ℝ := fun n => Icc (-b + 2 * δ n) (b - 2 * δ n)
  let χ : ℕ → ℝ → ℝ := fun n => intervalCutoff (-b) b (δ n)
  have hNullBdy : volume ({-b, b} : Set ℝ) = 0 := by
    simp [Set.Finite.measure_zero (Set.toFinite _)]
  have hCov : ∀ᵐ x ∂(volume.restrict (Icc (-b) b)), ∃ N : ℕ, ∀ n ≥ N, x ∈ K n := by
    have hAe1 : ∀ᵐ x ∂(volume.restrict (Icc (-b) b)), x ∈ Icc (-b) b := ae_restrict_mem measurableSet_Icc
    have hAe2 : ∀ᵐ x ∂(volume.restrict (Icc (-b) b)), x ∉ ({-b, b} : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hNullBdy)
    filter_upwards [hAe1, hAe2] with x hxJ hxNot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxNot
    have h1 : -b < x := lt_of_le_of_ne hxJ.1 (Ne.symm hxNot.1)
    have h2 : x < b := lt_of_le_of_ne hxJ.2 hxNot.2
    set r := min (x - (-b)) (b - x)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * b / (5 * r))
    refine ⟨N, fun n hn => ?_⟩
    have hδle : 2 * δ n ≤ r := by
      dsimp only [δ]
      have hNat : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt : 2 * b / (5 * r) < (n : ℝ) + 1 := by linarith
      have hmul : 2 * b < ((n : ℝ) + 1) * (5 * r) := (div_lt_iff₀ (by positivity : 0 < 5 * r)).mp hlt
      rw [show 2 * (b / (5 * ((n : ℝ) + 1))) = 2 * b / (5 * ((n : ℝ) + 1)) by ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨by linarith [min_le_left (x - (-b)) (b - x)],
      by linarith [min_le_right (x - (-b)) (b - x)]⟩
  exact exists_smooth_approx_of_cutoffs Ioo_subset_Icc_self K χ
    (fun _ => measurableSet_Icc)
    (fun n x hx => ⟨by linarith [hx.1, hδpos n], by linarith [hx.2, hδpos n]⟩)
    (fun n => contDiff_intervalCutoff (-b) b (δ n))
    (fun n => HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Subset.trans subset_closure (tsupport_intervalCutoff_subset (hδpos n))))
    (fun n => Subset.trans (tsupport_intervalCutoff_subset (hδpos n))
      fun x hx => ⟨by linarith [hx.1, hδpos n], by linarith [hx.2, hδpos n]⟩)
    (fun n x => intervalCutoff_bounds (-b) b (δ n) x)
    (fun n x hx => intervalCutoff_eq_one (hδpos n) hx)
    hCov g hε

/-- Plancherel identity for `g ∈ C_c^∞(ℝ)` supported in measurable `J`:
`∫ u : ℝ, ‖∫ ξ in J, g ξ * exp(2πi u ξ)‖ ^ 2 = ∫ ξ in J, ‖g ξ‖ ^ 2`. -/
lemma plancherel_of_smooth_compact {J : Set ℝ} (hMeasJ : MeasurableSet J)
    {g : ℝ → ℂ} (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g)
    (hgSub : tsupport g ⊆ J) :
    (∫ u : ℝ, ‖∫ ξ in J, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))‖ ^ 2) =
      ∫ ξ in J, ‖g ξ‖ ^ 2 := by
  let gS : 𝓢(ℝ, ℂ) := hgSupp.toSchwartzMap hgCD
  have hPlanch := SchwartzMap.norm_fourier_toL2_eq gS
  have hSq : ‖(𝓕 gS).toLp 2‖ ^ 2 = ‖gS.toLp 2‖ ^ 2 := by rw [hPlanch]
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral] at hSq
  have hLHS : (∫ x : ℝ, ‖((𝓕 gS).toLp 2 : ℝ → ℂ) x‖ ^ 2) =
      ∫ u : ℝ, ‖∫ ξ in J, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))‖ ^ 2 := by
    have h1 : (∫ x : ℝ, ‖((𝓕 gS).toLp 2 : ℝ → ℂ) x‖ ^ 2) = ∫ x : ℝ, ‖𝓕 g x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 gS).coeFn_toLp 2 volume] with x hx
      rw [hx]
      rfl
    rw [h1, ← MeasureTheory.integral_neg_eq_self (fun u : ℝ => ‖𝓕 g u‖ ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    congr 2
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ J
    · rw [Set.indicator_of_mem hξ]; dsimp only; rw [smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hξ]
      have hg0 : g ξ = 0 := by
        by_contra hne
        exact hξ (hgSub (subset_tsupport g hne))
      simp [hg0]
  have hRHS : (∫ x : ℝ, ‖(gS.toLp 2 : ℝ → ℂ) x‖ ^ 2) = ∫ ξ in J, ‖g ξ‖ ^ 2 := by
    have h1 : (∫ x : ℝ, ‖(gS.toLp 2 : ℝ → ℂ) x‖ ^ 2) = ∫ x : ℝ, ‖g x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [gS.coeFn_toLp 2 volume] with x hx
      rw [hx]; rfl
    rw [h1, ← integral_indicator hMeasJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ J
    · rw [Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ]
      have hg0 : g ξ = 0 := by
        by_contra hne
        exact hξ (hgSub (subset_tsupport g hne))
      simp [hg0]
  linarith

/-- Continuity of `sampleCoord J lam · n` on `Lp ℂ 2 (volume.restrict J)` for finite-measure `J`. -/
lemma norm_sampleCoord_le {J : Set ℝ} (hFin : volume J < ⊤) (lam : ℤ → ℝ)
    (g : Lp ℂ 2 (volume.restrict J)) (n : ℤ) :
    ‖sampleCoord J lam g n‖ ≤ Real.sqrt (volume J).toReal * ‖g‖ := by
  unfold sampleCoord
  have : IsFiniteMeasure (volume.restrict J) := ⟨by simpa using hFin⟩
  have hInt1 : Integrable (fun ξ : ℝ => ‖(g : ℝ → ℂ) ξ‖) (volume.restrict J) :=
    ((Lp.memLp g).integrable one_le_two).norm
  have hLe : ‖∫ ξ in J, (g : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))‖ ≤
      ∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ := by
    refine norm_integral_le_of_norm_le hInt1 (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have hE : ‖Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))‖ = 1 := by
      have hEq : 2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ) =
          (((2 * Real.pi * lam n * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE, mul_one]
  have hOneMem : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict J) := memLp_const (1 : ℝ)
  have hgNormMem : MemLp (fun ξ : ℝ => ‖(g : ℝ → ℂ) ξ‖) (ENNReal.ofReal 2) (volume.restrict J) := by
    simpa using (Lp.memLp g).norm
  have hCS := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hOneMem hgNormMem
  have hIntOne : (∫ _ in J, (1 : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) = Real.sqrt (volume J).toReal := by
    simp only [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.sqrt_eq_rpow, one_div]
  have hIntG : (∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) = ‖g‖ := by
    have hEq : (∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) = ‖g‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      exact Real.rpow_two _
    rw [hEq, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg g)]
  have h1 : (∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖) ≤ Real.sqrt (volume J).toReal * ‖g‖ := by
    have hCS' : (∫ ξ in J, 1 * ‖(g : ℝ → ℂ) ξ‖) ≤
        (∫ _ in J, (1 : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) * (∫ ξ in J, ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
      simpa [one_div] using hCS
    rw [hIntOne, hIntG] at hCS'
    simpa [one_mul] using hCS'
  exact le_trans hLe h1

/-- Linearity of `sampleCoord J lam · n` on `Lp ℂ 2 (volume.restrict J)`. -/
lemma sampleCoord_sub {J : Set ℝ} (hFin : volume J < ⊤) (lam : ℤ → ℝ)
    (g h : Lp ℂ 2 (volume.restrict J)) (n : ℤ) :
    sampleCoord J lam ((g - h : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n =
      sampleCoord J lam g n - sampleCoord J lam h n := by
  have : IsFiniteMeasure (volume.restrict J) := ⟨by simpa using hFin⟩
  have hInt : ∀ f : Lp ℂ 2 (volume.restrict J),
      Integrable (fun ξ => (f : ℝ → ℂ) ξ *
        Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) (volume.restrict J) := by
    intro f
    have hExpC : Continuous (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine ((Lp.memLp f).integrable one_le_two).norm.mono'
      ((Lp.aestronglyMeasurable f).mul hExpC.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have hE : ‖Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))‖ = 1 := by
      have hEq : 2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ) =
          (((2 * Real.pi * lam n * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hE, mul_one]
  unfold sampleCoord
  rw [← integral_sub (hInt g) (hInt h)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g h] with ξ hξ
  rw [hξ, Pi.sub_apply, sub_mul]

/-- Extension of two-sided `ℓ²` frame bounds from a dense subset `D` to all of
`Lp ℂ 2 (volume.restrict J)`. -/
lemma extend_frame_bounds_of_dense {J : Set ℝ} (hFin : volume J < ⊤) (lam : ℤ → ℝ)
    {L U : ℝ} (hU : 0 ≤ U)
    {D : Set (Lp ℂ 2 (volume.restrict J))}
    (hDense : ∀ (g : Lp ℂ 2 (volume.restrict J)) (ε : ℝ), 0 < ε → ∃ h ∈ D, ‖g - h‖ < ε)
    (hOnD : ∀ h ∈ D,
      Summable (fun n : ℤ => ‖sampleCoord J lam h n‖ ^ 2) ∧
      L * ‖h‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord J lam h n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord J lam h n‖ ^ 2) ≤ U * ‖h‖ ^ 2) :
    ∀ g : Lp ℂ 2 (volume.restrict J),
      Summable (fun n : ℤ => ‖sampleCoord J lam g n‖ ^ 2) ∧
      L * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord J lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord J lam g n‖ ^ 2) ≤ U * ‖g‖ ^ 2 := by
  have hContCoord : ∀ n : ℤ, Continuous (fun g : Lp ℂ 2 (volume.restrict J) => sampleCoord J lam g n) := by
    intro n
    rw [Metric.continuous_iff]
    intro g ε hε
    set C := Real.sqrt (volume J).toReal + 1
    have hC : 0 < C := by positivity
    refine ⟨ε / C, by positivity, fun h hh => ?_⟩
    rw [dist_eq_norm, ← sampleCoord_sub hFin lam h g n]
    calc ‖sampleCoord J lam ((h - g : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖
        ≤ Real.sqrt (volume J).toReal * ‖h - g‖ := norm_sampleCoord_le hFin lam (h - g) n
      _ ≤ C * ‖h - g‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hh) hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  have hFinUpper : ∀ (g : Lp ℂ 2 (volume.restrict J)) (s : Finset ℤ),
      ∑ n ∈ s, ‖sampleCoord J lam g n‖ ^ 2 ≤ U * ‖g‖ ^ 2 := by
    intro g s
    by_contra hgt
    push Not at hgt
    have hContDiff : Continuous (fun f : Lp ℂ 2 (volume.restrict J) =>
        (∑ n ∈ s, ‖sampleCoord J lam f n‖ ^ 2) - U * ‖f‖ ^ 2) :=
      (continuous_finsetSum s fun n _ => ((hContCoord n).norm).pow 2).sub
        (continuous_const.mul (continuous_norm.pow 2))
    have hOpen : IsOpen {f : Lp ℂ 2 (volume.restrict J) |
        0 < (∑ n ∈ s, ‖sampleCoord J lam f n‖ ^ 2) - U * ‖f‖ ^ 2} :=
      isOpen_lt continuous_const hContDiff
    have hgMem : g ∈ {f : Lp ℂ 2 (volume.restrict J) |
        0 < (∑ n ∈ s, ‖sampleCoord J lam f n‖ ^ 2) - U * ‖f‖ ^ 2} := by
      show 0 < (∑ n ∈ s, ‖sampleCoord J lam g n‖ ^ 2) - U * ‖g‖ ^ 2
      linarith
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen g hgMem
    obtain ⟨h, hhD, hDist⟩ := hDense g ε hε
    have hIn : h ∈ Metric.ball g ε := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hDist
    have hPos : 0 < (∑ n ∈ s, ‖sampleCoord J lam h n‖ ^ 2) - U * ‖h‖ ^ 2 := hBall hIn
    obtain ⟨hSumH, _, hUpH⟩ := hOnD h hhD
    have hLe : ∑ n ∈ s, ‖sampleCoord J lam h n‖ ^ 2 ≤ ∑' n : ℤ, ‖sampleCoord J lam h n‖ ^ 2 :=
      hSumH.sum_le_tsum s fun n _ => sq_nonneg _
    linarith
  have hUpper : ∀ g : Lp ℂ 2 (volume.restrict J),
      Summable (fun n : ℤ => ‖sampleCoord J lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord J lam g n‖ ^ 2) ≤ U * ‖g‖ ^ 2 := fun g =>
    ⟨summable_of_sum_le (fun _ => sq_nonneg _) (hFinUpper g),
      Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (hFinUpper g)⟩
  intro g
  obtain ⟨hSumG, hUpG⟩ := hUpper g
  refine ⟨hSumG, ?_, hUpG⟩
  have hTri : ∀ (f₁ f₂ : Lp ℂ 2 (volume.restrict J)),
      Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam f₁ n‖ ^ 2) ≤
      Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam f₂ n‖ ^ 2) +
        Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) := by
    intro f₁ f₂
    set S₂ := Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam f₂ n‖ ^ 2)
    set S₁₂ := Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2)
    have hS₂ : 0 ≤ S₂ := Real.sqrt_nonneg _
    have hS₁₂ : 0 ≤ S₁₂ := Real.sqrt_nonneg _
    rw [Real.sqrt_le_left (by linarith)]
    refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
    have hTerm : ∀ n : ℤ, ‖sampleCoord J lam f₁ n‖ ≤
        ‖sampleCoord J lam f₂ n‖ + ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ := fun n => by
      have hEq : sampleCoord J lam f₁ n = sampleCoord J lam f₂ n +
          sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n := by
        rw [sampleCoord_sub hFin lam f₁ f₂ n]; ring
      rw [hEq]; exact norm_add_le _ _
    have hCS_s : (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2 ≤
        (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ ^ 2) *
          (∑ n ∈ s, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    have hLe2 : ∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ ^ 2 ≤ S₂ ^ 2 := by
      rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      exact (hUpper f₂).1.sum_le_tsum s fun _ _ => sq_nonneg _
    have hLe12 : ∑ n ∈ s, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2 ≤ S₁₂ ^ 2 := by
      rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      exact (hUpper (f₁ - f₂)).1.sum_le_tsum s fun _ _ => sq_nonneg _
    have hCross : ∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ≤ S₂ * S₁₂ := by
      have hSq : (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
            ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2 ≤
          (S₂ * S₁₂) ^ 2 := by
        calc (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
                ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2
            ≤ (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ ^ 2) *
                (∑ n ∈ s, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) := hCS_s
          _ ≤ S₂ ^ 2 * S₁₂ ^ 2 := mul_le_mul hLe2 hLe12
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
          _ = (S₂ * S₁₂) ^ 2 := by ring
      have hNN : 0 ≤ ∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_nonneg hS₂ hS₁₂]
    have hExpSum : (∑ n ∈ s, (‖sampleCoord J lam f₂ n‖ +
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2) =
        (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ ^ 2) +
        2 * (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) +
        (∑ n ∈ s, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) := by
      have h1 : ∀ n : ℤ, (‖sampleCoord J lam f₂ n‖ +
            ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2 =
          ‖sampleCoord J lam f₂ n‖ ^ 2 +
          2 * (‖sampleCoord J lam f₂ n‖ *
            ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) +
          ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc ∑ n ∈ s, ‖sampleCoord J lam f₁ n‖ ^ 2
        ≤ ∑ n ∈ s, (‖sampleCoord J lam f₂ n‖ +
            ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) ^ 2 :=
          Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hTerm n) 2
      _ = (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ ^ 2) +
            2 * (∑ n ∈ s, ‖sampleCoord J lam f₂ n‖ *
              ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖) +
            (∑ n ∈ s, ‖sampleCoord J lam ((f₁ - f₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) := hExpSum
      _ ≤ S₂ ^ 2 + 2 * (S₂ * S₁₂) + S₁₂ ^ 2 := by linarith
      _ = (S₂ + S₁₂) ^ 2 := by ring
  by_contra hlt
  push Not at hlt
  have hContNorm : Continuous (fun f : Lp ℂ 2 (volume.restrict J) => L * ‖f‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hContSum : Continuous (fun f : Lp ℂ 2 (volume.restrict J) =>
      ∑' n : ℤ, ‖sampleCoord J lam f n‖ ^ 2) := by
    have hContSqrt : Continuous (fun f : Lp ℂ 2 (volume.restrict J) =>
        Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam f n‖ ^ 2)) := by
      rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε / (Real.sqrt U + 1), by positivity, fun f' hf' => ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hUpDiff : Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f' - f : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) ≤
          Real.sqrt U * ‖f' - f‖ := by
        calc Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f' - f : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2)
            ≤ Real.sqrt (U * ‖f' - f‖ ^ 2) := Real.sqrt_le_sqrt (hUpper (f' - f)).2
          _ = Real.sqrt U * ‖f' - f‖ := by rw [Real.sqrt_mul hU, Real.sqrt_sq (norm_nonneg _)]
      have hUpDiff' : Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f - f' : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2) ≤
          Real.sqrt U * ‖f' - f‖ := by
        rw [← norm_neg (f' - f), neg_sub]
        calc Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam ((f - f' : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n‖ ^ 2)
            ≤ Real.sqrt (U * ‖f - f'‖ ^ 2) := Real.sqrt_le_sqrt (hUpper (f - f')).2
          _ = Real.sqrt U * ‖f - f'‖ := by rw [Real.sqrt_mul hU, Real.sqrt_sq (norm_nonneg _)]
      have hBnd : Real.sqrt U * ‖f' - f‖ < ε := by
        have hd : ‖f' - f‖ < ε / (Real.sqrt U + 1) := by simpa [dist_eq_norm] using hf'
        have h1 : Real.sqrt U * ‖f' - f‖ ≤ (Real.sqrt U + 1) * ‖f' - f‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have h2 : (Real.sqrt U + 1) * ‖f' - f‖ < ε := by
          have hp : 0 < Real.sqrt U + 1 := by positivity
          calc (Real.sqrt U + 1) * ‖f' - f‖ < (Real.sqrt U + 1) * (ε / (Real.sqrt U + 1)) :=
                mul_lt_mul_of_pos_left hd hp
            _ = ε := mul_div_cancel₀ ε (ne_of_gt hp)
        linarith
      constructor
      · linarith [hTri f f']
      · linarith [hTri f' f]
    have hEqFun : (fun f : Lp ℂ 2 (volume.restrict J) => ∑' n : ℤ, ‖sampleCoord J lam f n‖ ^ 2) =
        fun (f : Lp ℂ 2 (volume.restrict J)) => (Real.sqrt (∑' n : ℤ, ‖sampleCoord J lam f n‖ ^ 2)) ^ 2 := by
      ext f; exact (Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)).symm
    rw [hEqFun]
    exact hContSqrt.pow 2
  have hOpen : IsOpen {f : Lp ℂ 2 (volume.restrict J) |
      (∑' n : ℤ, ‖sampleCoord J lam f n‖ ^ 2) < L * ‖f‖ ^ 2} :=
    isOpen_lt hContSum hContNorm
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen g hlt
  obtain ⟨h, hhD, hDist⟩ := hDense g ε hε
  have hIn : h ∈ Metric.ball g ε := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hDist
  have hLtH : (∑' n : ℤ, ‖sampleCoord J lam h n‖ ^ 2) < L * ‖h‖ ^ 2 := hBall hIn
  linarith [(hOnD h hhD).2.1]

/-! ### Part 2: Lemma 2.3(1) — Half-Window Frame Bound -/

/-- Autocorrelation `G(ω) = ∫ η, g(η + ω) * conj(g(η)) dη`. -/
noncomputable def autocorr (g : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ η : ℝ, g (η + ω) * starRingEnd ℂ (g η)

/-- Difference set `J - J = [-(b-a), b-a] ∪ [-2b, -2a] ∪ [2a, 2b]` for `J = symBand a b`. -/
def symBandDiff (a b : ℝ) : Set ℝ :=
  Icc (-(b - a)) (b - a) ∪ Icc (-2 * b) (-2 * a) ∪ Icc (2 * a) (2 * b)

lemma sub_mem_symBandDiff {a b ξ η : ℝ} (hξ : ξ ∈ symBand a b) (hη : η ∈ symBand a b) :
    ξ - η ∈ symBandDiff a b := by
  unfold symBandDiff
  rcases hξ with ⟨hξ1, hξ2⟩ | ⟨hξ1, hξ2⟩ <;> rcases hη with ⟨hη1, hη2⟩ | ⟨hη1, hη2⟩
  · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)

lemma autocorr_eq_zero_of_not_mem_symBandDiff {a b : ℝ} {g : ℝ → ℂ}
    (hgSub : tsupport g ⊆ symBand a b) {ω : ℝ} (hω : ω ∉ symBandDiff a b) :
    autocorr g ω = 0 := by
  unfold autocorr
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η => ?_)
  by_cases hη : η ∈ symBand a b
  · have hnot : η + ω ∉ symBand a b := fun hmem => by
      have := sub_mem_symBandDiff hmem hη
      simp only [add_sub_cancel_left] at this
      exact hω this
    have hg0 : g (η + ω) = 0 := by
      by_contra hne
      exact hnot (hgSub (subset_tsupport g hne))
    simp [hg0]
  · have hg0 : g η = 0 := by
      by_contra hne
      exact hη (hgSub (subset_tsupport g hne))
    simp [hg0]

lemma norm_autocorr_le {g : ℝ → ℂ} (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g)
    (ω : ℝ) : ‖autocorr g ω‖ ≤ ∫ η : ℝ, ‖g η‖ ^ 2 := by
  unfold autocorr
  have hMemG : MemLp (fun η : ℝ => ‖g η‖) (ENNReal.ofReal 2) volume := by
    simpa using (hgCD.continuous.memLp_of_hasCompactSupport hgSupp).norm
  have hMemShift : MemLp (fun η : ℝ => ‖g (η + ω)‖) (ENNReal.ofReal 2) volume := by
    have hSuppS : HasCompactSupport (fun η : ℝ => g (η + ω)) :=
      hgSupp.comp_homeomorph (Homeomorph.addRight ω)
    simpa using ((hgCD.continuous.comp (continuous_id.add continuous_const)).memLp_of_hasCompactSupport hSuppS).norm
  have hIntProd : Integrable (fun η : ℝ => ‖g (η + ω)‖ * ‖g η‖) volume := by
    have h1 : MemLp (fun η : ℝ => ‖g (η + ω)‖) 2 volume := by simpa using hMemShift
    have h2 : MemLp (fun η : ℝ => ‖g η‖) 2 volume := by simpa using hMemG
    exact h1.integrable_mul h2
  have hLe1 : ‖∫ η : ℝ, g (η + ω) * starRingEnd ℂ (g η)‖ ≤ ∫ η : ℝ, ‖g (η + ω)‖ * ‖g η‖ := by
    refine norm_integral_le_of_norm_le hIntProd (Filter.Eventually.of_forall fun η => ?_)
    rw [norm_mul, Complex.norm_conj]
  have hCS := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hMemShift hMemG
  have hShiftEq : (∫ η : ℝ, ‖g (η + ω)‖ ^ (2 : ℝ)) = ∫ η : ℝ, ‖g η‖ ^ 2 := by
    rw [MeasureTheory.integral_add_right_eq_self (fun η => ‖g η‖ ^ (2 : ℝ)) ω]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => Real.rpow_two _)
  have hMainEq : (∫ η : ℝ, ‖g η‖ ^ (2 : ℝ)) = ∫ η : ℝ, ‖g η‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun η => Real.rpow_two _)
  rw [hShiftEq, hMainEq] at hCS
  have hNN : 0 ≤ ∫ η : ℝ, ‖g η‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hProdEq : (∫ η : ℝ, ‖g η‖ ^ 2) ^ ((1 : ℝ) / 2) * (∫ η : ℝ, ‖g η‖ ^ 2) ^ ((1 : ℝ) / 2) =
      ∫ η : ℝ, ‖g η‖ ^ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hNN]
  linarith

lemma continuous_autocorr {g : ℝ → ℂ} (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : HasCompactSupport g) :
    Continuous (autocorr g) := by
  obtain ⟨M, hM⟩ := hgSupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hZeroOut : ∀ η : ℝ, max M 0 < |η| → g η = 0 := by
    intro η hη
    by_contra hne
    have hmem := hM (subset_tsupport g hne)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left M 0]
  obtain ⟨Mg, hMg⟩ := hgSupp.exists_bound_of_continuous hgCD.continuous
  let R := max M 0 + 1
  have hBoundInt : Integrable (fun η : ℝ => (Icc (-R) R).indicator (fun _ => max Mg 0 * max Mg 0) η) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine continuous_of_dominated (bound := fun η => (Icc (-R) R).indicator (fun _ => max Mg 0 * max Mg 0) η)
    ?_ ?_ hBoundInt ?_
  · intro ω
    exact ((hgCD.continuous.comp (continuous_id.add continuous_const)).mul
      (Complex.continuous_conj.comp hgCD.continuous)).aestronglyMeasurable
  · intro ω
    refine Filter.Eventually.of_forall fun η => ?_
    by_cases hη : η ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hη, norm_mul, Complex.norm_conj]
      exact mul_le_mul (le_trans (hMg _) (le_max_left _ _))
        (le_trans (hMg _) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hη]
      have habs : max M 0 < |η| := by
        simp only [mem_Icc, not_and_or, not_le] at hη
        rcases hη with h1 | h2
        · rw [abs_of_neg (by dsimp only [R] at h1; linarith)]; dsimp only [R] at h1; linarith
        · rw [abs_of_pos (by dsimp only [R] at h2; linarith)]; dsimp only [R] at h2; linarith
      rw [hZeroOut η habs]; simp
  · refine Filter.Eventually.of_forall fun η => ?_
    exact (hgCD.continuous.comp (continuous_const.add continuous_id)).mul continuous_const

/-- `‖∫_J g(ξ) e^{2πi u ξ}‖^2 = ∫_{J-J} autocorr g ω * e^{2πi u ω} dω` for `g ∈ C_c^∞(J)`. -/
lemma norm_sq_fourier_eq_integral_autocorr {a b : ℝ} {g : ℝ → ℂ}
    (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (_hgSupp : HasCompactSupport g)
    (hgSub : tsupport g ⊆ symBand a b) (u : ℝ) :
    ((‖∫ ξ in symBand a b, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∫ ω in symBandDiff a b, autocorr g ω *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ω : ℂ)) := by
  have hMeasJ : MeasurableSet (symBand a b) := measurableSet_Icc.union measurableSet_Icc
  have hMeasD : MeasurableSet (symBandDiff a b) :=
    (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hFull : (∫ ξ in symBand a b, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) =
      ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    rw [← integral_indicator hMeasJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ symBand a b
    · rw [Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ]
      have hg0 : g ξ = 0 := by by_contra hne; exact hξ (hgSub (subset_tsupport g hne))
      simp [hg0]
  rw [hFull]
  set f := ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))
  have hSq : ((‖f‖ ^ 2 : ℝ) : ℂ) = f * starRingEnd ℂ f := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hSq]
  have hConj : starRingEnd ℂ f =
      ∫ η : ℝ, starRingEnd ℂ (g η) * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η : ℂ)) := by
    dsimp only [f]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hConj]
  have hProd : (∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) *
      (∫ η : ℝ, starRingEnd ℂ (g η) * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η : ℂ))) =
      ∫ η : ℝ, ∫ ξ : ℝ, (g ξ * starRingEnd ℂ (g η)) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((ξ - η : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hExp : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((ξ - η : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc g ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) *
          (starRingEnd ℂ (g η) * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η : ℂ)))
        = (g ξ * starRingEnd ℂ (g η)) *
          (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (η : ℂ))) := by ring
      _ = (g ξ * starRingEnd ℂ (g η)) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((ξ - η : ℝ) : ℂ)) := by rw [hExp]
  rw [hProd]
  have hShift : (∫ η : ℝ, ∫ ξ : ℝ, (g ξ * starRingEnd ℂ (g η)) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((ξ - η : ℝ) : ℂ))) =
      ∫ η : ℝ, ∫ ω : ℝ, (g (η + ω) * starRingEnd ℂ (g η)) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ω : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_right_eq_self _ η]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [add_comm]
  rw [hShift]
  -- Swap η and ω via Fubini (compactly supported continuous integrand on ℝ × ℝ!)
  have hIntProd : Integrable (fun p : ℝ × ℝ =>
      (g (p.1 + p.2) * starRingEnd ℂ (g p.1)) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (p.2 : ℂ))) (volume.prod volume) := by
    have hC : Continuous (fun p : ℝ × ℝ =>
        (g (p.1 + p.2) * starRingEnd ℂ (g p.1)) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (p.2 : ℂ))) :=
      ((hgCD.continuous.comp (continuous_fst.add continuous_snd)).mul
        (Complex.continuous_conj.comp (hgCD.continuous.comp continuous_fst))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
    have hCompProd : HasCompactSupport (fun p : ℝ × ℝ =>
        (g (p.1 + p.2) * starRingEnd ℂ (g p.1)) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (p.2 : ℂ))) := by
      have hCompJ : IsCompact (symBand a b) := isCompact_Icc.union isCompact_Icc
      have hCompD : IsCompact (symBandDiff a b) :=
        (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
      refine HasCompactSupport.of_support_subset_isCompact (hCompJ.prod hCompD) fun p hp => ?_
      simp only [Function.mem_support] at hp
      have hg1 : g p.1 ≠ 0 := fun h => hp (by simp [h])
      have hg2 : g (p.1 + p.2) ≠ 0 := fun h => hp (by simp [h])
      have h1 : p.1 ∈ symBand a b := hgSub (subset_tsupport g hg1)
      have h2 : p.1 + p.2 ∈ symBand a b := hgSub (subset_tsupport g hg2)
      exact ⟨h1, by simpa using sub_mem_symBandDiff h2 h1⟩
    exact hC.integrable_of_hasCompactSupport hCompProd
  rw [MeasureTheory.integral_integral_swap hIntProd]
  -- Pull exp(2πi u ω) out and restrict ω to symBandDiff a b
  have hPull : (∫ ω : ℝ, ∫ η : ℝ, (g (η + ω) * starRingEnd ℂ (g η)) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ω : ℂ))) =
      ∫ ω : ℝ, autocorr g ω * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ω : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [integral_mul_const]; rfl
  rw [hPull, ← integral_indicator hMeasD]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases hω : ω ∈ symBandDiff a b
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, autocorr_eq_zero_of_not_mem_symBandDiff hgSub hω, zero_mul]

/-- Uniform phase-velocity lower bound on `symBandDiff a b` for `k ≠ 0` in any half-window. -/
lemma halfWindow_phaseFloor_le {m : ℕ} {Dmin Dmax a b : ℝ}
    (hDmin : 0 < Dmin) (hD : Dmin ≤ Dmax) (hWin : InHalfWindow m Dmin Dmax a b) :
    ∃ (r : ℕ) (γfr : ℝ), 0 < γfr ∧
      ∀ {ω u : ℝ}, ω ∈ symBandDiff a b → (1 / Dmax ≤ u ∧ u ≤ 1 / Dmin) →
      ∀ k : ℤ, k ≠ 0 → phaseFloor r γfr k ≤ |(-ω) * u - (k : ℝ)| := by
  have hDmax : 0 < Dmax := by linarith
  -- Split into Case (I) r = 2m and Case (II) r = 2m + 1
  have hCases : ∃ r : ℕ, (r : ℝ) * Dmax < 2 * a ∧ 2 * a < 2 * b ∧ 2 * b < ((r : ℝ) + 1) * Dmin ∧
      b - a < Dmin / 2 := by
    rcases hWin with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨2 * m, by push_cast; linarith, by linarith, by push_cast; linarith, ?_⟩
      have : (m : ℝ) * Dmin ≤ (m : ℝ) * Dmax := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
      linarith
    · refine ⟨2 * m + 1, by push_cast; linarith, by linarith, by push_cast; linarith, ?_⟩
      have : ((m : ℝ) + 1 / 2) * Dmin ≤ ((m : ℝ) + 1 / 2) * Dmax :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      linarith
  obtain ⟨r, hra, hrab, hrb, hba⟩ := hCases
  set δ₀ := min ((2 * a) / Dmax - (r : ℝ)) (((r : ℝ) + 1) - (2 * b) / Dmin)
  have hδ₀ : 0 < δ₀ := lt_min
    (by rw [sub_pos, lt_div_iff₀ hDmax]; linarith)
    (by rw [sub_pos, div_lt_iff₀ hDmin]; linarith)
  set γfr := min δ₀ (1 / 2)
  have hγfr : 0 < γfr := lt_min hδ₀ (by norm_num)
  refine ⟨r, γfr, hγfr, fun {ω u} hω hu k hk => ?_⟩
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  rcases hω with (hSmall | hNeg) | hPos
  · -- Small difference: |ω| ≤ b - a < Dmin / 2 ⇒ |ω u| < 1/2 ⇒ |(-ω) u - k| ≥ |k|/2
    have habsω : |ω| ≤ b - a := abs_le.mpr ⟨hSmall.1, hSmall.2⟩
    have hProd : |(-ω) * u| < 1 / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hupos]
      calc |ω| * u ≤ (b - a) * (1 / Dmin) :=
            mul_le_mul habsω hu.2 (le_of_lt hupos) (by linarith)
        _ < (Dmin / 2) * (1 / Dmin) :=
            mul_lt_mul_of_pos_right hba (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hDmin]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      exact_mod_cast this
    have hkAbs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hTri : (k.natAbs : ℝ) / 2 ≤ |(-ω) * u - (k : ℝ)| := by
      have h1 : |(k : ℝ)| - |(-ω) * u| ≤ |(-ω) * u - (k : ℝ)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (k : ℝ) ((-ω) * u)
      rw [hkAbs] at h1
      linarith
    unfold phaseFloor
    split_ifs
    · have : γfr ≤ 1 / 2 := min_le_right _ _
      linarith
    · exact hTri
  · -- ω ∈ [-2b, -2a] ⇒ -ω ∈ [2a, 2b] ⊆ symBand (2a) (2b)
    have hMem : -ω ∈ symBand (2 * a) (2 * b) := Or.inr ⟨by linarith [hNeg.2], by linarith [hNeg.1]⟩
    have hP := phaseFloor_le_abs_deriv hDmin hD hra hrab hrb hMem hu k
    have hMono : phaseFloor r γfr k ≤ phaseFloor r δ₀ k := by
      unfold phaseFloor; split_ifs
      · exact min_le_left _ _
      · exact le_refl _
    exact le_trans hMono hP
  · -- ω ∈ [2a, 2b] ⇒ -ω ∈ [-2b, -2a] ⊆ symBand (2a) (2b)
    have hMem : -ω ∈ symBand (2 * a) (2 * b) := Or.inl ⟨by linarith [hPos.2], by linarith [hPos.1]⟩
    have hP := phaseFloor_le_abs_deriv hDmin hD hra hrab hrb hMem hu k
    have hMono : phaseFloor r γfr k ≤ phaseFloor r δ₀ k := by
      unfold phaseFloor; split_ifs
      · exact min_le_left _ _
      · exact le_refl _
    exact le_trans hMono hP

/-- Boundary term vanishes as `Rseq j → ∞` via Riemann–Lebesgue (`Real.zero_at_infty_fourier`). -/
private lemma lem_2_3_part1_bdy_lim
    {Dmin dmin dmax Dmax C₀ a b γfr : ℝ} {r : ℕ}
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hγpos : 0 < γfr)
    (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
    {Rseq : ℕ → ℝ} (hRtop : Tendsto Rseq atTop atTop)
    (hRmid : ∀ j : ℕ, deriv φ.φ (Rseq j) = 1 / dmin ∧ deriv φ.φ (-(Rseq j)) = 1 / dmin ∧
      iteratedDeriv 2 φ.φ (Rseq j) = 0 ∧ iteratedDeriv 2 φ.φ (-(Rseq j)) = 0)
    (hPhiGrowth : ∀ t : ℝ, |t| / Dmax ≤ |φ.φ t|)
    {g0 : ℝ → ℂ} (hg0CD : ContDiff ℝ (⊤ : ℕ∞) g0) (hg0Supp : HasCompactSupport g0)
    {k : ℤ} (hk : k ≠ 0)
    (hFloor : ∀ {ω u : ℝ}, ω ∈ symBandDiff a b → (1 / Dmax ≤ u ∧ u ≤ 1 / Dmin) →
      ∀ m : ℤ, m ≠ 0 → phaseFloor r γfr m ≤ |(-ω) * u - (m : ℝ)|) :
    Tendsto (fun j : ℕ =>
      ∫ ω in symBandDiff a b, autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j))))
      atTop (𝓝 0) := by
  have hDmax : 0 < Dmax := by linarith
  set Dset := symBandDiff a b
  have hMeasD : MeasurableSet Dset := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hCompD : IsCompact Dset := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
  have hdminRange : 1 / Dmax ≤ 1 / dmin ∧ 1 / dmin ≤ 1 / Dmin :=
    ⟨one_div_le_one_div_of_le (by linarith) (by linarith), one_div_le_one_div_of_le hDmin hd₁⟩
  let Hk : ℝ → ℂ := Dset.indicator fun ω =>
    autocorr g0 ω * (Complex.I / (2 * Real.pi * (((-ω) * (1 / dmin) - (k : ℝ) : ℝ) : ℂ)))
  have hRL : Tendsto (𝓕 Hk) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier Hk
  have hPhiRtop : Tendsto (fun j : ℕ => φ.φ (Rseq j)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hRtop.atTop_div_const hDmax)
    filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
    have h1 := hPhiGrowth (Rseq j)
    rw [abs_of_nonneg hj] at h1
    have hpos : 0 ≤ φ.φ (Rseq j) := by
      have := φ.strictMono.monotone hj; rwa [φ.zero_eq] at this
    rwa [abs_of_nonneg hpos] at h1
  have hLimPos : Tendsto (fun j : ℕ => ‖𝓕 Hk (-(φ.φ (Rseq j)))‖) atTop (𝓝 0) := by
    have := (hRL.comp (tendsto_cocompact_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp hPhiRtop))).norm
    simpa using this
  have hLimNeg : Tendsto (fun j : ℕ => ‖𝓕 Hk (φ.φ (Rseq j))‖) atTop (𝓝 0) := by
    have := (hRL.comp (tendsto_cocompact_of_tendsto_atTop hPhiRtop)).norm
    simpa using this
  have hNormLe : ∀ j : ℕ,
      ‖∫ ω in Dset, autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j)))‖ ≤
      ‖𝓕 Hk (-(φ.φ (Rseq j)))‖ + ‖𝓕 Hk (φ.φ (Rseq j))‖ := by
    intro j
    obtain ⟨hdPos, hdNeg, h2Pos, h2Neg⟩ := hRmid j
    have hSign : ∀ (s : ℝ), deriv φ.φ s = 1 / dmin → iteratedDeriv 2 φ.φ s = 0 →
        (∫ ω in Dset, autocorr g0 ω * ibpU φ.φ k (-ω) s) =
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * s : ℝ)) * 𝓕 Hk (-(φ.φ s)) := by
      intro s hds h2s
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      have hEqInd : (∫ ω : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * s : ℝ)) *
          (Complex.exp (↑(-2 * Real.pi * ω * (-(φ.φ s))) * Complex.I) • Hk ω)) =
        ∫ ω in Dset, autocorr g0 ω * ibpU φ.φ k (-ω) s := by
        rw [← integral_indicator hMeasD]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        by_cases hω : ω ∈ Dset
        · rw [Set.indicator_of_mem hω]
          dsimp only [Hk, ibpU]
          rw [Set.indicator_of_mem hω, hds, h2s, mul_zero, Complex.ofReal_zero, zero_div, sub_zero,
            smul_eq_mul]
          have hExp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * s : ℝ)) *
              Complex.exp (↑(-2 * Real.pi * ω * -φ.φ s) * Complex.I) =
              Complex.exp (-2 * Real.pi * Complex.I * ((-ω) * φ.φ s - (k : ℝ) * s : ℝ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * s : ℝ)) *
                (Complex.exp (↑(-2 * Real.pi * ω * -φ.φ s) * Complex.I) *
                  (autocorr g0 ω * (Complex.I / (2 * Real.pi * ((-ω) * (1 / dmin) - (k : ℝ) : ℝ)))))
              = autocorr g0 ω * ((Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * s : ℝ)) *
                  Complex.exp (↑(-2 * Real.pi * ω * -φ.φ s) * Complex.I)) *
                  (Complex.I / (2 * Real.pi * ((-ω) * (1 / dmin) - (k : ℝ) : ℝ)))) := by ring
            _ = autocorr g0 ω * (Complex.exp (-2 * Real.pi * Complex.I * ((-ω) * φ.φ s - (k : ℝ) * s : ℝ)) *
                  (Complex.I / (2 * Real.pi * ((-ω) * (1 / dmin) - (k : ℝ) : ℝ)))) := by rw [hExp]
        · rw [Set.indicator_of_notMem hω]; dsimp only [Hk]; rw [Set.indicator_of_notMem hω]; simp
      exact hEqInd.symm
    have hIntOne : ∀ s : ℝ, deriv φ.φ s = 1 / dmin → iteratedDeriv 2 φ.φ s = 0 →
        IntegrableOn (fun ω => autocorr g0 ω * ibpU φ.φ k (-ω) s) Dset := by
      intro s hds h2s
      refine ContinuousOn.integrableOn_compact hCompD ?_
      refine (continuous_autocorr hg0CD hg0Supp).continuousOn.mul ?_
      have hEqFun : ∀ ω ∈ Dset, ibpU φ.φ k (-ω) s =
          Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ s - (k : ℝ) * s : ℝ) : ℂ)) *
            (Complex.I / (2 * Real.pi * (((-ω) * (1 / dmin) - (k : ℝ) : ℝ) : ℂ))) := by
        intro ω _; unfold ibpU; rw [hds, h2s]; simp
      refine ContinuousOn.congr ?_ hEqFun
      refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.neg.mul continuous_const).sub continuous_const)))).continuousOn.mul ?_
      refine continuousOn_const.div (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.neg.mul continuousOn_const).sub continuousOn_const))) fun ω hω => ?_
      have hNe : (-ω) * (1 / dmin) - (k : ℝ) ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hFloor hω hdminRange k hk))
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
        (Complex.ofReal_ne_zero.mpr hNe)
    have hSplit : (∫ ω in Dset, autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (-(φ.φ (Rseq j))) -
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (φ.φ (Rseq j)) := by
      have hSubInt : (∫ ω in Dset, autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j)))) =
          (∫ ω in Dset, autocorr g0 ω * ibpU φ.φ k (-ω) (Rseq j)) -
          (∫ ω in Dset, autocorr g0 ω * ibpU φ.φ k (-ω) (-(Rseq j))) := by
        rw [← integral_sub (hIntOne _ hdPos h2Pos) (hIntOne _ hdNeg h2Neg)]
        refine setIntegral_congr_fun hMeasD fun ω _ => mul_sub _ _ _
      rw [hSubInt, hSign (Rseq j) hdPos h2Pos, hSign (-(Rseq j)) hdNeg h2Neg, φ.odd (Rseq j), neg_neg]
      congr 2; congr 1; push_cast; ring
    rw [hSplit]
    have hE1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ))‖ = 1 := by
      have hEq : 2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ) =
          (((2 * Real.pi * ((k : ℝ) * Rseq j) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    have hE2 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ))‖ = 1 := by
      have hEq : -2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ) =
          (((-2 * Real.pi * ((k : ℝ) * Rseq j) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (-(φ.φ (Rseq j))) -
          Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (φ.φ (Rseq j))‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (-(φ.φ (Rseq j)))‖ +
          ‖Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * Rseq j : ℝ)) * 𝓕 Hk (φ.φ (Rseq j))‖ :=
          norm_sub_le _ _
      _ = ‖𝓕 Hk (-(φ.φ (Rseq j)))‖ + ‖𝓕 Hk (φ.φ (Rseq j))‖ := by
          rw [norm_mul, norm_mul, hE1, hE2, one_mul, one_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hNormLe
    (by simpa [add_zero] using hLimPos.add hLimNeg)

/-- Mode bound for `k ≠ 0` in Lemma 2.3(1) via two-step IBP and DCT. -/
private lemma lem_2_3_part1_mode_bound
    {Dmin dmin dmax Dmax C₀ a b γfr : ℝ} {r : ℕ}
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha0 : 0 < a) (hab : a < b) (hγpos : 0 < γfr)
    (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
    (hPhiGrowth : ∀ t : ℝ, |t| / Dmax ≤ |φ.φ t|)
    {g0 : ℝ → ℂ} (hg0CD : ContDiff ℝ (⊤ : ℕ∞) g0) (hg0Supp : HasCompactSupport g0)
    (hg0SubJ : tsupport g0 ⊆ symBand a b)
    (hContH : Continuous (fun t : ℝ =>
      ((‖∫ ξ in symBand a b, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (φ.φ t : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)))
    (hIntH : Integrable (fun t : ℝ =>
      ((‖∫ ξ in symBand a b, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (φ.φ t : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)) volume)
    (hVolD : (volume (symBandDiff a b)).toReal ≤ 6 * (b - a))
    (hFloor : ∀ {ω u : ℝ}, ω ∈ symBandDiff a b → (1 / Dmax ≤ u ∧ u ≤ 1 / Dmin) →
      ∀ m : ℤ, m ≠ 0 → phaseFloor r γfr m ≤ |(-ω) * u - (m : ℝ)|)
    {k : ℤ} (hk : k ≠ 0) :
    let Δ := 1 / Dmin - 1 / Dmax
    let Mk := (1 / (2 * Real.pi ^ 2 * C₀)) *
      ((2 * b) * Δ * bumpMr 2 / (phaseFloor r γfr k) ^ 3 +
       3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 / (phaseFloor r γfr k) ^ 4)
    ‖𝓕 (fun t : ℝ =>
        ((‖∫ ξ in symBand a b, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (φ.φ t : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ))
      (-(k : ℝ))‖ ≤ 6 * (b - a) * (∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk := by
  have hb0 : 0 < b := lt_trans ha0 hab
  set Dset := symBandDiff a b
  have hMeasD : MeasurableSet Dset := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hCompD : IsCompact Dset := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
  set Δ := 1 / Dmin - 1 / Dmax
  set Mk := (1 / (2 * Real.pi ^ 2 * C₀)) *
    ((2 * b) * Δ * bumpMr 2 / (phaseFloor r γfr k) ^ 3 +
     3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 / (phaseFloor r γfr k) ^ 4)
  let hFun : ℝ → ℂ := fun t =>
    ((‖∫ ξ in symBand a b, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (φ.φ t : ℂ) * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)
  obtain ⟨Rseq, hRtop, hRmid⟩ := φ.midpoint_seq
  have hAbsOmega : ∀ ω ∈ Dset, |ω| ≤ 2 * b := fun ω hω => by
    rcases hω with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hPhi'Ge : ∀ ω ∈ Dset, ∀ t : ℝ, phaseFloor r γfr k ≤ |(-ω) * deriv φ.φ t - (k : ℝ)| :=
    fun ω hω t => hFloor hω (φ.deriv_bounds t) k hk
  have hg2Bound : ∀ ω ∈ Dset, ∀ t : ℝ,
      |ibpG2 φ.φ k (-ω) t| ≤ (1 / (4 * Real.pi ^ 2)) *
        ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
         3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4) := by
    intro ω hω t
    have hP := hPhi'Ge ω hω t
    have hPpos : 0 < phaseFloor r γfr k := phaseFloor_pos r hγpos k
    have hωb : |ω| ≤ 2 * b := hAbsOmega ω hω
    unfold ibpG2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hTri := abs_sub
      ((-ω) * iteratedDeriv 3 φ.φ t / ((-ω) * deriv φ.φ t - (k : ℝ)) ^ 3)
      (3 * (-ω) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / ((-ω) * deriv φ.φ t - (k : ℝ)) ^ 4)
    have hT1 : |(-ω) * iteratedDeriv 3 φ.φ t / ((-ω) * deriv φ.φ t - (k : ℝ)) ^ 3| ≤
        (2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 := by
      rw [abs_div, abs_mul, abs_neg, abs_pow]
      have hNum : |ω| * |iteratedDeriv 3 φ.φ t| ≤ (2 * b) * |iteratedDeriv 3 φ.φ t| :=
        mul_le_mul_of_nonneg_right hωb (abs_nonneg _)
      have hDen : (phaseFloor r γfr k) ^ 3 ≤ |(-ω) * deriv φ.φ t - (k : ℝ)| ^ 3 :=
        pow_le_pow_left₀ hPpos.le hP 3
      exact div_le_div₀ (by positivity) hNum (by positivity) hDen
    have hT2 : |3 * (-ω) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / ((-ω) * deriv φ.φ t - (k : ℝ)) ^ 4| ≤
        3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4 := by
      rw [abs_div, abs_pow, abs_of_nonneg (by positivity)]
      have hωSq : (-ω) ^ 2 ≤ (2 * b) ^ 2 := by
        rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hωb 2
      have hNum : 3 * (-ω) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 ≤ 3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hωSq (by norm_num)) (sq_nonneg _)
      have hDen : (phaseFloor r γfr k) ^ 4 ≤ |(-ω) * deriv φ.φ t - (k : ℝ)| ^ 4 :=
        pow_le_pow_left₀ hPpos.le hP 4
      exact div_le_div₀ (by positivity) hNum (by positivity) hDen
    linarith
  have hDomInt : Integrable (fun t : ℝ =>
      (1 / (4 * Real.pi ^ 2)) *
        ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
         3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4)) volume :=
    (((φ.int_deriv3.1.const_mul (2 * b)).div_const _).add
      ((φ.int_deriv2_sq.1.const_mul (3 * (2 * b) ^ 2)).div_const _)).const_mul _
  have hDomIntLe : (∫ t : ℝ, (1 / (4 * Real.pi ^ 2)) *
      ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
       3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4)) ≤ Mk := by
    rw [integral_const_mul, integral_add ((φ.int_deriv3.1.const_mul _).div_const _)
      ((φ.int_deriv2_sq.1.const_mul _).div_const _),
      integral_div, integral_div, integral_const_mul, integral_const_mul]
    have hPpos := phaseFloor_pos r hγpos k
    have h1 : (2 * b) * (∫ t : ℝ, |iteratedDeriv 3 φ.φ t|) / (phaseFloor r γfr k) ^ 3 ≤
        (2 * b) * (2 * Δ * bumpMr 2 / C₀) / (phaseFloor r γfr k) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left φ.int_deriv3.2 (by positivity)) (by positivity)
    have h2 : 3 * (2 * b) ^ 2 * (∫ t : ℝ, (iteratedDeriv 2 φ.φ t) ^ 2) / (phaseFloor r γfr k) ^ 4 ≤
        3 * (2 * b) ^ 2 * (2 * Δ ^ 2 * (bumpMr 1) ^ 2 / C₀) / (phaseFloor r γfr k) ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left φ.int_deriv2_sq.2 (by positivity)) (by positivity)
    have hAlg : (1 / (4 * Real.pi ^ 2)) *
        ((2 * b) * (2 * Δ * bumpMr 2 / C₀) / (phaseFloor r γfr k) ^ 3 +
         3 * (2 * b) ^ 2 * (2 * Δ ^ 2 * (bumpMr 1) ^ 2 / C₀) / (phaseFloor r γfr k) ^ 4) = Mk := by
      dsimp only [Mk]; ring
    nlinarith [show (0 : ℝ) ≤ 1 / (4 * Real.pi ^ 2) by positivity]
  have hMkNonneg : 0 ≤ Mk := le_trans (integral_nonneg fun _ => by
    have := phaseFloor_pos r hγpos k; positivity) hDomIntLe
  have hModeEq : 𝓕 hFun (-(k : ℝ)) = ∫ ω in Dset, autocorr g0 ω * residualFk φ.φ k (-ω) := by
    have hIntMode : Integrable (fun t : ℝ =>
        hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) volume := by
      have hC : Continuous (fun t : ℝ => hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) :=
        hContH.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id))))
      refine hIntH.norm.mono' hC.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hE : ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))‖ = 1 := by
        have hEq : 2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ) =
            (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hEq, Complex.norm_exp_ofReal_mul_I]
      rw [hE, mul_one]
    have hFheq : 𝓕 hFun (-(k : ℝ)) =
        ∫ t : ℝ, hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ)) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
    have hLimLHS : Tendsto (fun j : ℕ =>
        ∫ t in (-(Rseq j))..(Rseq j),
          hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ)))
        atTop (𝓝 (𝓕 hFun (-(k : ℝ)))) := by
      rw [hFheq]
      exact intervalIntegral_tendsto_integral hIntMode (tendsto_neg_atTop_atBot.comp hRtop) hRtop
    have hBdyLim := lem_2_3_part1_bdy_lim hDmin hd₁ hd₂ hd₃ hγpos φ hRtop hRmid hPhiGrowth
      hg0CD hg0Supp hk hFloor
    have hTruncCont : ∀ R : ℝ, 0 ≤ R →
        ContinuousOn (fun ω => ∫ t in (-R)..R,
          Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k (-ω) t : ℂ)) Dset := by
      intro R hR
      have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
      have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
      have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine continuousOn_of_dominated (μ := volume.restrict (Ioc (-R) R))
        (bound := fun t => (1 / (4 * Real.pi ^ 2)) *
          ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
           3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4))
        ?_ ?_ hDomInt.integrableOn ?_
      · intro ω hω
        have hP'Ne : ∀ t : ℝ, (-ω) * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
          abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hPhi'Ge ω hω t))
        have hC : Continuous (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)) := by
          refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))).mul ?_
          apply Complex.continuous_ofReal.comp; unfold ibpG2
          refine continuous_const.mul (Continuous.sub ?_ ?_)
          · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
              (fun t => pow_ne_zero 3 (hP'Ne t))
          · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
              (fun t => pow_ne_zero 4 (hP'Ne t))
        exact hC.aestronglyMeasurable
      · intro ω hω
        refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
          have hEq : -2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
              (((-2 * Real.pi * ((-ω) * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE1, one_mul]; exact hg2Bound ω hω t
      · refine Filter.Eventually.of_forall fun t => ?_
        have hP'Ne : ∀ ω ∈ Dset, (-ω) * deriv φ.φ t - (k : ℝ) ≠ 0 := fun ω hω =>
          abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hPhi'Ge ω hω t))
        refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id.neg.mul continuous_const).sub continuous_const)))).continuousOn.mul ?_
        apply Complex.continuous_ofReal.comp_continuousOn; unfold ibpG2
        refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact (continuousOn_id.neg.mul continuousOn_const).div
            (((continuousOn_id.neg.mul continuousOn_const).sub continuousOn_const).pow 3)
            (fun ω hω => pow_ne_zero 3 (hP'Ne ω hω))
        · exact ((continuousOn_const.mul (continuousOn_id.neg.pow 2)).mul continuousOn_const).div
            (((continuousOn_id.neg.mul continuousOn_const).sub continuousOn_const).pow 4)
            (fun ω hω => pow_ne_zero 4 (hP'Ne ω hω))
    have hResLim : Tendsto (fun j : ℕ =>
        ∫ ω in Dset, autocorr g0 ω * ∫ t in (-(Rseq j))..(Rseq j),
          Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k (-ω) t : ℂ))
        atTop (𝓝 (∫ ω in Dset, autocorr g0 ω * residualFk φ.φ k (-ω))) := by
      have hBoundInt : IntegrableOn (fun ω => ‖autocorr g0 ω‖ * Mk) Dset :=
        ((continuous_autocorr hg0CD hg0Supp).norm.mul continuous_const).continuousOn.integrableOn_compact hCompD
      refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖autocorr g0 ω‖ * Mk)
        ?_ ?_ hBoundInt ?_
      · filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
        exact ((continuous_autocorr hg0CD hg0Supp).continuousOn.mul (hTruncCont (Rseq j) hj)).aestronglyMeasurable hMeasD
      · filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
        refine (ae_restrict_iff' hMeasD).mpr (Filter.Eventually.of_forall fun ω hω => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
        have hLe1 : ‖∫ t in Ioc (-(Rseq j)) (Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)‖ ≤
            ∫ t in Ioc (-(Rseq j)) (Rseq j), (1 / (4 * Real.pi ^ 2)) *
              ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
               3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4) := by
          refine norm_integral_le_of_norm_le hDomInt.integrableOn (Filter.Eventually.of_forall fun t => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
            have hEq : -2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
                (((-2 * Real.pi * ((-ω) * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hEq, Complex.norm_exp_ofReal_mul_I]
          rw [hE1, one_mul]; exact hg2Bound ω hω t
        have hLe2 : (∫ t in Ioc (-(Rseq j)) (Rseq j), (1 / (4 * Real.pi ^ 2)) *
            ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
             3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4)) ≤
            ∫ t : ℝ, (1 / (4 * Real.pi ^ 2)) *
              ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
               3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4) :=
          setIntegral_le_integral hDomInt (Filter.Eventually.of_forall fun _ => by
            have := phaseFloor_pos r hγpos k; positivity)
        exact le_trans (le_trans hLe1 hLe2) hDomIntLe
      · refine (ae_restrict_iff' hMeasD).mpr (Filter.Eventually.of_forall fun ω hω => ?_)
        refine tendsto_const_nhds.mul ?_
        have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
        have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
        have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
        have hP'Ne : ∀ t : ℝ, (-ω) * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
          abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hPhi'Ge ω hω t))
        have hC : Continuous (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)) := by
          refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))).mul ?_
          apply Complex.continuous_ofReal.comp; unfold ibpG2
          refine continuous_const.mul (Continuous.sub ?_ ?_)
          · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
              (fun t => pow_ne_zero 3 (hP'Ne t))
          · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
              (fun t => pow_ne_zero 4 (hP'Ne t))
        have hIntG2 : Integrable (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)) volume :=
          hDomInt.mono' hC.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
              have hEq : -2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
                  (((-2 * Real.pi * ((-ω) * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [hEq, Complex.norm_exp_ofReal_mul_I]
            rw [hE1, one_mul]; exact hg2Bound ω hω t)
        exact intervalIntegral_tendsto_integral hIntG2 (tendsto_neg_atTop_atBot.comp hRtop) hRtop
    have hEvEq : ∀ᶠ j in atTop,
        (∫ t in (-(Rseq j))..(Rseq j),
          hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
        (∫ ω in Dset, autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j)))) +
        (∫ ω in Dset, autocorr g0 ω * ∫ t in (-(Rseq j))..(Rseq j),
          Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k (-ω) t : ℂ)) := by
      filter_upwards [hRtop.eventually (eventually_ge_atTop (0 : ℝ))] with j hj
      have hFub : (∫ t in (-(Rseq j))..(Rseq j),
            hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
          ∫ ω in Dset, autocorr g0 ω * ∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
        simp_rw [intervalIntegral.integral_of_le (by linarith : -(Rseq j) ≤ Rseq j)]
        have hLHS_rew : (∫ t in Ioc (-(Rseq j)) (Rseq j),
            hFun t * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * t : ℝ))) =
          ∫ t in Ioc (-(Rseq j)) (Rseq j),
            ∫ ω in Dset, autocorr g0 ω *
              Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          dsimp only [hFun]
          rw [norm_sq_fourier_eq_integral_autocorr hg0CD hg0Supp hg0SubJ (φ.φ t), ← integral_mul_const]
          refine setIntegral_congr_fun hMeasD fun ω _ => ?_
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hSwap : (∫ t in Ioc (-(Rseq j)) (Rseq j),
            ∫ ω in Dset, autocorr g0 ω *
              Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) =
          ∫ ω in Dset, ∫ t in Ioc (-(Rseq j)) (Rseq j),
            autocorr g0 ω *
              Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) := by
          refine MeasureTheory.integral_integral_swap ?_
          have hCProd : Continuous (fun p : ℝ × ℝ =>
              autocorr g0 p.2 * Complex.exp (-2 * Real.pi * Complex.I * (((-p.2) * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ))) :=
            ((continuous_autocorr hg0CD hg0Supp).comp continuous_snd).mul
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_snd.neg.mul (φ.smooth.continuous.comp continuous_fst)).sub
                  (continuous_const.mul continuous_fst)))))
          have hIntOn : IntegrableOn (fun p : ℝ × ℝ =>
              autocorr g0 p.2 * Complex.exp (-2 * Real.pi * Complex.I * (((-p.2) * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ)))
              (Icc (-(Rseq j)) (Rseq j) ×ˢ Dset) (volume.prod volume) :=
            hCProd.continuousOn.integrableOn_compact (isCompact_Icc.prod hCompD)
          have hIntProd : Integrable (fun p : ℝ × ℝ =>
              autocorr g0 p.2 * Complex.exp (-2 * Real.pi * Complex.I * (((-p.2) * φ.φ p.1 - (k : ℝ) * p.1 : ℝ) : ℂ)))
              ((volume.prod volume).restrict (Ioc (-(Rseq j)) (Rseq j) ×ˢ Dset)) :=
            hIntOn.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
          rwa [← Measure.prod_restrict] at hIntProd
        rw [hLHS_rew, hSwap]
        refine setIntegral_congr_fun hMeasD fun ω _ => ?_
        rw [integral_const_mul]
      rw [hFub]
      have hIBP : ∀ ω ∈ Dset,
          (∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) =
          (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j))) +
          (∫ t in (-(Rseq j))..(Rseq j),
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)) := by
        intro ω hω
        have hP'Ne : ∀ t : ℝ, (-ω) * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t =>
          abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hPhi'Ge ω hω t))
        have hD1C : Continuous (deriv φ.φ) := φ.smooth.continuous_deriv (by simp)
        have hD2C : Continuous (iteratedDeriv 2 φ.φ) := φ.smooth.continuous_iteratedDeriv 2 (by simp)
        have hD3C : Continuous (iteratedDeriv 3 φ.φ) := φ.smooth.continuous_iteratedDeriv 3 (by simp)
        have hC1 : Continuous (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul φ.smooth.continuous).sub (continuous_const.mul continuous_id))))
        have hC2 : Continuous (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (ibpG2 φ.φ k (-ω) t : ℂ)) := by
          refine hC1.mul (Complex.continuous_ofReal.comp ?_)
          unfold ibpG2
          refine continuous_const.mul (Continuous.sub ?_ ?_)
          · exact (continuous_const.mul hD3C).div (((continuous_const.mul hD1C).sub continuous_const).pow 3)
              (fun t => pow_ne_zero 3 (hP'Ne t))
          · exact (continuous_const.mul (hD2C.pow 2)).div (((continuous_const.mul hD1C).sub continuous_const).pow 4)
              (fun t => pow_ne_zero 4 (hP'Ne t))
        have hEqSub : (fun t => Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (1 - (ibpG2 φ.φ k (-ω) t : ℂ))) =
            (fun t => Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) -
              Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
                (ibpG2 φ.φ k (-ω) t : ℂ)) := by ext t; ring
        have hIntSub : IntervalIntegrable (fun t =>
            Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
              (1 - (ibpG2 φ.φ k (-ω) t : ℂ))) volume (-(Rseq j)) (Rseq j) := by
          rw [hEqSub]; exact (hC1.sub hC2).intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j)
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_ibpU φ.smooth k (-ω) t (hP'Ne t)) hIntSub
        rw [hEqSub, intervalIntegral.integral_sub
          (hC1.intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j))
          (hC2.intervalIntegrable (μ := volume) (-(Rseq j)) (Rseq j))] at hFTC
        linear_combination hFTC
      have hIntA : IntegrableOn (fun ω => autocorr g0 ω * (ibpU φ.φ k (-ω) (Rseq j) - ibpU φ.φ k (-ω) (-(Rseq j)))) Dset := by
        have hP'Ne : ∀ (t : ℝ) (ω : ℝ), ω ∈ Dset → (-ω) * deriv φ.φ t - (k : ℝ) ≠ 0 := fun t ω hω =>
          abs_pos.mp (lt_of_lt_of_le (phaseFloor_pos r hγpos k) (hPhi'Ge ω hω t))
        have hUC : ∀ t : ℝ, ContinuousOn (fun ω => ibpU φ.φ k (-ω) t) Dset := fun t => by
          unfold ibpU
          refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_id.neg.mul continuous_const).sub continuous_const)))).continuousOn.mul (ContinuousOn.sub ?_ ?_)
          · exact continuousOn_const.div (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_id.neg.mul continuousOn_const).sub continuousOn_const)))
              (fun ω hω => mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
                (Complex.ofReal_ne_zero.mpr (hP'Ne t ω hω)))
          · exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.neg.mul continuousOn_const)).div
              (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
                ((continuousOn_id.neg.mul continuousOn_const).sub continuousOn_const)).pow 3))
              (fun ω hω => mul_ne_zero (mul_ne_zero (by norm_num)
                (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))))
                (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hP'Ne t ω hω))))
        exact ((continuous_autocorr hg0CD hg0Supp).continuousOn.mul ((hUC _).sub (hUC _))).integrableOn_compact hCompD
      have hIntB : IntegrableOn (fun ω => autocorr g0 ω * ∫ t in (-(Rseq j))..(Rseq j),
          Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
            (ibpG2 φ.φ k (-ω) t : ℂ)) Dset :=
        ((continuous_autocorr hg0CD hg0Supp).continuousOn.mul (hTruncCont (Rseq j) hj)).integrableOn_compact hCompD
      rw [← integral_add hIntA hIntB]
      refine setIntegral_congr_fun hMeasD fun ω hω => ?_
      rw [hIBP ω hω, mul_add]
    have hLimRHS := hBdyLim.add hResLim
    rw [zero_add] at hLimRHS
    exact tendsto_nhds_unique hLimLHS (hLimRHS.congr' (hEvEq.mono fun _ h => h.symm))
  change ‖𝓕 hFun (-(k : ℝ))‖ ≤ 6 * (b - a) * (∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk
  rw [hModeEq]
  have hFkLe : ∀ ω ∈ Dset, ‖residualFk φ.φ k (-ω)‖ ≤ Mk := by
    intro ω hω
    unfold residualFk
    have hLe1 : ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ)) *
        (ibpG2 φ.φ k (-ω) t : ℂ)‖ ≤
        ∫ t : ℝ, (1 / (4 * Real.pi ^ 2)) *
          ((2 * b) * |iteratedDeriv 3 φ.φ t| / (phaseFloor r γfr k) ^ 3 +
           3 * (2 * b) ^ 2 * (iteratedDeriv 2 φ.φ t) ^ 2 / (phaseFloor r γfr k) ^ 4) := by
      refine norm_integral_le_of_norm_le hDomInt (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hE1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
        have hEq : -2 * Real.pi * Complex.I * (((-ω) * φ.φ t - (k : ℝ) * t : ℝ) : ℂ) =
            (((-2 * Real.pi * ((-ω) * φ.φ t - (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hEq, Complex.norm_exp_ofReal_mul_I]
      rw [hE1, one_mul]; exact hg2Bound ω hω t
    exact le_trans hLe1 hDomIntLe
  have hIntConst : IntegrableOn (fun _ : ℝ => (∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk) Dset :=
    integrableOn_const (hs := hCompD.measure_lt_top.ne)
  have hLeInt : ‖∫ ω in Dset, autocorr g0 ω * residualFk φ.φ k (-ω)‖ ≤
      ∫ _ in Dset, (∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk := by
    refine norm_integral_le_of_norm_le hIntConst ((ae_restrict_iff' hMeasD).mpr
      (Filter.Eventually.of_forall fun ω hω => ?_))
    rw [norm_mul]
    exact mul_le_mul (norm_autocorr_le hg0CD hg0Supp ω) (hFkLe ω hω) (norm_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hLeInt
  calc ‖∫ ω in Dset, autocorr g0 ω * residualFk φ.φ k (-ω)‖
      ≤ (volume Dset).toReal * ((∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk) := hLeInt
    _ ≤ (6 * (b - a)) * ((∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk) :=
        mul_le_mul_of_nonneg_right hVolD (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) hMkNonneg)
    _ = 6 * (b - a) * (∫ η : ℝ, ‖g0 η‖ ^ 2) * Mk := by ring

private lemma summable_inv_one_add_int_sq : Summable (fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2)) := by
  have hP2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  have hPos : Summable (fun n : ℕ => 1 / (1 + ((n : ℝ) + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)) hP2
  have hNat : Summable (fun n : ℕ => 1 / (1 + (n : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add] using hPos
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hNat, by simpa using hNat⟩

private lemma diffeo_abs_growth {Dmin dmin dmax Dmax C₀ : ℝ}
    (hDmax : 0 < Dmax) (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀) (t : ℝ) :
    |t| / Dmax ≤ |φ.φ t| := by
  have hDiff : ∀ x : ℝ, HasDerivAt φ.φ (deriv φ.φ x) x := fun x => (φ.smooth.differentiable (by simp) x).hasDerivAt
  have hNonneg : ∀ s : ℝ, 0 ≤ s → s / Dmax ≤ φ.φ s := fun s hs => by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun x _ => hDiff x) ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable 0 s)
    rw [φ.zero_eq, sub_zero] at hFTC
    have hLe := intervalIntegral.integral_mono_on hs
      (continuous_const.intervalIntegrable (μ := volume) 0 s)
      ((φ.smooth.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 s)
      (fun x _ => (φ.deriv_bounds x).1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hFTC] at hLe
    linarith [show s * (1 / Dmax) = s / Dmax by ring]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (le_trans (div_nonneg ht hDmax.le) (hNonneg t ht))]
    exact hNonneg t ht
  · rw [abs_of_neg ht, ← abs_neg, ← φ.odd t,
      abs_of_nonneg (le_trans (div_nonneg (by linarith) hDmax.le) (hNonneg (-t) (by linarith)))]
    exact hNonneg (-t) (by linarith)

private lemma lem_2_3_part1_zero_term {Dmin dmin dmax Dmax C₀ : ℝ}
    (hDmin : 0 < Dmin) (hDmax : 0 < Dmax) (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
    {f : ℝ → ℂ} (hfCont : Continuous f)
    (hIntHReal : Integrable (fun t : ℝ => ‖f (φ.φ t)‖ ^ 2) volume)
    (hIntFReal : Integrable (fun u : ℝ => ‖f u‖ ^ 2) volume) :
    Dmin * (∫ u : ℝ, ‖f u‖ ^ 2) ≤ (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) ∧
    (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) ≤ Dmax * (∫ u : ℝ, ‖f u‖ ^ 2) := by
  have hPhiGrowth := diffeo_abs_growth hDmax φ
  have hCovR : ∀ R : ℝ, 0 ≤ R →
      (1 / Dmax) * (∫ t in (-R)..R, ‖f (φ.φ t)‖ ^ 2) ≤ (∫ u in (φ.φ (-R))..(φ.φ R), ‖f u‖ ^ 2) ∧
      (∫ u in (φ.φ (-R))..(φ.φ R), ‖f u‖ ^ 2) ≤ (1 / Dmin) * (∫ t in (-R)..R, ‖f (φ.φ t)‖ ^ 2) := by
    intro R hR
    have hSub : (∫ t in (-R)..R, ‖f (φ.φ t)‖ ^ 2 * deriv φ.φ t) =
        ∫ u in (φ.φ (-R))..(φ.φ R), ‖f u‖ ^ 2 := by
      have h1 := intervalIntegral.integral_comp_mul_deriv
        (a := -R) (b := R) (f := φ.φ) (f' := deriv φ.φ) (g := fun u => ‖f u‖ ^ 2)
        (fun x _ => (φ.smooth.differentiable (by simp) x).hasDerivAt)
        (φ.smooth.continuous_deriv (by simp)).continuousOn
        (hfCont.norm.pow 2)
      simpa [mul_comm] using h1
    rw [← hSub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hInt1 : IntervalIntegrable (fun t => ‖f (φ.φ t)‖ ^ 2 * deriv φ.φ t) volume (-R) R :=
      ((hfCont.comp φ.smooth.continuous).norm.pow 2 |>.mul
        (φ.smooth.continuous_deriv (by simp))).intervalIntegrable (-R) R
    have hIntL : IntervalIntegrable (fun t => (1 / Dmax) * ‖f (φ.φ t)‖ ^ 2) volume (-R) R :=
      (continuous_const.mul ((hfCont.comp φ.smooth.continuous).norm.pow 2)).intervalIntegrable (-R) R
    have hIntU : IntervalIntegrable (fun t => (1 / Dmin) * ‖f (φ.φ t)‖ ^ 2) volume (-R) R :=
      (continuous_const.mul ((hfCont.comp φ.smooth.continuous).norm.pow 2)).intervalIntegrable (-R) R
    constructor
    · refine intervalIntegral.integral_mono_on (by linarith) hIntL hInt1 fun t _ => ?_
      rw [mul_comm (‖f (φ.φ t)‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (φ.deriv_bounds t).1 (sq_nonneg _)
    · refine intervalIntegral.integral_mono_on (by linarith) hInt1 hIntU fun t _ => ?_
      rw [mul_comm (‖f (φ.φ t)‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (φ.deriv_bounds t).2 (sq_nonneg _)
  have hPhiTop : Tendsto (fun R : ℝ => φ.φ R) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hDmax)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 := hPhiGrowth R
    rw [abs_of_nonneg hR] at h1
    have hpos : 0 ≤ φ.φ R := by
      have := φ.strictMono.monotone hR; rwa [φ.zero_eq] at this
    rwa [abs_of_nonneg hpos] at h1
  have hPhiBot : Tendsto (fun R : ℝ => φ.φ (-R)) atTop atBot := by
    have : (fun R : ℝ => φ.φ (-R)) = fun R => -(φ.φ R) := funext fun R => φ.odd R
    rw [this]; exact tendsto_neg_atTop_atBot.comp hPhiTop
  have hLimH : Tendsto (fun R : ℝ => ∫ t in (-R)..R, ‖f (φ.φ t)‖ ^ 2) atTop
      (𝓝 (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2)) :=
    intervalIntegral_tendsto_integral hIntHReal tendsto_neg_atTop_atBot tendsto_id
  have hLimF : Tendsto (fun R : ℝ => ∫ u in (φ.φ (-R))..(φ.φ R), ‖f u‖ ^ 2) atTop
      (𝓝 (∫ u : ℝ, ‖f u‖ ^ 2)) :=
    intervalIntegral_tendsto_integral hIntFReal hPhiBot hPhiTop
  have hLoLim : (1 / Dmax) * (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) ≤ ∫ u : ℝ, ‖f u‖ ^ 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hLimH) hLimF
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => (hCovR R hR).1)
  have hHiLim : (∫ u : ℝ, ‖f u‖ ^ 2) ≤ (1 / Dmin) * (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) :=
    le_of_tendsto_of_tendsto hLimF (tendsto_const_nhds.mul hLimH)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => (hCovR R hR).2)
  constructor
  · have := mul_le_mul_of_nonneg_left hHiLim hDmin.le
    have hEq : Dmin * (1 / Dmin * ∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) = ∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2 := by
      field_simp [ne_of_gt hDmin]
    linarith
  · have := mul_le_mul_of_nonneg_left hLoLim hDmax.le
    have hEq : Dmax * (1 / Dmax * ∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) = ∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2 := by
      field_simp [ne_of_gt hDmax]
    linarith

private lemma volume_symBandDiff_le {a b : ℝ} (hab : a < b) :
    (volume (symBandDiff a b)).toReal ≤ 6 * (b - a) := by
  have h1 : volume (symBandDiff a b) ≤ volume (Icc (-(b - a)) (b - a)) +
      volume (Icc (-2 * b) (-2 * a)) + volume (Icc (2 * a) (2 * b)) := by
    unfold symBandDiff
    exact le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
  have hFinRHS : volume (Icc (-(b - a)) (b - a)) +
      volume (Icc (-2 * b) (-2 * a)) + volume (Icc (2 * a) (2 * b)) ≠ ⊤ := by simp
  calc (volume (symBandDiff a b)).toReal
      ≤ (volume (Icc (-(b - a)) (b - a)) + volume (Icc (-2 * b) (-2 * a)) +
          volume (Icc (2 * a) (2 * b))).toReal := ENNReal.toReal_mono hFinRHS h1
    _ = (volume (Icc (-(b - a)) (b - a))).toReal + (volume (Icc (-2 * b) (-2 * a))).toReal +
          (volume (Icc (2 * a) (2 * b))).toReal := by
        rw [ENNReal.toReal_add (by simp) measure_Icc_lt_top.ne,
          ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne]
    _ = 6 * (b - a) := by
        simp only [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ (b - a) - -(b - a)),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ -2 * a - -2 * b),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * b - 2 * a)]
        ring

/-- **Lemma 2.3(1):** Half-window frame bound with `C₀`-independent constant `Kfr ≥ 0`. -/
theorem lem_2_3_part1
    (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hWin : InHalfWindow m Dmin Dmax a b) :
    ∃ Kfr : ℝ, 0 ≤ Kfr ∧
      ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
        (g : Lp ℂ 2 (volume.restrict (symBand a b))),
        g ∈ HermL2 (symBand a b) →
        Summable (fun n : ℤ => ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
        (Dmin - Kfr / C₀) * ‖g‖ ^ 2 ≤
          (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
        (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ≤
          (Dmax + Kfr / C₀) * ‖g‖ ^ 2 := by
  classical
  have hDmax : 0 < Dmax := by linarith
  have hDle : Dmin ≤ Dmax := by linarith
  have ha0 : 0 < a := by
    rcases hWin with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hab : a < b := by rcases hWin with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> exact h2
  have hb0 : 0 < b := lt_trans ha0 hab
  obtain ⟨r, γfr, hγpos, hFloor⟩ := halfWindow_phaseFloor_le hDmin hDle hWin
  set Δ := 1 / Dmin - 1 / Dmax
  have hΔ : 0 ≤ Δ := by
    dsimp only [Δ]; exact sub_nonneg.mpr (one_div_le_one_div_of_le hDmin hDle)
  have hMr1 : 0 ≤ bumpMr 1 := bumpMr_nonneg 1
  have hMr2 : 0 ≤ bumpMr 2 := bumpMr_nonneg 2
  set S3 := (4 * (r : ℝ) + 3) / γfr ^ 3 + 4
  set S4 := (4 * (r : ℝ) + 3) / γfr ^ 4 + 4
  set Kfr : ℝ := 6 * (b - a) * (1 / (2 * Real.pi ^ 2)) *
    ((2 * b) * Δ * bumpMr 2 * S3 + 3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 * S4)
  have hKfr0 : 0 ≤ Kfr := by dsimp only [Kfr, S3, S4]; positivity
  set J := symBand a b
  refine ⟨Kfr, hKfr0, fun C₀ hC₀ φ g _hgHerm => ?_⟩
  set Dset := symBandDiff a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hCompJ : IsCompact J := isCompact_Icc.union isCompact_Icc
  have hFinJ : volume J < ⊤ := hCompJ.measure_lt_top
  have hMeasD : MeasurableSet Dset := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hCompD : IsCompact Dset := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
  have hVolD : (volume Dset).toReal ≤ 6 * (b - a) := volume_symBandDiff_le hab
  let DenseSet : Set (Lp ℂ 2 (volume.restrict J)) :=
    {h | ∃ (g0 : ℝ → ℂ) (hMem : MemLp g0 2 (volume.restrict J)),
      IsSmoothCompactSupportIn (symBandOpen a b) g0 ∧ h = hMem.toLp g0}
  have hDense : ∀ (f : Lp ℂ 2 (volume.restrict J)) (ε : ℝ), 0 < ε → ∃ h ∈ DenseSet, ‖f - h‖ < ε := by
    intro f ε hε
    obtain ⟨g0, hMem, hSm, hDist⟩ := exists_smooth_compact_approx_symBand ha0 hab f hε
    exact ⟨hMem.toLp g0, ⟨g0, hMem, hSm, rfl⟩, hDist⟩
  refine extend_frame_bounds_of_dense hFinJ (fun k => φ.φ k)
    (L := Dmin - Kfr / C₀) (U := Dmax + Kfr / C₀) (by positivity)
    hDense (fun h hhD => ?_) g
  obtain ⟨g0, hMem, ⟨hg0CD, hg0Supp, hg0Sub⟩, rfl⟩ := hhD
  have hg0SubJ : tsupport g0 ⊆ J := Subset.trans hg0Sub (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
  -- Define f(u) = ∫_J g0(ξ) exp(2πi u ξ) dξ and hFun(t) = ‖f(φ t)‖^2 (as ℂ)
  let f : ℝ → ℂ := fun u => ∫ ξ in J, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))
  have hfEq : ∀ u : ℝ, f u = 𝓕 g0 (-u) := by
    intro u
    dsimp only [f]
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ J
    · rw [Set.indicator_of_mem hξ]; dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hξ]
      have hg00 : g0 ξ = 0 := by by_contra hne; exact hξ (hg0SubJ (subset_tsupport g0 hne))
      simp [hg00]
  have hSampleEq : ∀ n : ℤ, sampleCoord J (fun k => φ.φ k) (hMem.toLp g0) n = f (φ.φ n) := by
    intro n
    unfold sampleCoord; dsimp only [f]
    refine integral_congr_ae ?_
    filter_upwards [hMem.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hNormSq : ‖hMem.toLp g0‖ ^ 2 = ∫ ξ in J, ‖g0 ξ‖ ^ 2 := memLp_toLp_norm_sq_eq_integral hMem
  have hIntG0Full : (∫ η : ℝ, ‖g0 η‖ ^ 2) = ‖hMem.toLp g0‖ ^ 2 := by
    rw [hNormSq, ← integral_indicator hMeasJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    by_cases hη : η ∈ J
    · rw [Set.indicator_of_mem hη]
    · rw [Set.indicator_of_notMem hη]
      have hg00 : g0 η = 0 := by by_contra hne; exact hη (hg0SubJ (subset_tsupport g0 hne))
      simp [hg00]
  -- Decay of f(u) and hFun(t) = (‖f(φ t)‖^2 : ℂ)
  obtain ⟨Cf, hCf0, hCf⟩ := fourier_decay_sq_of_smooth_compact hg0CD hg0Supp
  have hfDecay : ∀ u : ℝ, ‖f u‖ ≤ Cf / (1 + u ^ 2) := fun u => by
    rw [hfEq u]; simpa using hCf (-u)
  have hfCont : Continuous f := by
    have : f = fun u => 𝓕 g0 (-u) := funext hfEq
    rw [this]
    let gS : 𝓢(ℝ, ℂ) := hg0Supp.toSchwartzMap hg0CD
    exact (𝓕 gS).continuous.comp continuous_neg
  let hFun : ℝ → ℂ := fun t => ((‖f (φ.φ t)‖ ^ 2 : ℝ) : ℂ)
  have hContH : Continuous hFun :=
    Complex.continuous_ofReal.comp ((hfCont.comp φ.smooth.continuous).norm.pow 2)
  have hPhiGrowth : ∀ t : ℝ, |t| / Dmax ≤ |φ.φ t| := diffeo_abs_growth hDmax φ
  have hHDecay : ∀ t : ℝ, ‖hFun t‖ ≤ (Cf ^ 2 * max 1 (Dmax ^ 2)) / (1 + t ^ 2) := by
    intro t
    dsimp only [hFun]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖f (φ.φ t)‖ ^ 2 ≤ (Cf / (1 + (φ.φ t) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hfDecay (φ.φ t)) 2
    have h2 : 1 ≤ 1 + (φ.φ t) ^ 2 := by nlinarith [sq_nonneg (φ.φ t)]
    have h3 : (Cf / (1 + (φ.φ t) ^ 2)) ^ 2 ≤ Cf ^ 2 / (1 + (φ.φ t) ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Cf)
    have hPhiSq : t ^ 2 / Dmax ^ 2 ≤ (φ.φ t) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hPhiGrowth t) 2
      rw [div_pow, sq_abs, sq_abs] at this; exact this
    have hM1 : 1 ≤ max 1 (Dmax ^ 2) := le_max_left _ _
    have hMD : Dmax ^ 2 ≤ max 1 (Dmax ^ 2) := le_max_right _ _
    have hDen : 1 + t ^ 2 ≤ max 1 (Dmax ^ 2) * (1 + (φ.φ t) ^ 2) := by
      have hA : t ^ 2 ≤ (φ.φ t) ^ 2 * Dmax ^ 2 := (div_le_iff₀ (by positivity)).mp hPhiSq
      have hB : (φ.φ t) ^ 2 * Dmax ^ 2 ≤ (φ.φ t) ^ 2 * max 1 (Dmax ^ 2) :=
        mul_le_mul_of_nonneg_left hMD (sq_nonneg _)
      nlinarith
    have h4 : Cf ^ 2 / (1 + (φ.φ t) ^ 2) ≤ (Cf ^ 2 * max 1 (Dmax ^ 2)) / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg Cf]
    exact le_trans (le_trans h1 h3) h4
  have hBigOH : hFun =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cf ^ 2 * max 1 (Dmax ^ 2), ?_⟩
    filter_upwards [closedBall_compl_mem_cocompact (1 : ℝ)] with t ht
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    have hAbsPos : 0 < |t| := lt_trans zero_lt_one ht
    have htSqPos : 0 < t ^ 2 := by rw [← sq_abs]; positivity
    have hRpow : ‖|t| ^ (-(2 : ℝ))‖ = 1 / t ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hAbsPos _),
        Real.rpow_neg hAbsPos.le, Real.rpow_two, sq_abs, one_div]
    rw [hRpow]
    have hLe : (Cf ^ 2 * max 1 (Dmax ^ 2)) / (1 + t ^ 2) ≤ (Cf ^ 2 * max 1 (Dmax ^ 2)) * (1 / t ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) htSqPos (by linarith)
    exact le_trans (hHDecay t) hLe
  have hIntH : Integrable hFun volume := by
    have hDomInt : Integrable (fun t : ℝ => (Cf ^ 2 * max 1 (Dmax ^ 2)) * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hDomInt.mono' hContH.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    simpa [div_eq_mul_inv] using hHDecay t
  have hIntHReal : Integrable (fun t : ℝ => ‖f (φ.φ t)‖ ^ 2) volume := by
    have := hIntH.norm
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [hFun]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hIntFReal : Integrable (fun u : ℝ => ‖f u‖ ^ 2) volume := by
    have hDomInt : Integrable (fun u : ℝ => Cf ^ 2 * (1 + u ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hDomInt.mono' (hfCont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖f u‖ ^ 2 ≤ (Cf / (1 + u ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfDecay u) 2
    have h2 : (Cf / (1 + u ^ 2)) ^ 2 ≤ Cf ^ 2 * (1 + u ^ 2)⁻¹ := by
      rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) (sq_nonneg Cf)
    exact le_trans h1 h2
  have hZeroTerm : Dmin * ‖hMem.toLp g0‖ ^ 2 ≤ (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) ∧
      (∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2) ≤ Dmax * ‖hMem.toLp g0‖ ^ 2 := by
    have hPlanch : (∫ u : ℝ, ‖f u‖ ^ 2) = ‖hMem.toLp g0‖ ^ 2 := by
      rw [hNormSq]; exact plancherel_of_smooth_compact hMeasJ hg0CD hg0Supp hg0SubJ
    have h0 := lem_2_3_part1_zero_term hDmin hDmax φ hfCont hIntHReal hIntFReal
    rwa [hPlanch] at h0
  -- k ≠ 0 terms via two-step IBP + Riemann-Lebesgue boundary vanishing
  obtain ⟨Rseq, hRtop, hRmid⟩ := φ.midpoint_seq
  let MkFr : ℤ → ℝ := fun k =>
    (1 / (2 * Real.pi ^ 2 * C₀)) *
      ((2 * b) * Δ * bumpMr 2 / (phaseFloor r γfr k) ^ 3 +
       3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 / (phaseFloor r γfr k) ^ 4)
  have hMkFrNonneg : ∀ k : ℤ, 0 ≤ MkFr k := fun k => by
    have := phaseFloor_pos r hγpos k; dsimp only [MkFr]; positivity
  have hMkFrSum : Summable MkFr ∧ (∑' k : ℤ, MkFr k) ≤ (Kfr / (6 * (b - a))) / C₀ := by
    obtain ⟨hS3, hLe3⟩ := tsum_inv_phaseFloor_pow r hγpos (Or.inl rfl)
    obtain ⟨hS4, hLe4⟩ := tsum_inv_phaseFloor_pow r hγpos (Or.inr rfl)
    have hEq : MkFr = fun k =>
        ((1 / (2 * Real.pi ^ 2 * C₀)) * ((2 * b) * Δ * bumpMr 2)) * (1 / (phaseFloor r γfr k) ^ 3) +
        ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * (1 / (phaseFloor r γfr k) ^ 4) := by
      ext k; dsimp only [MkFr]; ring
    have hSum : Summable MkFr := by
      rw [hEq]; exact (hS3.mul_left _).add (hS4.mul_left _)
    refine ⟨hSum, ?_⟩
    rw [hEq, Summable.tsum_add (hS3.mul_left _) (hS4.mul_left _), tsum_mul_left, tsum_mul_left]
    have h1 : ((1 / (2 * Real.pi ^ 2 * C₀)) * ((2 * b) * Δ * bumpMr 2)) *
        (∑' k : ℤ, 1 / (phaseFloor r γfr k) ^ 3) ≤
        ((1 / (2 * Real.pi ^ 2 * C₀)) * ((2 * b) * Δ * bumpMr 2)) * S3 :=
      mul_le_mul_of_nonneg_left hLe3 (by positivity)
    have h2 : ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) *
        (∑' k : ℤ, 1 / (phaseFloor r γfr k) ^ 4) ≤
        ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * S4 :=
      mul_le_mul_of_nonneg_left hLe4 (by positivity)
    have hAlg : ((1 / (2 * Real.pi ^ 2 * C₀)) * ((2 * b) * Δ * bumpMr 2)) * S3 +
        ((1 / (2 * Real.pi ^ 2 * C₀)) * (3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2)) * S4 =
        (Kfr / (6 * (b - a))) / C₀ := by
      have hba : 6 * (b - a) ≠ 0 := ne_of_gt (by linarith)
      have hKeq : Kfr / (6 * (b - a)) = (1 / (2 * Real.pi ^ 2)) *
          ((2 * b) * Δ * bumpMr 2 * S3 + 3 * (2 * b) ^ 2 * Δ ^ 2 * (bumpMr 1) ^ 2 * S4) := by
        dsimp only [Kfr]
        rw [mul_assoc (6 * (b - a)), mul_div_cancel_left₀ _ hba]
      rw [hKeq]; ring
    linarith
  have hModeNorm : ∀ k : ℤ, k ≠ 0 → ‖𝓕 hFun (-(k : ℝ))‖ ≤ 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * MkFr k := by
    intro k hk
    have h1 := lem_2_3_part1_mode_bound hDmin hd₁ hd₂ hd₃ ha0 hab hγpos φ hPhiGrowth
      hg0CD hg0Supp hg0SubJ hContH hIntH hVolD hFloor hk
    rwa [hIntG0Full] at h1
  have hSumFh : Summable (fun k : ℤ => 𝓕 hFun (k : ℝ)) := by
    rw [← (Equiv.neg ℤ).summable_iff]
    let bound : ℤ → ℝ := fun k => if k = 0 then ‖𝓕 hFun 0‖ else 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * MkFr k
    have hSumBound : Summable bound := by
      have hBase : Summable (fun k : ℤ => 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * MkFr k) :=
        hMkFrSum.1.mul_left _
      refine (hBase.congr_cofinite ?_)
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
      simp only [Set.mem_ofPred_eq, bound] at hk
      by_contra hne
      exact hk (by simp [Set.mem_singleton_iff.not.mp hne])
    refine Summable.of_norm_bounded hSumBound fun k => ?_
    change ‖𝓕 hFun (↑(-k) : ℝ)‖ ≤ bound k
    by_cases hk : k = 0
    · simp [bound, hk]
    · simp only [bound, hk, ↓reduceIte, Int.cast_neg]
      exact hModeNorm k hk
  have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hContH one_lt_two hBigOH hSumFh 0
  have hFour0 : ∀ n : ℤ, fourier n (0 : UnitAddCircle) = 1 := fun n => by simp [fourier_apply]
  simp only [zero_add, QuotientAddGroup.mk_zero, hFour0, mul_one] at hPoisson
  have hSumSample : Summable (fun n : ℤ => ‖sampleCoord J (fun k => φ.φ k) (hMem.toLp g0) n‖ ^ 2) := by
    have hMaj : Summable (fun n : ℤ => (Cf ^ 2 * max 1 (Dmax ^ 2)) / (1 + (n : ℝ) ^ 2)) :=
      (summable_inv_one_add_int_sq.mul_left (Cf ^ 2 * max 1 (Dmax ^ 2))).congr fun n => by
        rw [mul_one_div]
    have hSumH : Summable (fun n : ℤ => ‖f (φ.φ n)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun n => by
          have := hHDecay (n : ℝ)
          dsimp only [hFun] at this
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
          exact this)
        hMaj
    exact hSumH.congr fun n => by rw [hSampleEq n]
  have hDiff : ‖(∑' n : ℤ, hFun n) - 𝓕 hFun 0‖ ≤ (Kfr / C₀) * ‖hMem.toLp g0‖ ^ 2 := by
    rw [hPoisson, ← (Equiv.neg ℤ).tsum_eq]
    let tail : ℤ → ℂ := fun k => if k = 0 then 0 else 𝓕 hFun (-(k : ℝ))
    have hSumTail : Summable tail := by
      have hS := ((Equiv.neg ℤ).summable_iff.mpr hSumFh)
      refine hS.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
      simp only [Set.mem_ofPred_eq, tail] at hk
      by_contra hne
      exact hk (by simp [Set.mem_singleton_iff.not.mp hne])
    have hEqSum : (∑' k : ℤ, 𝓕 hFun (↑(Equiv.neg ℤ k) : ℝ)) = 𝓕 hFun 0 + ∑' k : ℤ, tail k := by
      have hSingle : (∑' k : ℤ, if k = (0 : ℤ) then 𝓕 hFun 0 else 0) = 𝓕 hFun 0 := by simp
      have hPoint : (fun k : ℤ => 𝓕 hFun (↑(Equiv.neg ℤ k) : ℝ)) =
          fun k : ℤ => (if k = (0 : ℤ) then 𝓕 hFun 0 else 0) + tail k := by
        ext k; dsimp only [tail]; by_cases hk : k = 0 <;> simp [hk]
      rw [hPoint, Summable.tsum_add
        (summable_of_ne_finset_zero (s := {0}) (fun b hb => by simp [Finset.mem_singleton.not.mp hb]))
        hSumTail, hSingle]
    rw [hEqSum, add_sub_cancel_left]
    have hSumNorm : Summable (fun k : ℤ => ‖tail k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hMkFrSum.1.mul_left (6 * (b - a) * ‖hMem.toLp g0‖ ^ 2))
      dsimp only [tail]
      by_cases hk : k = 0
      · simp [hk]; exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hMkFrNonneg 0)
      · simp only [hk, ↓reduceIte]; exact hModeNorm k hk
    calc ‖∑' k : ℤ, tail k‖
        ≤ ∑' k : ℤ, ‖tail k‖ := norm_tsum_le_tsum_norm hSumNorm
      _ ≤ ∑' k : ℤ, 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * MkFr k := by
          refine hSumNorm.tsum_le_tsum (fun k => ?_) (hMkFrSum.1.mul_left _)
          dsimp only [tail]
          by_cases hk : k = 0
          · simp [hk]; exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hMkFrNonneg 0)
          · simp only [hk, ↓reduceIte]; exact hModeNorm k hk
      _ = 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * (∑' k : ℤ, MkFr k) := tsum_mul_left
      _ ≤ 6 * (b - a) * ‖hMem.toLp g0‖ ^ 2 * ((Kfr / (6 * (b - a))) / C₀) :=
          mul_le_mul_of_nonneg_left hMkFrSum.2 (by positivity)
      _ = (Kfr / C₀) * ‖hMem.toLp g0‖ ^ 2 := by
          have hba : 6 * (b - a) ≠ 0 := ne_of_gt (by linarith)
          have h1 : (6 * (b - a)) * (Kfr / (6 * (b - a)) / C₀) = Kfr / C₀ := by
            rw [← mul_div_assoc, mul_div_cancel₀ Kfr hba]
          rw [mul_right_comm (6 * (b - a)), h1]
  have hTsumEq : (∑' n : ℤ, hFun n) = ((∑' n : ℤ, ‖sampleCoord J (fun k => φ.φ k) (hMem.toLp g0) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n; dsimp only [hFun]; rw [hSampleEq n]
  have hF0Eq : 𝓕 hFun 0 = ((∫ t : ℝ, ‖f (φ.φ t)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul]
    dsimp only [hFun]
    exact integral_ofReal
  rw [hTsumEq, hF0Eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hDiff
  refine ⟨hSumSample, ?_, ?_⟩
  · rw [sub_mul]; linarith only [hZeroTerm.1, hDiff.1]
  · rw [add_mul]; linarith only [hZeroTerm.2, hDiff.2]

end Lane1
end KLLevelZero
end