/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import KLLevelZero.Proofs.Lane2.Basic
public import KLLevelZero.Proofs.Lane2.Cor12

/-!
# Proof of Lemma 3.1 (Isolated Origin Support Implies Pure Dirac Mass and `O(1)` Discrepancy)

100% unconditional Mathlib proof (zero black-box distribution structure theorem):
1. Using the order-`≤ 2` `W^{2,1}` bound on `deltaHatEval1D Λ`, any `φ ∈ C_c^∞((-η, η))` with
   `φ 0 = 0` and `deriv φ 0 = 0` satisfies `deltaHatEval1D Λ φ = 0` via the cutoff
   `ψ_ε(ξ) = φ(ξ) χ(ξ/ε)` (`‖ψ_ε‖_{L¹} + ‖ψ_ε''‖_{L¹} = O(ε) → 0`).
2. Hence `deltaHatEval1D Λ φ = c₀ φ(0) + c₁ φ'(0)`; scaling `ρ₁(r ξ)` as `r → ∞` forces `c₁ = 0`.
3. Taking a real even nonnegative bump `h ∈ C_c^∞((-η/2, η/2))` with `‖h‖₂ = 1` gives
   `θ = 𝓕 (h * h) = |𝓕 h|² ∈ 𝓢(ℝ, ℂ)` tiling `Λ` at level `c₀ > 0`, and Tonelli yields
   uniformly bounded `O(1)` discrepancy and `HasUniformDensity1D Λ c₀`.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Step 1: Order-2 `W^{2,1}` Cutoff Vanishing -/

lemma contDiff_deriv_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_succ_iff_deriv.mp (hf.of_le (by simp : ((n : WithTop ℕ∞) + 1) ≤ (⊤ : ℕ∞)))).2.2

/-- If `φ ∈ C^∞(ℝ, ℂ)` satisfies `φ 0 = 0`, `deriv φ 0 = 0`, and `‖iteratedDeriv 2 φ t‖ ≤ M`
on `[-1, 1]`, then `‖deriv φ t‖ ≤ M * |t|` and `‖φ t‖ ≤ M * |t|^2` for all `|t| ≤ 1`. -/
lemma norm_le_of_vanish_deriv {φ : ℝ → ℂ} (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h0 : φ 0 = 0) (h1 : deriv φ 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 φ t‖ ≤ M) :
    (∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv φ t‖ ≤ M * |t|) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, ‖φ t‖ ≤ M * |t| ^ 2) := by
  have hconv : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hmem0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hderiv1 : ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv φ t‖ ≤ M * |t| := by
    intro t ht
    have hdiff_d : Differentiable ℝ (deriv φ) :=
      (contDiff_deriv_of_infty hdiff).differentiable (by simp)
    have hbd : ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv (deriv φ) x‖ ≤ M := by
      intro x hx
      have heq : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      exact hbound x hx
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff_d x) hbd hmem0 ht
    simpa [h1, Real.norm_eq_abs] using hmvt
  refine ⟨hderiv1, fun t ht => ?_⟩
  have hconv_t : Convex ℝ (Icc (-|t|) |t|) := convex_Icc (-|t|) |t|
  have h0_t : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
  have ht_t : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  have hsub_t : Icc (-|t|) |t| ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    have hta : |t| ≤ 1 := abs_le.mpr ht
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbd_t : ∀ x ∈ Icc (-|t|) |t|, ‖deriv φ x‖ ≤ M * |t| := by
    intro x hx
    have hx_abs : |x| ≤ |t| := abs_le.mpr hx
    exact (hderiv1 x (hsub_t hx)).trans (mul_le_mul_of_nonneg_left hx_abs hM)
  have hmvt := hconv_t.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hdiff.differentiable (by simp)) x) hbd_t h0_t ht_t
  have heq : M * |t| * |t| = M * |t| ^ 2 := by ring
  simpa [h0, Real.norm_eq_abs, heq] using hmvt

/-- Second derivative product rule for `φ * g` where `φ, g : ℝ → ℂ` are smooth. -/
lemma iteratedDeriv_two_mul {φ g : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) :
    iteratedDeriv 2 (fun t => φ t * g t) x =
      iteratedDeriv 2 φ x * g x + 2 * deriv φ x * deriv g x + φ x * iteratedDeriv 2 g x := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hdφ' : Differentiable ℝ (deriv φ) := (contDiff_deriv_of_infty hφ).differentiable (by simp)
  have hdg' : Differentiable ℝ (deriv g) := (contDiff_deriv_of_infty hg).differentiable (by simp)
  have h1 : deriv (fun t => φ t * g t) = fun t => deriv φ t * g t + φ t * deriv g t := by
    ext t
    exact deriv_mul (hdφ t) (hdg t)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2a : HasDerivAt (fun t => deriv φ t * g t)
      (deriv (deriv φ) x * g x + deriv φ x * deriv g x) x :=
    (hdφ' x).hasDerivAt.mul (hdg x).hasDerivAt
  have h2b : HasDerivAt (fun t => φ t * deriv g t)
      (deriv φ x * deriv g x + φ x * deriv (deriv g) x) x :=
    (hdφ x).hasDerivAt.mul (hdg' x).hasDerivAt
  have h2 : deriv (fun t => deriv φ t * g t + φ t * deriv g t) x =
      deriv (deriv φ) x * g x + deriv φ x * deriv g x +
        (deriv φ x * deriv g x + φ x * deriv (deriv g) x) := (h2a.add h2b).deriv
  rw [h2, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Derivatives of a scaled complexified real function `t ↦ (χ (t / ε) : ℂ)`. -/
lemma deriv_ofReal_comp_div {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ε : ℝ) :
    (∀ x, deriv (fun t : ℝ => (χ (t / ε) : ℂ)) x = ((deriv χ (x / ε) / ε : ℝ) : ℂ)) ∧
    (∀ x, iteratedDeriv 2 (fun t : ℝ => (χ (t / ε) : ℂ)) x =
      ((iteratedDeriv 2 χ (x / ε) / ε ^ 2 : ℝ) : ℂ)) := by
  have hdχ : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdχ' : Differentiable ℝ (deriv χ) := (contDiff_deriv_of_infty hχ).differentiable (by simp)
  have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (χ (t / ε) : ℂ))
      ((deriv χ (x / ε) / ε : ℝ) : ℂ) x := by
    intro x
    have hdiv : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
    have hcomp : HasDerivAt (fun t : ℝ => χ (t / ε)) (deriv χ (x / ε) * (1 / ε)) x :=
      (hdχ (x / ε)).hasDerivAt.comp x hdiv
    have hmul : deriv χ (x / ε) * (1 / ε) = deriv χ (x / ε) / ε := by ring
    rw [hmul] at hcomp
    exact hcomp.ofReal_comp
  refine ⟨fun x => (h1 x).deriv, fun x => ?_⟩
  have hfun : deriv (fun t : ℝ => (χ (t / ε) : ℂ)) = fun t => ((deriv χ (t / ε) / ε : ℝ) : ℂ) :=
    funext (fun t => (h1 t).deriv)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hdiv : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have hcomp0 : HasDerivAt (fun t : ℝ => deriv χ (t / ε)) (deriv (deriv χ) (x / ε) * (1 / ε)) x := by
    have h := HasDerivAt.comp x (hdχ' (x / ε)).hasDerivAt hdiv
    exact h
  have hcomp : HasDerivAt (fun t : ℝ => deriv χ (t / ε) / ε)
      ((deriv (deriv χ) (x / ε) * (1 / ε)) / ε) x := hcomp0.div_const ε
  have heq : (deriv (deriv χ) (x / ε) * (1 / ε)) / ε = iteratedDeriv 2 χ (x / ε) / ε ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; ring
  rw [heq] at hcomp
  exact hcomp.ofReal_comp.deriv

/-- If `Λ` has bounded density and `δ̂_Λ = 0` on `(-η, η) \ {0}`, then `δ̂_Λ φ = 0` for every
`φ ∈ C_c^∞((-η, η))` with `φ 0 = 0` and `deriv φ 0 = 0`. -/
lemma deltaHatEval1D_eq_zero_of_vanish_deriv
    {Λ : Set ℝ} (hBD : BoundedDensity1D Λ) {η : ℝ} (hη : 0 < η)
    (hIso : FourierVanishesOn1D Λ (Ioo (-η) η \ {(0 : ℝ)}))
    {φ : ℝ → ℂ} (hφ : IsSmoothCompactSupportIn (Ioo (-η) η) φ)
    (h0 : φ 0 = 0) (h1 : deriv φ 0 = 0) :
    deltaHatEval1D Λ φ = 0 := by
  rcases hBD with ⟨M, hM⟩
  obtain ⟨χ, hχ_diff, hχ_supp, hχ_tsupp, hχ_range, hχ_one⟩ :=
    exists_smooth_cutoff_origin (show (0 : ℝ) < 1 by norm_num)
  -- Uniform bounds on φ'' on [-1, 1] and on χ', χ'' on [-1, 1]
  have hφ2_cont : Continuous (fun t => ‖iteratedDeriv 2 φ t‖) :=
    (hφ.1.continuous_iteratedDeriv 2 (by simp)).norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ2_cont.continuousOn
  set B₂ : ℝ := max 0 M₂
  have hB₂_nn : 0 ≤ B₂ := le_max_left 0 M₂
  have hφ2_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 φ t‖ ≤ B₂ := fun t ht => by
    have := hM₂ t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_right 0 M₂)
  obtain ⟨hφ1_bd, hφ0_bd⟩ := norm_le_of_vanish_deriv hφ.1 h0 h1 hB₂_nn hφ2_bd
  obtain ⟨K₁_raw, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_diff.continuous_deriv (by simp)).norm.continuousOn
  obtain ⟨K₂_raw, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_diff.continuous_iteratedDeriv 2 (by simp)).norm.continuousOn
  set K₁ : ℝ := max 0 K₁_raw
  set K₂ : ℝ := max 0 K₂_raw
  have hK₁_bd : ∀ u ∈ Icc (-1 : ℝ) 1, |deriv χ u| ≤ K₁ := fun u hu => by
    have := hK₁ u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_right 0 K₁_raw)
  have hK₂_bd : ∀ u ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 χ u| ≤ K₂ := fun u hu => by
    have := hK₂ u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_right 0 K₂_raw)
  -- For every 0 < ε ≤ min (η / 2) 1, bound ‖deltaHatEval1D Λ φ‖ by C_tot * ε
  set S₂ : ℝ := ∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2
  set D_val : ℝ := B₂ * (1 + 2 * K₁ + K₂)
  set C_tot : ℝ := (M : ℝ) * (4 * (2 * (2 * B₂) + (2 / (4 * Real.pi ^ 2)) * (2 * D_val))) * S₂
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ε ≤ min (η / 2) 1 → ‖deltaHatEval1D Λ φ‖ ≤ C_tot * ε := by
    intro ε hε hε_le
    have hε1 : ε ≤ 1 := hε_le.trans (min_le_right _ _)
    have hεη : ε ≤ η / 2 := hε_le.trans (min_le_left _ _)
    let χε : ℝ → ℂ := fun t => (χ (t / ε) : ℂ)
    let ψε : ℝ → ℂ := fun t => φ t * χε t
    let φε : ℝ → ℂ := fun t => φ t - ψε t
    have hχε_diff : ContDiff ℝ (⊤ : ℕ∞) χε :=
      Complex.ofRealCLM.contDiff.comp (hχ_diff.comp (contDiff_id.div_const ε))
    have hχε_zero_out : ∀ t : ℝ, ε ≤ |t| → χε t = 0 := by
      intro t ht
      have hnot : t / ε ∉ Ioo (-1 : ℝ) 1 := by
        intro hmem
        have h1 : |t / ε| < 1 := abs_lt.mpr hmem
        rw [abs_div, abs_of_pos hε, div_lt_one hε] at h1
        linarith
      have hnot_ts : t / ε ∉ tsupport χ := fun h => hnot (hχ_tsupp h)
      have hzero : χ (t / ε) = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
      simp [χε, hzero]
    have hψε_smooth : IsSmoothCompactSupportIn (Ioo (-η) η) ψε := by
      refine ⟨hφ.1.mul hχε_diff, hφ.2.1.mul_right,
        Subset.trans (tsupport_mul_subset_left (f := φ) (g := χε)) hφ.2.2⟩
    have hφε_smooth : IsSmoothCompactSupportIn (Ioo (-η) η \ {(0 : ℝ)}) φε := by
      refine ⟨hφ.1.sub hψε_smooth.1, hφ.2.1.sub hψε_smooth.2.1, ?_⟩
      intro t ht
      have ht_in : t ∈ Ioo (-η) η := by
        have hsub : tsupport φε ⊆ tsupport φ ∪ tsupport ψε := tsupport_sub _ _
        rcases hsub ht with h | h
        · exact hφ.2.2 h
        · exact hψε_smooth.2.2 h
      refine ⟨ht_in, ?_⟩
      intro ht0
      subst ht0
      have hev : φε =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [Ioo_mem_nhds (show -(ε / 2) < (0 : ℝ) by linarith) (show (0 : ℝ) < ε / 2 by linarith)] with t ht
        have htabs : |t / ε| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
          have : |t| < ε / 2 := abs_lt.mpr ht
          linarith
        have h1 := hχ_one (t / ε) htabs
        simp [φε, ψε, χε, h1]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev ht
    have heq_eval : deltaHatEval1D Λ φ = deltaHatEval1D Λ ψε := by
      have hsub := deltaHatEval1D_sub ⟨M, hM⟩ hφ hψε_smooth
      have hzero : deltaHatEval1D Λ φε = 0 := hIso φε hφε_smooth
      have : deltaHatEval1D Λ φ - deltaHatEval1D Λ ψε = 0 := by
        simpa [φε] using hsub.symm.trans hzero
      exact sub_eq_zero.mp this
    rw [heq_eval]
    have hW21 := (BoundedDensity1D.summable_and_norm_deltaHatEval1D_le hM
      hψε_smooth.1 hψε_smooth.2.1).2
    -- Bound ∫ ‖ψε‖ ≤ 2 * B₂ * ε and ∫ ‖ψε''‖ ≤ 2 * D_val * ε
    have hsupp_ψε : ∀ t : ℝ, t ∉ Icc (-ε) ε → ψε t = 0 := by
      intro t ht
      have habs : ε < |t| := by
        by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
      simp [ψε, hχε_zero_out t habs.le]
    have hsupp_ψε2 : ∀ t : ℝ, t ∉ Icc (-ε) ε → iteratedDeriv 2 ψε t = 0 := by
      intro t ht
      have habs : ε < |t| := by
        by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
      have hev : ψε =ᶠ[𝓝 t] 0 := by
        have hopen : IsOpen {s : ℝ | ε < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds habs] with s hs
        simp [ψε, hχε_zero_out s hs.le]
      exact (hev.iteratedDeriv 2).eq_of_nhds.trans (by simp)
    have hint0 : (∫ t : ℝ, ‖ψε t‖) ≤ 2 * B₂ * ε := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-ε) ε)
        (fun t ht => by simp [hsupp_ψε t ht])]
      have hpt : ∀ t ∈ Icc (-ε) ε, ‖ψε t‖ ≤ B₂ := fun t ht => by
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hta : |t| ≤ 1 := abs_le.mpr ht1
        have h1 : ‖φ t‖ ≤ B₂ * |t| ^ 2 := hφ0_bd t ht1
        have h2 : ‖χε t‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_range _).1]
          exact (hχ_range _).2
        calc ‖ψε t‖ = ‖φ t‖ * ‖χε t‖ := norm_mul _ _
          _ ≤ (B₂ * |t| ^ 2) * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ B₂ * 1 ^ 2 * 1 := by
              have hsq1 : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) hta 2
              have := mul_le_mul_of_nonneg_left hsq1 hB₂_nn
              linarith
          _ = B₂ := by ring
      calc (∫ t in Icc (-ε) ε, ‖ψε t‖)
          ≤ ∫ _ in Icc (-ε) ε, B₂ :=
            setIntegral_mono_on (hψε_smooth.1.continuous.norm.integrableOn_Icc)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
        _ = 2 * B₂ * ε := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            simp; ring
    have hint2 : (∫ t : ℝ, ‖iteratedDeriv 2 ψε t‖) ≤ 2 * D_val * ε := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-ε) ε)
        (fun t ht => by simp [hsupp_ψε2 t ht])]
      obtain ⟨hd1, hd2⟩ := deriv_ofReal_comp_div hχ_diff ε
      have hpt : ∀ t ∈ Icc (-ε) ε, ‖iteratedDeriv 2 ψε t‖ ≤ D_val := fun t ht => by
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hte : |t| ≤ ε := abs_le.mpr ht
        have hte1 : t / ε ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hte)
        rw [iteratedDeriv_two_mul hφ.1 hχε_diff t, hd1 t, hd2 t]
        have ha : ‖iteratedDeriv 2 φ t * χε t‖ ≤ B₂ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_range _).1]
          calc ‖iteratedDeriv 2 φ t‖ * χ (t / ε)
              ≤ B₂ * 1 := mul_le_mul (hφ2_bd t ht1) (hχ_range _).2 (hχ_range _).1 hB₂_nn
            _ = B₂ := mul_one _
        have hb : ‖2 * deriv φ t * ((deriv χ (t / ε) / ε : ℝ) : ℂ)‖ ≤ 2 * B₂ * K₁ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε]
          have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [hnorm2]
          have h1 := hφ1_bd t ht1
          have h2 := hK₁_bd (t / ε) hte1
          have hmul1 : 2 * ‖deriv φ t‖ ≤ 2 * (B₂ * ε) := by nlinarith
          have hmul2 : |deriv χ (t / ε)| / ε ≤ K₁ / ε := div_le_div_of_nonneg_right h2 hε.le
          calc 2 * ‖deriv φ t‖ * (|deriv χ (t / ε)| / ε)
              ≤ (2 * (B₂ * ε)) * (K₁ / ε) :=
                mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
            _ = 2 * B₂ * K₁ := by field_simp [hε.ne']
        have hc : ‖φ t * ((iteratedDeriv 2 χ (t / ε) / ε ^ 2 : ℝ) : ℂ)‖ ≤ B₂ * K₂ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hε 2)]
          have h1 : ‖φ t‖ ≤ B₂ * ε ^ 2 :=
            (hφ0_bd t ht1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hte 2) hB₂_nn)
          have h2 : |iteratedDeriv 2 χ (t / ε)| / ε ^ 2 ≤ K₂ / ε ^ 2 :=
            div_le_div_of_nonneg_right (hK₂_bd (t / ε) hte1) (by positivity)
          calc ‖φ t‖ * (|iteratedDeriv 2 χ (t / ε)| / ε ^ 2)
              ≤ (B₂ * ε ^ 2) * (K₂ / ε ^ 2) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = B₂ * K₂ := by field_simp [hε.ne']
        calc ‖iteratedDeriv 2 φ t * χε t + 2 * deriv φ t * ((deriv χ (t / ε) / ε : ℝ) : ℂ) +
              φ t * ((iteratedDeriv 2 χ (t / ε) / ε ^ 2 : ℝ) : ℂ)‖
            ≤ ‖iteratedDeriv 2 φ t * χε t + 2 * deriv φ t * ((deriv χ (t / ε) / ε : ℝ) : ℂ)‖ +
              ‖φ t * ((iteratedDeriv 2 χ (t / ε) / ε ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖iteratedDeriv 2 φ t * χε t‖ + ‖2 * deriv φ t * ((deriv χ (t / ε) / ε : ℝ) : ℂ)‖ +
              ‖φ t * ((iteratedDeriv 2 χ (t / ε) / ε ^ 2 : ℝ) : ℂ)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ B₂ + 2 * B₂ * K₁ + B₂ * K₂ := by linarith
          _ = D_val := by dsimp [D_val]; ring
      calc (∫ t in Icc (-ε) ε, ‖iteratedDeriv 2 ψε t‖)
          ≤ ∫ _ in Icc (-ε) ε, D_val :=
            setIntegral_mono_on
              ((hψε_smooth.1.continuous_iteratedDeriv 2 (by simp)).norm.integrableOn_Icc)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
        _ = 2 * D_val * ε := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            simp; ring
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg (fun _ => by positivity)
    calc ‖deltaHatEval1D Λ ψε‖
        ≤ (M : ℝ) * (4 * (2 * (∫ t : ℝ, ‖ψε t‖) +
            (2 / (4 * Real.pi ^ 2)) * (∫ t : ℝ, ‖iteratedDeriv 2 ψε t‖))) * S₂ := hW21
      _ ≤ (M : ℝ) * (4 * (2 * (2 * B₂ * ε) +
            (2 / (4 * Real.pi ^ 2)) * (2 * D_val * ε))) * S₂ := by
          apply mul_le_mul_of_nonneg_right _ hS₂_nn
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
          have hpi : 0 ≤ 2 / (4 * Real.pi ^ 2) := by positivity
          nlinarith
      _ = C_tot * ε := by dsimp [C_tot]; ring
  have hzero_norm : ‖deltaHatEval1D Λ φ‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖deltaHatEval1D Λ φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hC_nn : 0 ≤ C_tot := by
      have hS₂_nn : 0 ≤ S₂ := tsum_nonneg (fun _ => by positivity)
      have hK₁_nn : 0 ≤ K₁ := le_max_left 0 _
      have hK₂_nn : 0 ≤ K₂ := le_max_left 0 _
      dsimp [C_tot, D_val]; positivity
    set ε : ℝ := min (min (η / 2) 1) (‖deltaHatEval1D Λ φ‖ / (2 * (C_tot + 1)))
    have hε_pos : 0 < ε := by positivity
    have h1 := hnorm_le ε hε_pos (min_le_left _ _)
    have h2 : ε ≤ ‖deltaHatEval1D Λ φ‖ / (2 * (C_tot + 1)) := min_le_right _ _
    have h3 : C_tot * ε ≤ C_tot * (‖deltaHatEval1D Λ φ‖ / (2 * (C_tot + 1))) :=
      mul_le_mul_of_nonneg_left h2 hC_nn
    have h4 : C_tot * (‖deltaHatEval1D Λ φ‖ / (2 * (C_tot + 1))) < ‖deltaHatEval1D Λ φ‖ := by
      have hden : 0 < 2 * (C_tot + 1) := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  exact norm_eq_zero.mp hzero_norm

/-! ### Step 2: Scaling Argument Kills `c₁` -/

/-- Scaling bound on `∑' y : Λ, ‖𝓕 ρ (y / r)‖ / r` uniformly in `r ≥ 1`. -/
lemma norm_deltaHatEval1D_dilation_le {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {ρ : ℝ → ℂ} (hdiff : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : HasCompactSupport ρ) :
    ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → ‖deltaHatEval1D Λ (fun ξ => ρ (r * ξ))‖ ≤ B := by
  set C : ℝ := 2 * (∫ ξ : ℝ, ‖ρ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 ρ ξ‖)
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ ∫ ξ : ℝ, ‖ρ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
    have h2 : 0 ≤ ∫ ξ : ℝ, ‖iteratedDeriv 2 ρ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
    dsimp [C]; positivity
  set S₂ : ℝ := ∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2
  refine ⟨2 * (M : ℝ) * (4 * C) * S₂, fun r hr => ?_⟩
  have hrpos : 0 < r := by linarith
  -- Fourier transform of ξ ↦ ρ (r * ξ) at y is (1 / r) * 𝓕 ρ (y / r)
  have hF_dil : ∀ y : ℝ, 𝓕 (fun ξ => ρ (r * ξ)) y = ((1 / r : ℝ) : ℂ) * 𝓕 ρ (y / r) := by
    intro y
    rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
    have hsub := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((y / r : ℝ) : ℂ)) * ρ u) r
    have heq1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * ρ (r * ξ)) =
        (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((r * ξ : ℝ) : ℂ) * ((y / r : ℝ) : ℂ)) * ρ (r * ξ)) := by
      ext ξ; congr 2; push_cast; field_simp [hrpos.ne']
    rw [heq1, hsub, abs_of_pos (inv_pos.mpr hrpos)]
    simp [Complex.real_smul]
  -- Bound ∑' y : Λ, (1 / r) * ‖𝓕 ρ (y / r)‖ via fibers j = floor (y / r)
  let f : Λ → ℤ := fun y => Int.floor ((y : ℝ) / r)
  have hfiber_fin : ∀ j : ℤ, Finite {y : Λ // f y = j} := by
    intro j
    have hfin := BoundedDensity1D.finite_Ico hM ((j : ℝ) * r) (((j : ℝ) + 1) * r)
    let emb : {y : Λ // f y = j} → (Λ ∩ Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r) : Set ℝ) :=
      fun ⟨y, hy⟩ => ⟨y.1, y.2, by
        have h1 : (j : ℝ) ≤ (y : ℝ) / r := hy ▸ Int.floor_le ((y : ℝ) / r)
        have h2 : (y : ℝ) / r < (j : ℝ) + 1 := hy ▸ Int.lt_floor_add_one ((y : ℝ) / r)
        exact ⟨(le_div_iff₀ hrpos).mp h1, (div_lt_iff₀ hrpos).mp h2⟩⟩
    have hinj : Function.Injective emb := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun p : (Λ ∩ Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r) : Set ℝ) => (p : ℝ)) hab))
    have : Finite (Λ ∩ Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r) : Set ℝ) := hfin.to_subtype
    exact Finite.of_injective emb hinj
  have hfiber_sum : ∀ j : ℤ,
      (∑' y : {z : Λ // f z = j}, (1 / r) * ‖𝓕 ρ ((y.1 : ℝ) / r)‖) ≤
        2 * (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
    intro j
    let : Fintype {z : Λ // f z = j} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hpt : ∀ y : {z : Λ // f z = j},
        (1 / r) * ‖𝓕 ρ ((y.1 : ℝ) / r)‖ ≤ (1 / r) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) := by
      intro y
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hge := one_add_abs_ge_half_of_floor (x := 0) (y := (y.1 : ℝ) / r) (by simpa using y.2)
      simp only [zero_sub, abs_neg] at hge
      have hpos : 0 < (1 + |(j : ℝ)|) / 2 := by positivity
      have hsq : ((1 + |(j : ℝ)|) / 2) ^ 2 ≤ (1 + |(y.1 : ℝ) / r|) ^ 2 :=
        pow_le_pow_left₀ hpos.le hge 2
      calc ‖𝓕 ρ ((y.1 : ℝ) / r)‖
          ≤ C / (1 + |(y.1 : ℝ) / r|) ^ 2 := norm_fourierIntegral_le_inv_sq hdiff hsupp _
        _ ≤ C / ((1 + |(j : ℝ)|) / 2) ^ 2 :=
            div_le_div_of_nonneg_left hC (pow_pos hpos 2) hsq
        _ = (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
            have hne : (1 + |(j : ℝ)|) ≠ 0 := by positivity
            field_simp [hne]; ring
    have hcard : (Fintype.card {z : Λ // f z = j} : ℝ) ≤ (M : ℝ) * (r + 1) := by
      have hfin := BoundedDensity1D.finite_Ico hM ((j : ℝ) * r) ((j : ℝ) * r + r)
      let emb : {z : Λ // f z = j} → (Λ ∩ Ico ((j : ℝ) * r) ((j : ℝ) * r + r) : Set ℝ) :=
        fun ⟨y, hy⟩ => ⟨y.1, y.2, by
          have h1 : (j : ℝ) ≤ (y : ℝ) / r := hy ▸ Int.floor_le ((y : ℝ) / r)
          have h2 : (y : ℝ) / r < (j : ℝ) + 1 := hy ▸ Int.lt_floor_add_one ((y : ℝ) / r)
          exact ⟨(le_div_iff₀ hrpos).mp h1, by linarith [(div_lt_iff₀ hrpos).mp h2]⟩⟩
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun p : (Λ ∩ Ico ((j : ℝ) * r) ((j : ℝ) * r + r) : Set ℝ) => (p : ℝ)) hab))
      let : Fintype (Λ ∩ Ico ((j : ℝ) * r) ((j : ℝ) * r + r) : Set ℝ) := hfin.fintype
      have hnat : Fintype.card {z : Λ // f z = j} ≤ (Λ ∩ Ico ((j : ℝ) * r) ((j : ℝ) * r + r)).ncard := by
        calc Fintype.card {z : Λ // f z = j}
            ≤ Fintype.card (Λ ∩ Ico ((j : ℝ) * r) ((j : ℝ) * r + r) : Set ℝ) :=
              Fintype.card_le_of_injective emb hinj
          _ = _ := by
              rw [Set.ncard_eq_toFinset_card _ hfin]
              exact (Set.Finite.card_toFinset _).symm
      exact (Nat.cast_le.mpr hnat).trans (BoundedDensity1D.ncard_Ico_le_real hM ((j : ℝ) * r) r hrpos.le)
    have hr1 : (r + 1) / r ≤ 2 := by rw [div_le_iff₀ hrpos]; linarith
    calc ∑ y : {z : Λ // f z = j}, (1 / r) * ‖𝓕 ρ ((y.1 : ℝ) / r)‖
        ≤ ∑ _y : {z : Λ // f z = j}, (1 / r) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) :=
          Finset.sum_le_sum (fun y _ => hpt y)
      _ = (Fintype.card {z : Λ // f z = j} : ℝ) * ((1 / r) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2))) := by simp
      _ ≤ ((M : ℝ) * (r + 1)) * ((1 / r) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((r + 1) / r) * ((M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) := by ring
      _ ≤ 2 * ((M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) :=
          mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = 2 * (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by ring
  have hsum_j : Summable (fun j : ℤ => ∑' y : {z : Λ // f z = j}, (1 / r) * ‖𝓕 ρ ((y.1 : ℝ) / r)‖) := by
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun _ => by positivity)) hfiber_sum ?_
    exact summable_inv_one_add_abs_int_sq.mul_left (2 * (M : ℝ) * (4 * C))
  have hsum_sigma : Summable (fun p : (j : ℤ) × {z : Λ // f z = j} => (1 / r) * ‖𝓕 ρ ((p.2.1 : ℝ) / r)‖) := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨?_, hsum_j⟩
    intro j; have := hfiber_fin j; exact Summable.of_finite
  have hsum_Λ : Summable (fun y : Λ => (1 / r) * ‖𝓕 ρ ((y : ℝ) / r)‖) :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mp hsum_sigma
  have hnorm_eq : (fun y : Λ => ‖𝓕 (fun ξ => ρ (r * ξ)) (y : ℝ)‖) =
      (fun y : Λ => (1 / r) * ‖𝓕 ρ ((y : ℝ) / r)‖) := by
    ext y
    rw [hF_dil y.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖deltaHatEval1D Λ (fun ξ => ρ (r * ξ))‖
      ≤ ∑' y : Λ, ‖𝓕 (fun ξ => ρ (r * ξ)) (y : ℝ)‖ :=
        norm_tsum_le_tsum_norm (by rwa [hnorm_eq])
    _ = ∑' y : Λ, (1 / r) * ‖𝓕 ρ ((y : ℝ) / r)‖ := by rw [hnorm_eq]
    _ = ∑' j : ℤ, ∑' y : {z : Λ // f z = j}, (1 / r) * ‖𝓕 ρ ((y.1 : ℝ) / r)‖ := by
        rw [← (Equiv.sigmaFiberEquiv f).tsum_eq]
        have heq_s : (fun c : (j : ℤ) × {z : Λ // f z = j} => (1 / r) * ‖𝓕 ρ (((Equiv.sigmaFiberEquiv f c : Λ) : ℝ) / r)‖) =
            fun p : (j : ℤ) × {z : Λ // f z = j} => (1 / r) * ‖𝓕 ρ ((p.2.1 : ℝ) / r)‖ := rfl
        rw [heq_s]
        exact hsum_sigma.tsum_sigma' (fun j => by have := hfiber_fin j; exact Summable.of_finite)
    _ ≤ ∑' j : ℤ, 2 * (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) :=
        hsum_j.tsum_le_tsum hfiber_sum (summable_inv_one_add_abs_int_sq.mul_left _)
    _ = 2 * (M : ℝ) * (4 * C) * S₂ := tsum_mul_left

/-- Isolated origin support forces `deltaHatEval1D Λ φ = c₀_C * φ 0` on `(-η, η)`. -/
lemma exists_dirac_complex_of_isolated_origin
    {Λ : Set ℝ} (hBD : BoundedDensity1D Λ) {η : ℝ} (hη : 0 < η)
    (hIso : FourierVanishesOn1D Λ (Ioo (-η) η \ {(0 : ℝ)})) :
    ∃ c₀ : ℂ, ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn (Ioo (-η) η) φ →
      deltaHatEval1D Λ φ = c₀ * φ 0 := by
  rcases hBD with ⟨M, hM⟩
  obtain ⟨χ, hχ_diff, hχ_supp, hχ_tsupp, _, hχ_one⟩ := exists_smooth_cutoff_origin hη
  let ρ₀ : ℝ → ℂ := fun ξ => (χ ξ : ℂ)
  let ρ₁ : ℝ → ℂ := fun ξ => (ξ : ℂ) * (χ ξ : ℂ)
  have hρ₀ : IsSmoothCompactSupportIn (Ioo (-η) η) ρ₀ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hχ_diff, ?_, ?_⟩
    · exact hχ_supp.comp_left Complex.ofReal_zero
    · exact Subset.trans (tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero χ) hχ_tsupp
  have hρ₁ : IsSmoothCompactSupportIn (Ioo (-η) η) ρ₁ := by
    refine ⟨Complex.ofRealCLM.contDiff.mul hρ₀.1, hρ₀.2.1.mul_left,
      Subset.trans (tsupport_mul_subset_right (f := fun ξ : ℝ => (ξ : ℂ)) (g := ρ₀)) hρ₀.2.2⟩
  have hρ₀_ev : ρ₀ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℂ) := by
    filter_upwards [Ioo_mem_nhds (show -(η / 2) < (0 : ℝ) by linarith) (show (0 : ℝ) < η / 2 by linarith)] with t ht
    have h1 := hχ_one t (abs_lt.mpr ht).le
    simp [ρ₀, h1]
  have hρ₁_ev : ρ₁ =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => (t : ℂ) := by
    filter_upwards [hρ₀_ev] with t ht
    simp [ρ₁, show (χ t : ℂ) = 1 from ht]
  have hρ₀_0 : ρ₀ 0 = 1 := hρ₀_ev.eq_of_nhds
  have hρ₀_d0 : deriv ρ₀ 0 = 0 := hρ₀_ev.deriv_eq.trans (by simp)
  have hρ₁_0 : ρ₁ 0 = 0 := by simp [ρ₁]
  have hρ₁_d0 : deriv ρ₁ 0 = 1 := by
    rw [hρ₁_ev.deriv_eq]
    exact Complex.ofRealCLM.hasDerivAt.deriv
  set c₀ : ℂ := deltaHatEval1D Λ ρ₀
  set c₁ : ℂ := deltaHatEval1D Λ ρ₁
  have hrep : ∀ φ : ℝ → ℂ, IsSmoothCompactSupportIn (Ioo (-η) η) φ →
      deltaHatEval1D Λ φ = c₀ * φ 0 + c₁ * deriv φ 0 := by
    intro φ hφ
    let g : ℝ → ℂ := fun ξ => φ ξ - (φ 0 * ρ₀ ξ + deriv φ 0 * ρ₁ ξ)
    have hlin : IsSmoothCompactSupportIn (Ioo (-η) η) (fun ξ => φ 0 * ρ₀ ξ + deriv φ 0 * ρ₁ ξ) := by
      have ha : IsSmoothCompactSupportIn (Ioo (-η) η) (fun ξ => φ 0 * ρ₀ ξ) :=
        ⟨contDiff_const.mul hρ₀.1, hρ₀.2.1.mul_left,
          Subset.trans (tsupport_mul_subset_right (f := fun _ => φ 0) (g := ρ₀)) hρ₀.2.2⟩
      have hb : IsSmoothCompactSupportIn (Ioo (-η) η) (fun ξ => deriv φ 0 * ρ₁ ξ) :=
        ⟨contDiff_const.mul hρ₁.1, hρ₁.2.1.mul_left,
          Subset.trans (tsupport_mul_subset_right (f := fun _ => deriv φ 0) (g := ρ₁)) hρ₁.2.2⟩
      exact ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
        Subset.trans (tsupport_add _ _) (union_subset ha.2.2 hb.2.2)⟩
    have hg : IsSmoothCompactSupportIn (Ioo (-η) η) g :=
      ⟨hφ.1.sub hlin.1, hφ.2.1.sub hlin.2.1,
        Subset.trans (tsupport_sub _ _) (union_subset hφ.2.2 hlin.2.2)⟩
    have hg0 : g 0 = 0 := by simp [g, hρ₀_0, hρ₁_0]
    have hg1 : deriv g 0 = 0 := by
      have hd1 : HasDerivAt φ (deriv φ 0) 0 := (hφ.1.differentiable (by simp) 0).hasDerivAt
      have hd2 : HasDerivAt (fun ξ => φ 0 * ρ₀ ξ) (φ 0 * deriv ρ₀ 0) 0 :=
        ((hρ₀.1.differentiable (by simp) 0).hasDerivAt).const_mul (φ 0)
      have hd3 : HasDerivAt (fun ξ => deriv φ 0 * ρ₁ ξ) (deriv φ 0 * deriv ρ₁ 0) 0 :=
        ((hρ₁.1.differentiable (by simp) 0).hasDerivAt).const_mul (deriv φ 0)
      have hdg : HasDerivAt g (deriv φ 0 - (φ 0 * deriv ρ₀ 0 + deriv φ 0 * deriv ρ₁ 0)) 0 :=
        hd1.sub (hd2.add hd3)
      rw [hdg.deriv, hρ₀_d0, hρ₁_d0]
      ring
    have hzero := deltaHatEval1D_eq_zero_of_vanish_deriv ⟨M, hM⟩ hη hIso hg hg0 hg1
    have hsub := deltaHatEval1D_sub ⟨M, hM⟩ hφ hlin
    have ha : IsSmoothCompactSupportIn (Ioo (-η) η) (fun ξ => φ 0 * ρ₀ ξ) :=
      ⟨contDiff_const.mul hρ₀.1, hρ₀.2.1.mul_left,
        Subset.trans (tsupport_mul_subset_right (f := fun _ => φ 0) (g := ρ₀)) hρ₀.2.2⟩
    have hb : IsSmoothCompactSupportIn (Ioo (-η) η) (fun ξ => deriv φ 0 * ρ₁ ξ) :=
      ⟨contDiff_const.mul hρ₁.1, hρ₁.2.1.mul_left,
        Subset.trans (tsupport_mul_subset_right (f := fun _ => deriv φ 0) (g := ρ₁)) hρ₁.2.2⟩
    have hadd := deltaHatEval1D_add ⟨M, hM⟩ ha hb
    rw [deltaHatEval1D_smul, deltaHatEval1D_smul] at hadd
    have h0' : deltaHatEval1D Λ φ - (φ 0 * c₀ + deriv φ 0 * c₁) = 0 := by
      rw [← hadd, ← hsub]; exact hzero
    linear_combination h0'
  -- Kill c₁ via dilation r → ∞
  obtain ⟨B, hB⟩ := norm_deltaHatEval1D_dilation_le hM hρ₁.1 hρ₁.2.1
  have hc₁ : c₁ = 0 := by
    by_contra hne
    have hc1_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hne
    set r : ℝ := max 1 ((|B| + 1) / ‖c₁‖)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hrpos : 0 < r := by linarith
    let ρr : ℝ → ℂ := fun ξ => ρ₁ (r * ξ)
    have hρr : IsSmoothCompactSupportIn (Ioo (-η) η) ρr := by
      refine ⟨hρ₁.1.comp (contDiff_const.mul contDiff_id), ?_, ?_⟩
      · exact hρ₁.2.1.comp_homeomorph (Homeomorph.mulLeft₀ r hrpos.ne')
      · intro ξ hξ
        have hmul_mem : r * ξ ∈ tsupport ρ₁ := by
          have := tsupport_comp_subset_preimage ρ₁ (continuous_const.mul continuous_id) hξ
          exact this
        have hmem := hρ₁.2.2 hmul_mem
        have habs : |r * ξ| < η := abs_lt.mpr hmem
        rw [abs_mul, abs_of_pos hrpos] at habs
        have hξ_lt : |ξ| < η := by nlinarith [abs_nonneg ξ]
        exact abs_lt.mp hξ_lt
    have hρr0 : ρr 0 = 0 := by simp [ρr, hρ₁_0]
    have hρrd0 : deriv ρr 0 = (r : ℂ) := by
      have h1 : HasDerivAt (fun ξ : ℝ => r * ξ) r 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
      have h2 : HasDerivAt ρ₁ 1 (r * 0) := by
        rw [mul_zero, ← hρ₁_d0]; exact (hρ₁.1.differentiable (by simp) 0).hasDerivAt
      have h3 : HasDerivAt ρr (r • (1 : ℂ)) 0 := HasDerivAt.scomp (0 : ℝ) h2 h1
      rw [h3.deriv, Complex.real_smul, mul_one]
    have heval := hrep ρr hρr
    rw [hρr0, mul_zero, zero_add, hρrd0] at heval
    have hle := hB r hr1
    rw [heval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos] at hle
    have hr_ge : (|B| + 1) / ‖c₁‖ ≤ r := le_max_right _ _
    have hmul : |B| + 1 ≤ ‖c₁‖ * r := by
      have := (div_le_iff₀ hc1_pos).mp hr_ge; linarith
    linarith [le_abs_self B]
  refine ⟨c₀, fun φ hφ => ?_⟩
  rw [hrep φ hφ, hc₁, zero_mul, add_zero]

/-! ### Step 3: Nonnegative Schwartz Tile `θ = 𝓕 (h * h)` and `O(1)` Discrepancy -/

/-- Helper for Lemma 3.1: given a nonnegative Schwartz function `θS` with `∫ θS = 1`
tiling `Λ` at level `c₀`, `Λ` has `O(1)` discrepancy and uniform density `c₀`. -/
lemma lem_3_1_discrepancy_of_nonneg_schwartz_tile
    {Λ : Set ℝ} {M : ℕ} (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (θS : 𝓢(ℝ, ℂ)) (c₀ : ℝ)
    (hθS_nonneg : ∀ x : ℝ, (θS x).im = 0 ∧ 0 ≤ (θS x).re)
    (hθS_int : (∫ t : ℝ, θS t) = 1)
    (htiling_C : ∀ u : ℝ, (∑' y : Λ, θS (u - (y : ℝ))) = (c₀ : ℂ)) :
    HasUniformDensity1D Λ c₀ ∧
    ∃ B : ℝ, ∀ x R : ℝ, 0 < R → |((Λ ∩ Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B := by
  let θR : ℝ → ℝ := fun t => (θS t).re
  have hθR_nn : ∀ t, 0 ≤ θR t := fun t => (hθS_nonneg t).2
  have hθR_int : Integrable θR := Complex.reCLM.integrable_comp θS.integrable
  have hθR_int_one : (∫ t : ℝ, θR t) = 1 := by
    have h1 : (∫ t : ℝ, θS t).re = ∫ t : ℝ, θR t := (integral_re θS.integrable).symm
    rw [← h1, hθS_int]; simp
  obtain ⟨C₀', hC₀'⟩ := θS.decay' 0 0
  obtain ⟨C₄', hC₄'⟩ := θS.decay' 4 0
  set C₄ : ℝ := 16 * (max 0 C₀' + max 0 C₄')
  have hC₄_nn : 0 ≤ C₄ := by dsimp [C₄]; positivity
  have hθR_dec4 : ∀ t : ℝ, θR t ≤ C₄ / (1 + |t|) ^ 4 := by
    intro t
    have h0 : ‖θS t‖ ≤ max 0 C₀' := (show ‖θS.toFun t‖ ≤ C₀' by simpa using hC₀' t).trans (le_max_right 0 C₀')
    have h4 : |t| ^ 4 * ‖θS t‖ ≤ max 0 C₄' :=
      (show |t| ^ 4 * ‖θS.toFun t‖ ≤ C₄' by simpa [Real.norm_eq_abs] using hC₄' t).trans (le_max_right 0 C₄')
    have hpow : (1 + |t|) ^ 4 ≤ 16 * (1 + |t| ^ 4) := by
      have ht : 0 ≤ |t| := abs_nonneg t
      have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + |t| ^ 2) := by nlinarith [sq_nonneg (|t| - 1)]
      have hsq2 : (1 + |t| ^ 2) ^ 2 ≤ 2 * (1 + |t| ^ 4) := by nlinarith [sq_nonneg (|t| ^ 2 - 1)]
      have h4' : (1 + |t|) ^ 4 = ((1 + |t|) ^ 2) ^ 2 := by ring
      rw [h4']
      calc ((1 + |t|) ^ 2) ^ 2 ≤ (2 * (1 + |t| ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsq 2
        _ = 4 * (1 + |t| ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (1 + |t| ^ 4)) := by linarith
        _ ≤ 16 * (1 + |t| ^ 4) := by linarith [pow_nonneg ht 4]
    have hle_norm : θR t ≤ ‖θS t‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hprod : (1 + |t|) ^ 4 * θR t ≤ C₄ :=
      calc (1 + |t|) ^ 4 * θR t
          ≤ (1 + |t|) ^ 4 * ‖θS t‖ := mul_le_mul_of_nonneg_left hle_norm (by positivity)
        _ ≤ 16 * (1 + |t| ^ 4) * ‖θS t‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = 16 * (‖θS t‖ + |t| ^ 4 * ‖θS t‖) := by ring
        _ ≤ C₄ := by dsimp [C₄]; linarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hint_inv_sq : Integrable (fun t : ℝ => (1 : ℝ) / (1 + |t|) ^ 2) := by
    have hdom : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    refine Integrable.mono' (hdom.const_mul 2) ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).div
        (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_abs).pow 2)
        (fun u => ne_of_gt (pow_pos (show 0 < 1 + |u| by linarith [abs_nonneg u]) 2))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        have : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [abs_nonneg t]
      have h1 : (1 : ℝ) / (1 + |t|) ^ 2 ≤ (1 : ℝ) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      have h2 : (1 : ℝ) / (1 + t ^ 2) = (1 + t ^ 2)⁻¹ := one_div _
      linarith [show 0 ≤ (1 + t ^ 2)⁻¹ by positivity]
  set K_tail : ℝ := C₄ * (∫ t : ℝ, (1 : ℝ) / (1 + |t|) ^ 2)
  have hK_tail_nn : 0 ≤ K_tail := mul_nonneg hC₄_nn (integral_nonneg (fun _ => by positivity))
  have htail_int_bound : ∀ {S : Set ℝ} {a : ℝ}, MeasurableSet S → 0 ≤ a →
      (∀ t ∈ S, a ≤ |t|) → (∫ t in S, θR t) ≤ K_tail / (1 + a) ^ 2 := by
    intro S a hSm ha hSa
    have hpt : ∀ t ∈ S, θR t ≤ (C₄ / (1 + a) ^ 2) * ((1 : ℝ) / (1 + |t|) ^ 2) := by
      intro t ht
      have ha_le : (1 + a) ^ 2 ≤ (1 + |t|) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hSa t ht]) 2
      have h4eq : (1 + |t|) ^ 4 = (1 + |t|) ^ 2 * (1 + |t|) ^ 2 := by ring
      calc θR t ≤ C₄ / (1 + |t|) ^ 4 := hθR_dec4 t
        _ = (C₄ / (1 + |t|) ^ 2) * ((1 : ℝ) / (1 + |t|) ^ 2) := by rw [h4eq]; field_simp
        _ ≤ (C₄ / (1 + a) ^ 2) * ((1 : ℝ) / (1 + |t|) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_left hC₄_nn (by positivity) ha_le
    calc (∫ t in S, θR t)
        ≤ ∫ t in S, (C₄ / (1 + a) ^ 2) * ((1 : ℝ) / (1 + |t|) ^ 2) :=
          setIntegral_mono_on hθR_int.integrableOn (hint_inv_sq.const_mul _).integrableOn hSm hpt
      _ ≤ ∫ t : ℝ, (C₄ / (1 + a) ^ 2) * ((1 : ℝ) / (1 + |t|) ^ 2) :=
          setIntegral_le_integral (hint_inv_sq.const_mul _) (Eventually.of_forall fun _ => by positivity)
      _ = K_tail / (1 + a) ^ 2 := by rw [integral_const_mul]; dsimp [K_tail]; ring
  set S₂ : ℝ := ∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2
  set B_disc : ℝ := 2 * ((M : ℝ) * (4 * K_tail) * S₂)
  have hdisc : ∀ x R : ℝ, 0 < R → |((Λ ∩ Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B_disc := by
    intro x R hR
    have : Countable Λ := (BoundedDensity1D.countable ⟨M, hM⟩).to_subtype
    have htonelli : (∑' y : Λ, ∫⁻ u in Ico x (x + R), ‖θR (u - (y : ℝ))‖ₑ) ≠ ⊤ := by
      have hle := tsum_lintegral_Ico_sub_le hM hθR_int.aestronglyMeasurable.enorm x R hR.le
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hθR_int.2.ne) hle
    have hFub := integral_tsum (fun y : Λ => (hθR_int.comp_sub_right (y : ℝ)).aestronglyMeasurable.restrict) htonelli
    have hLHS : (∫ u in Ico x (x + R), ∑' y : Λ, θR (u - (y : ℝ))) = c₀ * R := by
      have hpt_sum : ∀ u : ℝ, (∑' y : Λ, θR (u - (y : ℝ))) = c₀ := by
        intro u
        have hsu : Summable (fun y : Λ => θS (u - (y : ℝ))) := by
          obtain ⟨C, hC, hdec⟩ := schwartz_decay_cube θS
          have hdec2 : ∀ t : ℝ, ‖θS t‖ ≤ C / (1 + |t|) ^ 2 := fun t => by
            have : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by nlinarith [abs_nonneg t]
            exact (hdec t).trans (div_le_div_of_nonneg_left hC (by positivity) this)
          exact (BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM (fun _ => norm_nonneg _) hC hdec2 u).1.of_norm
        have hre := Complex.re_tsum hsu
        rw [htiling_C u] at hre
        simpa [θR] using hre.symm
      simp_rw [hpt_sum]
      rw [setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith : 0 ≤ x + R - x)]
      simp [mul_comm]
    have hshift : ∀ y : Λ, (∫ u in Ico x (x + R), θR (u - (y : ℝ))) =
        ∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t := by
      intro y
      have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun t => (Ico (x - (y : ℝ)) (x + R - (y : ℝ))).indicator θR t) (y : ℝ)
      rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico, ← h1]
      congr 1; ext u
      by_cases hu : u ∈ Ico x (x + R)
      · have hu' : u - (y : ℝ) ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : u - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    have hcR_eq : c₀ * R = ∑' y : Λ, ∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t := by
      rw [← hLHS, hFub]; congr 1; ext y; exact hshift y
    have hsum_x := BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
      (g := fun t => K_tail / (1 + |t|) ^ 2) (fun _ => by positivity) hK_tail_nn (fun _ => le_rfl) x
    have hsum_xR := BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
      (g := fun t => K_tail / (1 + |t|) ^ 2) (fun _ => by positivity) hK_tail_nn (fun _ => le_rfl) (x + R)
    set InI : Set Λ := {y : Λ | (y : ℝ) ∈ Ico x (x + R)}
    have hInI_fin : InI.Finite :=
      ((BoundedDensity1D.finite_Ico hM x (x + R)).preimage Subtype.val_injective.injOn).subset
        (fun y hy => ⟨y.2, hy⟩)
    have hInI_card : (hInI_fin.toFinset.card : ℝ) = ((Λ ∩ Ico x (x + R)).ncard : ℝ) := by
      have : hInI_fin.toFinset.card = (Λ ∩ Ico x (x + R)).ncard := by
        rw [← Set.ncard_eq_toFinset_card InI hInI_fin,
            ← Set.ncard_image_of_injective InI Subtype.val_injective]
        congr 1; ext z
        exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun ⟨hz1, hz2⟩ => ⟨⟨z, hz1⟩, hz2, rfl⟩⟩
      exact_mod_cast this
    let diffTerm : Λ → ℝ := fun y =>
      InI.indicator (fun _ => (1 : ℝ)) y - ∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t
    have hdiff_bound : ∀ y : Λ, |diffTerm y| ≤
        K_tail / (1 + |x - (y : ℝ)|) ^ 2 + K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2 := by
      intro y
      by_cases hy : y ∈ InI
      · have hy' : x ≤ (y : ℝ) ∧ (y : ℝ) < x + R := hy
        have h1 : diffTerm y = ∫ t in (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ, θR t := by
          dsimp [diffTerm]
          rw [Set.indicator_of_mem hy, ← hθR_int_one]
          have hadd := integral_add_compl (s := Ico (x - (y : ℝ)) (x + R - (y : ℝ))) measurableSet_Ico hθR_int
          linarith
        rw [h1, abs_of_nonneg (setIntegral_nonneg measurableSet_Ico.compl (fun t _ => hθR_nn t))]
        have hcompl_eq : (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ =
            Iio (x - (y : ℝ)) ∪ Ici (x + R - (y : ℝ)) := by
          ext t
          simp only [mem_compl_iff, mem_Ico, mem_union, mem_Iio, mem_Ici, not_and_or, not_le, not_lt]
        have hdisj : Disjoint (Iio (x - (y : ℝ))) (Ici (x + R - (y : ℝ))) := by
          rw [Set.disjoint_iff]; intro t ⟨h1, h2⟩
          have h1' : t < x - (y : ℝ) := h1
          have h2' : x + R - (y : ℝ) ≤ t := h2
          linarith only [h1', h2', hR]
        rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ici hθR_int.integrableOn hθR_int.integrableOn]
        have hb1 : (∫ t in Iio (x - (y : ℝ)), θR t) ≤ K_tail / (1 + |x - (y : ℝ)|) ^ 2 :=
          htail_int_bound measurableSet_Iio (abs_nonneg _) (fun t ht => by
            have hle : t < x - (y : ℝ) := ht
            have hneg : x - (y : ℝ) ≤ 0 := by linarith only [hy'.1]
            rw [abs_of_nonpos hneg, abs_of_nonpos (by linarith only [hle, hneg])]; linarith only [hle])
        have hb2 : (∫ t in Ici (x + R - (y : ℝ)), θR t) ≤ K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2 :=
          htail_int_bound measurableSet_Ici (abs_nonneg _) (fun t ht => by
            have hge : x + R - (y : ℝ) ≤ t := ht
            have hpos : 0 ≤ (x + R) - (y : ℝ) := by linarith only [hy'.2]
            rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith only [hge, hpos])]; linarith only [hge])
        linarith only [hb1, hb2]
      · dsimp [diffTerm]
        rw [Set.indicator_of_notMem hy, zero_sub, abs_neg,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ico (fun t _ => hθR_nn t))]
        by_cases hyl : (y : ℝ) < x
        · have hb1 : (∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t) ≤ K_tail / (1 + |x - (y : ℝ)|) ^ 2 :=
            htail_int_bound measurableSet_Ico (abs_nonneg _) (fun t ht => by
              have hpos : 0 ≤ x - (y : ℝ) := by linarith only [hyl]
              rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith only [ht.1, hpos])]; exact ht.1)
          have hnn2 : 0 ≤ K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2 := by positivity
          linarith only [hb1, hnn2]
        · push Not at hyl
          have hyr : x + R ≤ (y : ℝ) := by
            by_contra hlt; push Not at hlt; exact hy ⟨hyl, hlt⟩
          have hb2 : (∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t) ≤ K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2 :=
            htail_int_bound measurableSet_Ico (abs_nonneg _) (fun t ht => by
              have hneg : (x + R) - (y : ℝ) ≤ 0 := by linarith only [hyr]
              rw [abs_of_nonpos hneg, abs_of_nonpos (by linarith only [ht.2, hneg])]; linarith only [ht.2])
          have hnn1 : 0 ≤ K_tail / (1 + |x - (y : ℝ)|) ^ 2 := by positivity
          linarith only [hb2, hnn1]
    have hsum_diff_abs : Summable (fun y : Λ => |diffTerm y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_bound (hsum_x.1.add hsum_xR.1)
    have hsum_diff_norm : Summable (fun y : Λ => ‖diffTerm y‖) :=
      hsum_diff_abs.congr (fun y => (Real.norm_eq_abs _).symm)
    have hsum_ind : Summable (fun y : Λ => InI.indicator (fun _ => (1 : ℝ)) y) :=
      summable_of_ne_finset_zero (s := hInI_fin.toFinset) (fun y hy => by
        rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)
    have hsum_int : Summable (fun y : Λ => ∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t) := by
      have : (fun y : Λ => ∫ t in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), θR t) =
          fun y : Λ => InI.indicator (fun _ => (1 : ℝ)) y - diffTerm y := by
        ext y; dsimp [diffTerm]; ring
      rw [this]
      exact hsum_ind.sub hsum_diff_norm.of_norm
    have hind_val : (∑' y : Λ, InI.indicator (fun _ => (1 : ℝ)) y) = ((Λ ∩ Ico x (x + R)).ncard : ℝ) := by
      rw [tsum_eq_sum (s := hInI_fin.toFinset) (fun y hy => by
        rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)]
      have h1 : ∀ y ∈ hInI_fin.toFinset, InI.indicator (fun _ => (1 : ℝ)) y = 1 :=
        fun y hy => Set.indicator_of_mem (hInI_fin.mem_toFinset.mp hy) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hInI_card]
    have heq_sub : ((Λ ∩ Ico x (x + R)).ncard : ℝ) - c₀ * R = ∑' y : Λ, diffTerm y := by
      rw [← hind_val, hcR_eq, ← hsum_ind.tsum_sub hsum_int]
    rw [heq_sub]
    have hstep1 : |∑' y : Λ, diffTerm y| ≤ ∑' y : Λ, |diffTerm y| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff_norm
    have hstep2 : (∑' y : Λ, |diffTerm y|) ≤
        (∑' y : Λ, K_tail / (1 + |x - (y : ℝ)|) ^ 2) +
        (∑' y : Λ, K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2) := by
      rw [← hsum_x.1.tsum_add hsum_xR.1]
      exact hsum_diff_abs.tsum_le_tsum hdiff_bound (hsum_x.1.add hsum_xR.1)
    have hstep3 : (∑' y : Λ, K_tail / (1 + |x - (y : ℝ)|) ^ 2) +
        (∑' y : Λ, K_tail / (1 + |(x + R) - (y : ℝ)|) ^ 2) ≤ B_disc := by
      have h1 := hsum_x.2
      have h2 := hsum_xR.2
      dsimp only [B_disc, S₂]
      linarith only [h1, h2]
    exact hstep1.trans (hstep2.trans hstep3)
  refine ⟨?_, B_disc, hdisc⟩
  intro ε hε
  refine ⟨max 1 ((|B_disc| + 1) / ε), by positivity, fun R hR x => ?_⟩
  have hRpos : 0 < R := by linarith [le_max_left 1 ((|B_disc| + 1) / ε)]
  have h1 := hdisc x R hRpos
  have hdiv : |((Λ ∩ Ico x (x + R)).ncard : ℝ) / R - c₀| =
      |((Λ ∩ Ico x (x + R)).ncard : ℝ) - c₀ * R| / R := by
    have heq : ((Λ ∩ Ico x (x + R)).ncard : ℝ) / R - c₀ =
        (((Λ ∩ Ico x (x + R)).ncard : ℝ) - c₀ * R) / R := by
      rw [sub_div, mul_div_cancel_right₀ _ hRpos.ne']
    rw [heq, abs_div, abs_of_pos hRpos]
  rw [hdiv, div_lt_iff₀ hRpos]
  have hR2 : (|B_disc| + 1) / ε ≤ R := (le_max_right _ _).trans hR
  have hmul : |B_disc| + 1 ≤ R * ε := by
    have := (div_le_iff₀ hε).mp hR2; linarith
  linarith [le_abs_self B_disc]

/-- Proof of Lemma 3.1 (`lem_3_1_isolated_origin`). -/
theorem lem_3_1_isolated_origin_proof
    (Λ : Set ℝ) (hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (η : ℝ) (hη : 0 < η)
    (hIso : FourierVanishesOn1D Λ (Set.Ioo (-η) η \ {(0 : ℝ)})) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      FourierEqDiracOn1D Λ (Set.Ioo (-η) η) c₀ ∧
      HasUniformDensity1D Λ c₀ ∧
      (∃ B : ℝ, ∀ x R : ℝ, 0 < R →
        |((Λ ∩ Set.Ico x (x + R)).ncard : ℝ) - c₀ * R| ≤ B) ∧
      (∃ θ : 𝓢(ℝ, ℂ), (∀ x : ℝ, (θ x).im = 0 ∧ 0 ≤ (θ x).re) ∧
        TilesEverywhereWithTail1D (fun x => θ x) Λ (c₀ : ℂ)) := by
  obtain ⟨c₀C, hc₀C⟩ := exists_dirac_complex_of_isolated_origin hBD hη hIso
  rcases hBD with ⟨M, hM⟩
  -- Use r = η / 3 so tsupport (h * h) ⊆ [-2η/3, 2η/3] ⊆ (-η, η) cleanly!
  obtain ⟨ρ, hρ_diff, hρ_supp, hρ_tsupp, hρ_nn, hρ_even, hρ_int⟩ :=
    exists_smooth_even_bump (show 0 < η / 3 by linarith)
  have hρ_int_sq_pos : 0 < ∫ x : ℝ, (ρ x) ^ 2 := by
    have hint_sq : Integrable (fun x : ℝ => (ρ x) ^ 2) := by
      have hmul : HasCompactSupport (fun x : ℝ => (ρ x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hρ_supp.isCompact
          (fun x hx => subset_tsupport ρ (fun h0 => hx (by simp [h0])))
      exact (hρ_diff.continuous.pow 2).integrable_of_hasCompactSupport hmul
    refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (ρ x)) hint_sq).mpr ?_
    have hex : ∃ x₀ : ℝ, 0 < ρ x₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∀ x, ρ x = 0 := fun x => le_antisymm (hall x) (hρ_nn x)
      simp [hzero] at hρ_int
    obtain ⟨x₀, hx₀⟩ := hex
    have hopen : IsOpen {x : ℝ | 0 < ρ x} := isOpen_lt continuous_const hρ_diff.continuous
    have hsub : {x : ℝ | 0 < ρ x} ⊆ Function.support (fun x => (ρ x) ^ 2) := by
      intro x hx
      show (ρ x) ^ 2 ≠ 0
      exact pow_ne_zero 2 (ne_of_gt hx)
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hx₀⟩) (measure_mono hsub)
  set normL2 : ℝ := Real.sqrt (∫ x : ℝ, (ρ x) ^ 2)
  have hnormL2_pos : 0 < normL2 := Real.sqrt_pos.mpr hρ_int_sq_pos
  let hR : ℝ → ℝ := fun x => normL2⁻¹ * ρ x
  let hC : ℝ → ℂ := fun x => (hR x : ℂ)
  have hhC_diff : ContDiff ℝ (⊤ : ℕ∞) hC :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hρ_diff)
  have hhC_supp : HasCompactSupport hC :=
    (hρ_supp.mul_left).comp_left Complex.ofReal_zero
  have hhC_tsupp : tsupport hC ⊆ Ioo (-(η / 3)) (η / 3) := by
    refine Subset.trans (tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero hR) ?_
    exact Subset.trans (tsupport_mul_subset_right (f := fun _ => normL2⁻¹) (g := ρ)) hρ_tsupp
  have hhC_zero_out : ∀ t : ℝ, η / 3 ≤ |t| → hC t = 0 := by
    intro t ht
    have hnot : t ∉ Ioo (-(η / 3)) (η / 3) := fun hm => by linarith [abs_lt.mpr hm]
    exact image_eq_zero_of_notMem_tsupport (fun h => hnot (hhC_tsupp h))
  let hS : 𝓢(ℝ, ℂ) := hhC_supp.toSchwartzMap hhC_diff
  -- Convolution gS := hS * hS ∈ 𝓢(ℝ, ℂ) supported in [-2η/3, 2η/3] ⊆ (-η, η) with gS 0 = 1
  let gS : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) hS hS
  have hgS_apply : ∀ ξ : ℝ, gS ξ = ∫ t : ℝ, hC t * hC (ξ - t) := fun ξ => by
    rw [SchwartzMap.convolution_apply]; rfl
  have hgS_zero : gS 0 = 1 := by
    rw [hgS_apply 0]
    have heq : (fun t : ℝ => hC t * hC (0 - t)) = fun t : ℝ => Complex.ofRealCLM ((normL2 ^ 2)⁻¹ * (ρ t) ^ 2) := by
      ext t
      have hev : ρ (-t) = ρ t := hρ_even t
      simp only [hC, hR, zero_sub, hev, Complex.ofRealCLM_apply]
      push_cast; ring
    have hint_sq_R : Integrable (fun t : ℝ => (normL2 ^ 2)⁻¹ * (ρ t) ^ 2) volume := by
      have hmul : HasCompactSupport (fun x : ℝ => (ρ x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hρ_supp.isCompact
          (fun x hx => subset_tsupport ρ (fun h0 => hx (by simp [h0])))
      exact ((hρ_diff.continuous.pow 2).integrable_of_hasCompactSupport hmul).const_mul _
    rw [heq, Complex.ofRealCLM.integral_comp_comm hint_sq_R, Complex.ofRealCLM_apply,
      integral_const_mul, Real.sq_sqrt hρ_int_sq_pos.le,
      inv_mul_cancel₀ hρ_int_sq_pos.ne', Complex.ofReal_one]
  have hgS_zero_out : ∀ ξ : ℝ, 2 * η / 3 ≤ |ξ| → gS ξ = 0 := by
    intro ξ hξ
    rw [hgS_apply ξ]
    have hpt : ∀ t : ℝ, hC t * hC (ξ - t) = 0 := by
      intro t
      by_cases ht : η / 3 ≤ |t|
      · rw [hhC_zero_out t ht, zero_mul]
      · push Not at ht
        have hsub : η / 3 ≤ |ξ - t| := by
          have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
          linarith
        rw [hhC_zero_out (ξ - t) hsub, mul_zero]
    simp [hpt]
  have hgS_tsupp : tsupport (gS : ℝ → ℂ) ⊆ Ioo (-η) η := by
    have hsub : tsupport (gS : ℝ → ℂ) ⊆ Icc (-(2 * η / 3)) (2 * η / 3) := by
      refine closure_minimal (fun ξ hξ => ?_) isClosed_Icc
      by_contra hnot
      have hge : 2 * η / 3 ≤ |ξ| := by
        by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
      exact hξ (hgS_zero_out ξ hge)
    exact hsub.trans (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hgS_supp : HasCompactSupport (gS : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport (gS : ℝ → ℂ) |>.trans (closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hge : 2 * η / 3 ≤ |ξ| := by
          by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
        exact hξ (hgS_zero_out ξ hge)) isClosed_Icc))
  -- Define θS := 𝓕 gS = (𝓕 hS)^2 ∈ 𝓢(ℝ, ℂ)
  let θS : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ gS
  have hFh_real_even : ∀ x : ℝ, (𝓕 (hS : ℝ → ℂ) x).im = 0 ∧ 𝓕 (hS : ℝ → ℂ) (-x) = 𝓕 (hS : ℝ → ℂ) x := by
    intro x
    have hconj : starRingEnd ℂ (𝓕 (hS : ℝ → ℂ) x) = 𝓕 (hS : ℝ → ℂ) x := by
      rw [fourier_eq_integral_cexp, ← integral_conj]
      have h1 : (fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * hS ξ)) =
          fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) * hS (-ξ) := by
        ext ξ
        have hev : hS (-ξ) = (hR ξ : ℂ) := by show hC (-ξ) = (hR ξ : ℂ); simp [hC, hR, hρ_even ξ]
        have hval : hS ξ = (hR ξ : ℂ) := rfl
        rw [hev, hval, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      calc (∫ ξ : ℝ, starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * hS ξ))
          = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) * hS (-ξ) := by rw [h1]
        _ = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * hS ξ := by
            simpa using Measure.integral_comp_mul_left
              (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * hS ξ) (-1)
    have heven : 𝓕 (hS : ℝ → ℂ) (-x) = 𝓕 (hS : ℝ → ℂ) x := by
      rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
      have h1 : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((-x : ℝ) : ℂ)) * hS ξ) =
          fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) * hS (-ξ) := by
        ext ξ
        have hev : hS (-ξ) = hS ξ := by show hC (-ξ) = hC ξ; simp [hC, hR, hρ_even ξ]
        rw [hev]; congr 2; push_cast; ring
      rw [h1]
      simpa using Measure.integral_comp_mul_left
        (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * hS ξ) (-1)
    exact ⟨Complex.conj_eq_iff_im.mp hconj, heven⟩
  have hθS_eq_sq : ∀ x : ℝ, θS x = 𝓕 (hS : ℝ → ℂ) x * 𝓕 (hS : ℝ → ℂ) x := fun x => by
    have hconv_eq : (gS : ℝ → ℂ) = MeasureTheory.convolution (hS : ℝ → ℂ) (hS : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext ξ; exact hgS_apply ξ
    have hθf : θS x = 𝓕 (gS : ℝ → ℂ) x := rfl
    rw [hθf, hconv_eq]
    exact Real.fourier_mul_convolution_eq hS.integrable hS.integrable x
  have hθS_nonneg : ∀ x : ℝ, (θS x).im = 0 ∧ 0 ≤ (θS x).re := by
    intro x
    rw [hθS_eq_sq x]
    have him := (hFh_real_even x).1
    have hre : 𝓕 (hS : ℝ → ℂ) x = ((𝓕 (hS : ℝ → ℂ) x).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [hre]
    exact ⟨by simp [Complex.mul_im], by simp [Complex.mul_re]; exact mul_self_nonneg _⟩
  have hθS_even : ∀ x : ℝ, θS (-x) = θS x := fun x => by
    rw [hθS_eq_sq (-x), hθS_eq_sq x, (hFh_real_even x).2]
  have hθS_zero_pos : 0 < (θS 0).re := by
    rw [hθS_eq_sq 0]
    have hF0 : 𝓕 (hS : ℝ → ℂ) 0 = (normL2⁻¹ : ℂ) := by
      rw [fourier_eq_integral_cexp]
      have heq : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * hS ξ) =
          fun ξ : ℝ => Complex.ofRealCLM (normL2⁻¹ * ρ ξ) := by
        ext ξ; simp [hS, hC, hR, Complex.ofRealCLM_apply]
      have hint_ρ : Integrable (fun ξ : ℝ => normL2⁻¹ * ρ ξ) volume :=
        (hρ_diff.continuous.integrable_of_hasCompactSupport hρ_supp).const_mul _
      rw [heq, Complex.ofRealCLM.integral_comp_comm hint_ρ, Complex.ofRealCLM_apply,
        integral_const_mul, hρ_int, mul_one, Complex.ofReal_inv]
    rw [hF0]
    simp [Complex.mul_re]
    positivity
  have hθS_int : (∫ t : ℝ, θS t) = 1 := by
    have h1 : 𝓕⁻ (θS : ℝ → ℂ) 0 = ∫ t : ℝ, θS t := by
      rw [Real.fourierInv_eq_fourier_neg, neg_zero, fourier_eq_integral_cexp]
      simp
    have h3 : 𝓕⁻ (θS : ℝ → ℂ) 0 = gS 0 :=
      congrFun (gS.continuous.fourierInv_fourier_eq gS.integrable θS.integrable) 0
    rw [← h1, h3, hgS_zero]
  -- Pointwise tiling identity: ∀ u, ∑' y : Λ, θS (u - y) = c₀C
  have htiling_C : ∀ u : ℝ, (∑' y : Λ, θS (u - (y : ℝ))) = c₀C := by
    intro u
    let φu : ℝ → ℂ := fun ξ => gS ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))
    have hφu : IsSmoothCompactSupportIn (Ioo (-η) η) φu := by
      refine ⟨gS.smooth'.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
        hgS_supp.mul_right, Subset.trans (tsupport_mul_subset_left (f := (gS : ℝ → ℂ)) (g := _)) hgS_tsupp⟩
    have hFφu : ∀ y : ℝ, 𝓕 φu y = θS (u - y) := fun y => by
      rw [← hθS_even (u - y), neg_sub]
      have hθy : θS (y - u) = 𝓕 (gS : ℝ → ℂ) (y - u) := rfl
      rw [hθy, fourier_eq_integral_cexp, fourier_eq_integral_cexp]
      congr 1; ext ξ
      dsimp [φu]
      calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
              (gS ξ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)))
          = (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) * gS ξ := by ring
        _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((y - u : ℝ) : ℂ)) * gS ξ := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have heval := hc₀C φu hφu
    have hφu0 : φu 0 = 1 := by simp [φu, hgS_zero]
    rw [hφu0, mul_one] at heval
    unfold deltaHatEval1D at heval
    simpa only [hFφu] using heval
  -- Extract c₀ := c₀C.re > 0 and c₀C = (c₀ : ℂ)
  obtain ⟨x₀, hx₀Λ⟩ := hNe
  have hsum_x₀_norm : Summable (fun y : Λ => ‖θS (x₀ - (y : ℝ))‖) := by
    obtain ⟨C, hC, hdec⟩ := schwartz_decay_cube θS
    have hdec2 : ∀ t : ℝ, ‖θS t‖ ≤ C / (1 + |t|) ^ 2 := fun t => by
      have : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by nlinarith [abs_nonneg t]
      exact (hdec t).trans (div_le_div_of_nonneg_left hC (by positivity) this)
    exact (BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM (fun _ => norm_nonneg _) hC hdec2 x₀).1
  have hsum_x₀ : Summable (fun y : Λ => θS (x₀ - (y : ℝ))) := hsum_x₀_norm.of_norm
  have hc₀C_im : c₀C.im = 0 := by
    rw [← htiling_C x₀, Complex.im_tsum hsum_x₀]
    simp [fun y : Λ => (hθS_nonneg (x₀ - (y : ℝ))).1]
  have hc₀C_re_pos : 0 < c₀C.re := by
    rw [← htiling_C x₀, Complex.re_tsum hsum_x₀]
    have hsum_re : Summable (fun y : Λ => (θS (x₀ - (y : ℝ))).re) :=
      Complex.reCLM.summable hsum_x₀
    have hle : (θS (x₀ - x₀)).re ≤ ∑' y : Λ, (θS (x₀ - (y : ℝ))).re :=
      hsum_re.le_tsum (⟨x₀, hx₀Λ⟩ : Λ) (fun y _ => (hθS_nonneg _).2)
    rw [sub_self] at hle
    exact lt_of_lt_of_le hθS_zero_pos hle
  set c₀ : ℝ := c₀C.re
  have hc₀_eq : c₀C = (c₀ : ℂ) := Complex.ext rfl (by simp [hc₀C_im])
  -- Prove O(1) discrepancy and uniform density via helper lemma
  obtain ⟨hUnif, hDiscEx⟩ := lem_3_1_discrepancy_of_nonneg_schwartz_tile hM θS c₀
    hθS_nonneg hθS_int (fun u => (htiling_C u).trans hc₀_eq)
  refine ⟨c₀, hc₀C_re_pos, ?_, hUnif, hDiscEx, ⟨θS, hθS_nonneg, ?_⟩⟩
  · intro φ hφ
    rw [hc₀C φ hφ, hc₀_eq]
  · exact BoundedDensity1D.tilesEverywhereWithTail_of_schwartz ⟨M, hM⟩ θS (c₀ : ℂ)
      (fun u => (htiling_C u).trans hc₀_eq)

end KLLevelZero.Lane2
end