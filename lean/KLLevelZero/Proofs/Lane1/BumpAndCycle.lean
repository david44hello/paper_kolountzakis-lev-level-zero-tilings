/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import KLLevelZero.Defs.SpectralObjects

/-!
# Smooth Bump Transition and 3-Plateau Cycle Diffeomorphism (Lemma 2.1, Part 1)

Constructs the smooth transition properties of `bumpPsi0` / `bumpEta0` / `bumpMr`, the smooth
ramp helper `rampFn`, and the recursive 6-subinterval 3-plateau cycle diffeomorphism `cyclePhi`
with all smoothness, derivative, midpoint, and total-variation bounds for Lemma 2.1.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set

/-! ### Part 1: Properties of `bumpPsi0`, `bumpEta0`, and `bumpMr` -/

lemma bumpPsi0_eq_expNegInvGlue (u : ℝ) :
    bumpPsi0 u = expNegInvGlue u * expNegInvGlue (1 - u) := by
  unfold bumpPsi0 expNegInvGlue
  by_cases hu0 : 0 < u
  · by_cases hu1 : u < 1
    · have h1 : ¬ (u ≤ 0) := not_le.mpr hu0
      have h2 : ¬ (1 - u ≤ 0) := not_le.mpr (by linarith)
      simp only [hu0, hu1, and_self, ↓reduceIte, h1, h2, ← Real.exp_add]
      congr 1
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      have h1u_ne : 1 - u ≠ 0 := ne_of_gt (by linarith)
      field_simp [hu_ne, h1u_ne]
      ring
    · have h2 : 1 - u ≤ 0 := by linarith
      simp [hu1, h2]
  · have h1 : u ≤ 0 := not_lt.mp hu0
    simp [hu0, h1]

lemma contDiff_bumpPsi0 : ContDiff ℝ (⊤ : ℕ∞) bumpPsi0 := by
  have heq : bumpPsi0 = fun u => expNegInvGlue u * expNegInvGlue (1 - u) :=
    funext bumpPsi0_eq_expNegInvGlue
  rw [heq]
  exact expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma continuous_bumpPsi0 : Continuous bumpPsi0 :=
  contDiff_bumpPsi0.continuous

lemma bumpPsi0_nonneg (u : ℝ) : 0 ≤ bumpPsi0 u := by
  rw [bumpPsi0_eq_expNegInvGlue]
  exact mul_nonneg (expNegInvGlue.nonneg u) (expNegInvGlue.nonneg (1 - u))

lemma bumpPsi0_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < bumpPsi0 u := by
  unfold bumpPsi0
  simp only [hu.1, hu.2, and_self, ↓reduceIte]
  exact Real.exp_pos _

lemma bumpPsi0_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) : bumpPsi0 u = 0 := by
  unfold bumpPsi0
  simp only [mem_Ioo] at hu
  simp [hu]

lemma bumpPsi0_integral_pos : 0 < ∫ v in Icc (0 : ℝ) 1, bumpPsi0 v := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    continuous_bumpPsi0.continuousOn (fun x _ => bumpPsi0_nonneg x)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, bumpPsi0_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩⟩

lemma bumpPsi0_integrable : Integrable bumpPsi0 volume := by
  have hsupp : HasCompactSupport bumpPsi0 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro u hu
    by_contra hnot
    have hnot' : u ∉ Ioo (0 : ℝ) 1 := fun h => hnot ⟨le_of_lt h.1, le_of_lt h.2⟩
    exact hu (bumpPsi0_eq_zero_of_not_mem_Ioo hnot')
  exact continuous_bumpPsi0.integrable_of_hasCompactSupport hsupp

lemma integral_Iic_bumpPsi0_eq_intervalIntegral (u : ℝ) :
    ∫ v in Iic u, bumpPsi0 v = ∫ v in (0 : ℝ)..u, bumpPsi0 v := by
  by_cases hu : 0 ≤ u
  · rw [intervalIntegral.integral_of_le hu]
    have hEq : (Iic u : Set ℝ) = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) u := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hx; rcases le_or_gt x 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
      · rintro (h | ⟨_, h⟩)
        · exact le_trans h hu
        · exact h
    rw [hEq, MeasureTheory.setIntegral_union (by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [mem_Iic] at hx1; simp only [mem_Ioc] at hx2; linarith)
      measurableSet_Ioc bumpPsi0_integrable.integrableOn bumpPsi0_integrable.integrableOn]
    have h0 : ∫ v in Iic (0 : ℝ), bumpPsi0 v = 0 := by
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact bumpPsi0_eq_zero_of_not_mem_Ioo (fun h => not_lt.mpr hx h.1)
    rw [h0, zero_add]
  · push Not at hu
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt hu)]
    have h1 : ∫ v in Iic u, bumpPsi0 v = 0 := by
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact bumpPsi0_eq_zero_of_not_mem_Ioo (fun h => by linarith [mem_Iic.mp hx, h.1])
    have h2 : ∫ v in Ioc u (0 : ℝ), bumpPsi0 v = 0 := by
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact bumpPsi0_eq_zero_of_not_mem_Ioo (fun h => by linarith [hx.2, h.1])
    rw [h1, h2, neg_zero]

lemma hasDerivAt_bumpEta0 (u : ℝ) :
    HasDerivAt bumpEta0 (bumpPsi0 u / ∫ v in Icc (0 : ℝ) 1, bumpPsi0 v) u := by
  have heq : bumpEta0 = fun x => (∫ v in (0 : ℝ)..x, bumpPsi0 v) / ∫ v in Icc (0 : ℝ) 1, bumpPsi0 v := by
    ext x; unfold bumpEta0; rw [integral_Iic_bumpPsi0_eq_intervalIntegral]
  rw [heq]
  have hd : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, bumpPsi0 v) (bumpPsi0 u) u :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_bumpPsi0.intervalIntegrable 0 u)
      (continuous_bumpPsi0.stronglyMeasurableAtFilter _ _)
      continuous_bumpPsi0.continuousAt
  exact hd.div_const _

lemma deriv_bumpEta0 :
    deriv bumpEta0 = fun u => bumpPsi0 u / ∫ v in Icc (0 : ℝ) 1, bumpPsi0 v :=
  funext fun u => (hasDerivAt_bumpEta0 u).deriv

lemma contDiff_bumpEta0 : ContDiff ℝ (⊤ : ℕ∞) bumpEta0 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_bumpEta0 u).differentiableAt, ?_⟩
  rw [deriv_bumpEta0]
  exact contDiff_bumpPsi0.div_const _

lemma bumpEta0_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : bumpEta0 u = 0 := by
  unfold bumpEta0
  have h0 : ∫ v in Iic u, bumpPsi0 v = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact bumpPsi0_eq_zero_of_not_mem_Ioo (fun h => by linarith [mem_Iic.mp hx, h.1])
  rw [h0, zero_div]

lemma bumpEta0_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : bumpEta0 u = 1 := by
  unfold bumpEta0
  have hc := ne_of_gt bumpPsi0_integral_pos
  have h1 : ∫ v in Iic u, bumpPsi0 v = ∫ v in Icc (0 : ℝ) 1, bumpPsi0 v := by
    rw [integral_Iic_bumpPsi0_eq_intervalIntegral, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hEq : Ioc (0 : ℝ) u = Ioc (0 : ℝ) 1 ∪ Ioc (1 : ℝ) u := by
      ext x; simp only [mem_Ioc, mem_union]
      constructor
      · intro ⟨h0, hxu⟩; rcases le_or_gt x 1 with h | h
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h, hxu⟩
      · rintro (⟨h0, h1⟩ | ⟨h1, hxu⟩)
        · exact ⟨h0, le_trans h1 hu⟩
        · exact ⟨by linarith, hxu⟩
    rw [hEq, MeasureTheory.setIntegral_union (by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; linarith)
      measurableSet_Ioc bumpPsi0_integrable.integrableOn bumpPsi0_integrable.integrableOn]
    have h2 : ∫ v in Ioc (1 : ℝ) u, bumpPsi0 v = 0 := by
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact bumpPsi0_eq_zero_of_not_mem_Ioo (fun h => by linarith [hx.1, h.2])
    rw [h2, add_zero]
  rw [h1, div_self hc]

lemma bumpEta0_bounds (u : ℝ) : 0 ≤ bumpEta0 u ∧ bumpEta0 u ≤ 1 := by
  have hMono : Monotone bumpEta0 := by
    intro x y hxy
    unfold bumpEta0
    rw [integral_Iic_bumpPsi0_eq_intervalIntegral, integral_Iic_bumpPsi0_eq_intervalIntegral]
    apply div_le_div_of_nonneg_right _ (le_of_lt bumpPsi0_integral_pos)
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (continuous_bumpPsi0.intervalIntegrable (μ := volume) 0 x)
      (continuous_bumpPsi0.intervalIntegrable (μ := volume) x y)
    have hNonneg : 0 ≤ ∫ v in x..y, bumpPsi0 v :=
      intervalIntegral.integral_nonneg hxy (fun v _ => bumpPsi0_nonneg v)
    linarith
  constructor
  · rcases le_or_gt u 0 with h | h
    · rw [bumpEta0_eq_zero_of_nonpos h]
    · rw [← bumpEta0_eq_zero_of_nonpos (le_refl 0)]; exact hMono (le_of_lt h)
  · rcases le_or_gt 1 u with h | h
    · rw [bumpEta0_eq_one_of_one_le h]
    · rw [← bumpEta0_eq_one_of_one_le (le_refl 1)]; exact hMono (le_of_lt h)

lemma iteratedDeriv_const_zero_of_pos {c : ℝ} {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    iteratedDeriv r (fun _ : ℝ => c) x = 0 := by
  cases r with
  | zero => omega
  | succ m =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ => c) = fun _ : ℝ => (0 : ℝ) := funext fun _ => deriv_const _ c
    rw [h0]
    simp

lemma iteratedDeriv_bumpEta0_eq_zero_of_not_mem_Ioo {r : ℕ} (hr : 1 ≤ r) {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) 1) :
    iteratedDeriv r bumpEta0 u = 0 := by
  have hCont : Continuous (iteratedDeriv r bumpEta0) :=
    contDiff_bumpEta0.continuous_iteratedDeriv r (by simp)
  have hZeroNeg : ∀ x < (0 : ℝ), iteratedDeriv r bumpEta0 x = 0 := by
    intro x hx
    have hEv : bumpEta0 =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact bumpEta0_eq_zero_of_nonpos (le_of_lt hy)
    rw [hEv.iteratedDeriv_eq r]
    exact iteratedDeriv_const_zero_of_pos hr x
  have hZeroPos : ∀ x > (1 : ℝ), iteratedDeriv r bumpEta0 x = 0 := by
    intro x hx
    have hEv : bumpEta0 =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact bumpEta0_eq_one_of_one_le (le_of_lt hy)
    rw [hEv.iteratedDeriv_eq r]
    exact iteratedDeriv_const_zero_of_pos hr x
  simp only [mem_Ioo, not_and_or, not_lt] at hu
  rcases hu with hu0 | hu1
  · rcases lt_or_eq_of_le hu0 with hlt | rfl
    · exact hZeroNeg u hlt
    · have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        simpa [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have hLim : Tendsto (fun n : ℕ => iteratedDeriv r bumpEta0 (-(1 / ((n : ℝ) + 1)))) atTop
          (𝓝 (iteratedDeriv r bumpEta0 0)) := hCont.continuousAt.tendsto.comp h0
      have hConst : (fun n : ℕ => iteratedDeriv r bumpEta0 (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
        ext n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hZeroNeg _ (by linarith)
      rw [hConst] at hLim
      exact tendsto_nhds_unique hLim tendsto_const_nhds
  · rcases lt_or_eq_of_le hu1 with hlt | rfl
    · exact hZeroPos u hlt
    · have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa [add_zero] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hLim : Tendsto (fun n : ℕ => iteratedDeriv r bumpEta0 (1 + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (iteratedDeriv r bumpEta0 1)) := hCont.continuousAt.tendsto.comp h1
      have hConst : (fun n : ℕ => iteratedDeriv r bumpEta0 (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
        ext n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hZeroPos _ (by linarith)
      rw [hConst] at hLim
      exact tendsto_nhds_unique hLim tendsto_const_nhds

lemma abs_iteratedDeriv_bumpEta0_le_bumpMr (r : ℕ) (hr : 1 ≤ r) (u : ℝ) :
    |iteratedDeriv r bumpEta0 u| ≤ bumpMr r := by
  have hCont : Continuous (fun x : ℝ => |iteratedDeriv r bumpEta0 x|) :=
    (contDiff_bumpEta0.continuous_iteratedDeriv r (by simp)).abs
  have hBdd : BddAbove ((fun x : ℝ => |iteratedDeriv r bumpEta0 x|) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hCont).bddAbove
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · exact le_csSup hBdd ⟨u, ⟨le_of_lt hu.1, le_of_lt hu.2⟩, rfl⟩
  · rw [iteratedDeriv_bumpEta0_eq_zero_of_not_mem_Ioo hr hu, abs_zero]
    exact le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)

lemma bumpMr_nonneg (r : ℕ) : 0 ≤ bumpMr r := by
  have hCont : Continuous (fun x : ℝ => |iteratedDeriv r bumpEta0 x|) :=
    (contDiff_bumpEta0.continuous_iteratedDeriv r (by simp)).abs
  have hBdd : BddAbove ((fun x : ℝ => |iteratedDeriv r bumpEta0 x|) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hCont).bddAbove
  exact le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)

/-! ### Part 2: Smooth Ramp Helper `rampFn` -/

/-- Smooth transition from `valL` (for `t ≤ a`) to `valR` (for `t ≥ a + w`) across `[a, a + w]`. -/
noncomputable def rampFn (a w valL valR : ℝ) (t : ℝ) : ℝ :=
  valL + (valR - valL) * bumpEta0 ((t - a) / w)

lemma contDiff_rampFn (a w valL valR : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rampFn a w valL valR) := by
  unfold rampFn
  exact contDiff_const.add (contDiff_const.mul
    (contDiff_bumpEta0.comp ((contDiff_id.sub contDiff_const).div_const w)))

lemma rampFn_eq_left {a w valL valR t : ℝ} (hw : 0 < w) (ht : t ≤ a) :
    rampFn a w valL valR t = valL := by
  unfold rampFn
  rw [bumpEta0_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw))]
  ring

lemma rampFn_eq_right {a w valL valR t : ℝ} (hw : 0 < w) (ht : a + w ≤ t) :
    rampFn a w valL valR t = valR := by
  unfold rampFn
  have h1 : 1 ≤ (t - a) / w := (le_div_iff₀ hw).mpr (by linarith)
  rw [bumpEta0_eq_one_of_one_le h1]
  ring

lemma rampFn_bounds {a w valL valR umin umax : ℝ}
    (hL : umin ≤ valL ∧ valL ≤ umax) (hR : umin ≤ valR ∧ valR ≤ umax) (t : ℝ) :
    umin ≤ rampFn a w valL valR t ∧ rampFn a w valL valR t ≤ umax := by
  unfold rampFn
  obtain ⟨h0, h1⟩ := bumpEta0_bounds ((t - a) / w)
  constructor <;> nlinarith

lemma iteratedDeriv_rampFn {a w valL valR : ℝ} (_hw : 0 < w) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    iteratedDeriv r (rampFn a w valL valR) t =
      (valR - valL) * (1 / w) ^ r * iteratedDeriv r bumpEta0 ((t - a) / w) := by
  let g : ℝ → ℝ := fun x => (valR - valL) * bumpEta0 ((1 / w) * (x - a))
  have hgCD : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul (contDiff_bumpEta0.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hEq : rampFn a w valL valR = (fun _ : ℝ => valL) + g := by
    ext x; simp only [rampFn, g, Pi.add_apply, one_div, inv_mul_eq_div]
  have hrTop : (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [hEq, iteratedDeriv_add (contDiff_const.contDiffAt.of_le hrTop) (hgCD.contDiffAt.of_le hrTop)]
  rw [iteratedDeriv_const_zero_of_pos hr t, zero_add]
  have hSmul : g = (valR - valL) • (fun x => (fun y => bumpEta0 ((1 / w) * y)) (x - a)) := rfl
  rw [hSmul, iteratedDeriv_const_smul_field]
  have hSub := iteratedDeriv_comp_sub_const r (fun y => bumpEta0 ((1 / w) * y)) a
  have hSubT := congrFun hSub t
  rw [hSubT]
  have hMul := congrFun (iteratedDeriv_comp_const_mul (contDiff_bumpEta0.of_le hrTop) (1 / w)) (t - a)
  rw [hMul, smul_eq_mul]
  have hArg : (1 / w) * (t - a) = (t - a) / w := by ring
  rw [hArg]; ring

lemma abs_iteratedDeriv_rampFn_le {a w valL valR : ℝ} (hw : 0 < w) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    |iteratedDeriv r (rampFn a w valL valR) t| ≤ |valR - valL| * bumpMr r / w ^ r := by
  rw [iteratedDeriv_rampFn hw hr t, abs_mul, abs_mul, abs_pow, abs_of_pos (div_pos one_pos hw), one_div_pow]
  have hB := abs_iteratedDeriv_bumpEta0_le_bumpMr r hr ((t - a) / w)
  have hNonneg : 0 ≤ |valR - valL| * (1 / w ^ r) := by positivity
  calc |valR - valL| * (1 / w ^ r) * |iteratedDeriv r bumpEta0 ((t - a) / w)|
      ≤ |valR - valL| * (1 / w ^ r) * bumpMr r := mul_le_mul_of_nonneg_left hB hNonneg
    _ = |valR - valL| * bumpMr r / w ^ r := by ring

lemma iteratedDeriv_rampFn_eq_zero_of_not_mem {a w valL valR : ℝ} (hw : 0 < w)
    {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : t ∉ Ioo a (a + w)) :
    iteratedDeriv r (rampFn a w valL valR) t = 0 := by
  rw [iteratedDeriv_rampFn hw hr t]
  have hnot : (t - a) / w ∉ Ioo (0 : ℝ) 1 := by
    intro hmem
    apply ht
    exact ⟨by have := (lt_div_iff₀ hw).mp hmem.1; linarith,
           by have := (div_lt_iff₀ hw).mp hmem.2; linarith⟩
  rw [iteratedDeriv_bumpEta0_eq_zero_of_not_mem_Ioo hr hnot, mul_zero]

/-! ### Part 3: Recursive 6-Subinterval Cycle Geometry (Appendix A.1) -/

/-- Ramp width `W_j = C₀ · 2^j` (`j ≥ 1`). -/
def rampW (C₀ : ℝ) (j : ℕ) : ℝ := C₀ * (2 : ℝ) ^ j

/-- Extreme plateau length `P_k = k · C₀ · 2^(3k)`. -/
def plateauP (C₀ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * C₀ * (2 : ℝ) ^ (3 * k)

/-- Excursion block width `E_k = W_{3k-2} + P_k + W_{3k-1} + P_k + W_{3k}` (`k ≥ 1`). -/
def excursionE (C₀ : ℝ) (k : ℕ) : ℝ :=
  rampW C₀ (3 * k - 2) + plateauP C₀ k + rampW C₀ (3 * k - 1) + plateauP C₀ k + rampW C₀ (3 * k)

/-- Cycle endpoints `T_k`: `T_0 = C₀`, `T_k = T_{k-1} + E_k + (k + 1)^2 (T_{k-1} + E_k + E_{k+1})`. -/
def cycleT (C₀ : ℝ) : ℕ → ℝ
  | 0 => C₀
  | k + 1 =>
    let Tprev := cycleT C₀ k
    let Ek := excursionE C₀ (k + 1)
    let Ek1 := excursionE C₀ (k + 2)
    Tprev + Ek + ((k + 2 : ℝ)) ^ 2 * (Tprev + Ek + Ek1)

/-- End of excursion block `T'_k = T_{k-1} + E_k` (`k ≥ 1`). -/
def cycleT' (C₀ : ℝ) (k : ℕ) : ℝ := cycleT C₀ (k - 1) + excursionE C₀ k

/-- Main plateau length `L_k = (k + 1)^2 (T_{k-1} + E_k + E_{k+1})` (`k ≥ 1`). -/
def cycleL (C₀ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2 * (cycleT C₀ (k - 1) + excursionE C₀ k + excursionE C₀ (k + 1))

/-- Cycle main plateau slope `v_k`: `v_0 = vmin`, odd `k => vmin`, even `k ≥ 2 => vplus`. -/
def cycleV (vmin vplus : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k % 2 = 1 then vmin else vplus

lemma rampW_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (j : ℕ) : 0 < rampW C₀ j := by
  unfold rampW; positivity

lemma rampW_ge_two_C₀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {j : ℕ} (hj : 1 ≤ j) : 2 * C₀ ≤ rampW C₀ j := by
  unfold rampW
  have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
  simp only [pow_one] at h2
  nlinarith

lemma plateauP_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 1 ≤ k) : 0 < plateauP C₀ k := by
  unfold plateauP
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

lemma excursionE_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 1 ≤ k) : 0 < excursionE C₀ k := by
  unfold excursionE
  have h1 := rampW_pos hC₀ (3 * k - 2)
  have h2 := plateauP_pos hC₀ hk
  have h3 := rampW_pos hC₀ (3 * k - 1)
  have h4 := rampW_pos hC₀ (3 * k)
  linarith

lemma cycleT_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∀ k : ℕ, 0 < cycleT C₀ k
  | 0 => by unfold cycleT; linarith
  | k + 1 => by
    unfold cycleT
    have hprev := cycleT_pos hC₀ k
    have hE := excursionE_pos hC₀ (Nat.succ_pos k)
    have hE1 := excursionE_pos hC₀ (show 1 ≤ k + 2 by omega)
    have hsq : (0 : ℝ) < ((k + 2 : ℝ)) ^ 2 := by positivity
    nlinarith

lemma cycleT_succ_eq (C₀ : ℝ) (k : ℕ) :
    cycleT C₀ (k + 1) = cycleT' C₀ (k + 1) + cycleL C₀ (k + 1) := by
  simp only [cycleT, cycleT', cycleL, Nat.add_sub_cancel]
  push_cast
  ring

lemma cycleT_eq_T'_add_L {C₀ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    cycleT C₀ k = cycleT' C₀ k + cycleL C₀ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact cycleT_succ_eq C₀ m

lemma cycleL_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 1 ≤ k) : 0 < cycleL C₀ k := by
  unfold cycleL
  have h1 := cycleT_pos hC₀ (k - 1)
  have h2 := excursionE_pos hC₀ hk
  have h3 := excursionE_pos hC₀ (show 1 ≤ k + 1 by omega)
  have hsq : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  nlinarith

lemma cycleT_strictMono {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : StrictMono (cycleT C₀) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [cycleT_succ_eq, cycleT', Nat.add_sub_cancel]
  have hE := excursionE_pos hC₀ (Nat.succ_pos k)
  have hL := cycleL_pos hC₀ (Nat.succ_pos k)
  linarith

lemma cycleT_ge_nat {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∀ k : ℕ, (k : ℝ) + 1 ≤ cycleT C₀ k
  | 0 => by simp [cycleT]; linarith
  | k + 1 => by
    have ih := cycleT_ge_nat hC₀ k
    rw [cycleT_succ_eq, cycleT', Nat.add_sub_cancel]
    have hE := excursionE_pos hC₀ (Nat.succ_pos k)
    have hL : (1 : ℝ) ≤ cycleL C₀ (k + 1) := by
      unfold cycleL
      simp only [Nat.add_sub_cancel]
      have hE1 := excursionE_pos hC₀ (show 1 ≤ k + 2 by omega)
      have hbase : (1 : ℝ) ≤ cycleT C₀ k := by linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : (1 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) ^ 2 := by push_cast; nlinarith
      nlinarith
    push_cast
    linarith

lemma tendsto_cycleT {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : Tendsto (cycleT C₀) atTop atTop :=
  tendsto_atTop_mono (cycleT_ge_nat hC₀)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Cycle Subinterval Breakpoints and Piecewise Slope `cyclePsi` -/

/-- Breakpoints `t_{k,0}, t_{k,1}, t_{k,2}, t_{k,3}` inside cycle `k ≥ 1`. -/
def bp0 (C₀ : ℝ) (k : ℕ) : ℝ := cycleT C₀ (k - 1) + rampW C₀ (3 * k - 2)
def bp1 (C₀ : ℝ) (k : ℕ) : ℝ := bp0 C₀ k + plateauP C₀ k
def bp2 (C₀ : ℝ) (k : ℕ) : ℝ := bp1 C₀ k + rampW C₀ (3 * k - 1)
def bp3 (C₀ : ℝ) (k : ℕ) : ℝ := bp2 C₀ k + plateauP C₀ k

lemma bp3_add_rampW (C₀ : ℝ) (k : ℕ) : bp3 C₀ k + rampW C₀ (3 * k) = cycleT' C₀ k := by
  unfold bp3 bp2 bp1 bp0 cycleT' excursionE; ring

/-- The cycle-`k` (`k ≥ 1`) slope profile on `[T_{k-1}, T_k]`. -/
noncomputable def cycleProfile (umin vmin vplus umax C₀ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ bp0 C₀ k then
    rampFn (cycleT C₀ (k - 1)) (rampW C₀ (3 * k - 2)) (cycleV vmin vplus (k - 1)) umin t
  else if t ≤ bp1 C₀ k then
    umin
  else if t ≤ bp2 C₀ k then
    rampFn (bp1 C₀ k) (rampW C₀ (3 * k - 1)) umin umax t
  else if t ≤ bp3 C₀ k then
    umax
  else if t ≤ cycleT' C₀ k then
    rampFn (bp3 C₀ k) (rampW C₀ (3 * k)) umax (cycleV vmin vplus k) t
  else
    cycleV vmin vplus k

lemma exists_cycleT_ge {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (t : ℝ) : ∃ k : ℕ, t ≤ cycleT C₀ k := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact ⟨k, le_trans (le_of_lt hk) (le_trans (by linarith) (cycleT_ge_nat hC₀ k))⟩

/-- Index of the cycle containing `t ≥ 0`: `0` if `t ≤ T_0`, else the smallest `k ≥ 1` with `t ≤ T_k`. -/
noncomputable def cycleIdx (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (t : ℝ) : ℕ :=
  Nat.find (exists_cycleT_ge hC₀ t)

lemma le_cycleT_cycleIdx {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (t : ℝ) :
    t ≤ cycleT C₀ (cycleIdx C₀ hC₀ t) :=
  Nat.find_spec (exists_cycleT_ge hC₀ t)

lemma cycleT_pred_lt_of_pos {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {t : ℝ} (h : 0 < cycleIdx C₀ hC₀ t) :
    cycleT C₀ (cycleIdx C₀ hC₀ t - 1) < t := by
  have hlt := Nat.find_min (exists_cycleT_ge hC₀ t) (Nat.sub_lt h Nat.zero_lt_one)
  exact not_le.mp hlt

lemma cycleIdx_eq_zero_iff {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (t : ℝ) :
    cycleIdx C₀ hC₀ t = 0 ↔ t ≤ cycleT C₀ 0 := by
  constructor
  · intro h; have := le_cycleT_cycleIdx hC₀ t; rwa [h] at this
  · intro ht; exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cycleT_ge hC₀ t) ht)

lemma cycleIdx_eq_of_mem_Ioc {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht1 : cycleT C₀ (k - 1) < t) (ht2 : t ≤ cycleT C₀ k) :
    cycleIdx C₀ hC₀ t = k := by
  have hle : cycleIdx C₀ hC₀ t ≤ k := Nat.find_min' _ ht2
  have hge : k ≤ cycleIdx C₀ hC₀ t := by
    by_contra hlt
    push Not at hlt
    have hm : cycleIdx C₀ hC₀ t ≤ k - 1 := by omega
    have h1 := le_cycleT_cycleIdx hC₀ t
    have h2 : cycleT C₀ (cycleIdx C₀ hC₀ t) ≤ cycleT C₀ (k - 1) :=
      (cycleT_strictMono hC₀).monotone hm
    linarith
  omega

/-- Even smooth slope function `ψ : ℝ → ℝ` on all of `ℝ`. -/
noncomputable def cyclePsi (umin vmin vplus umax C₀ : ℝ) (hC₀ : 1 ≤ C₀) (t : ℝ) : ℝ :=
  let s := |t|
  let k := cycleIdx C₀ hC₀ s
  if k = 0 then vmin else cycleProfile umin vmin vplus umax C₀ k s

/-- Odd smooth diffeomorphism `φ(t) = ∫_0^t ψ(τ) dτ`. -/
noncomputable def cyclePhi (umin vmin vplus umax C₀ : ℝ) (hC₀ : 1 ≤ C₀) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, cyclePsi umin vmin vplus umax C₀ hC₀ τ

lemma cyclePsi_even (umin vmin vplus umax C₀ : ℝ) (hC₀ : 1 ≤ C₀) (t : ℝ) :
    cyclePsi umin vmin vplus umax C₀ hC₀ (-t) = cyclePsi umin vmin vplus umax C₀ hC₀ t := by
  simp only [cyclePsi, abs_neg]

lemma cycleV_bounds {umin vmin vplus umax : ℝ}
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) (k : ℕ) :
    umin ≤ cycleV vmin vplus k ∧ cycleV vmin vplus k ≤ umax := by
  unfold cycleV
  split_ifs <;> exact ⟨by linarith, by linarith⟩

lemma cyclePsi_bounds {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) (t : ℝ) :
    umin ≤ cyclePsi umin vmin vplus umax C₀ hC₀ t ∧
      cyclePsi umin vmin vplus umax C₀ hC₀ t ≤ umax := by
  unfold cyclePsi
  dsimp only
  split_ifs with hk0
  · exact ⟨h1, le_trans h2 h3⟩
  · unfold cycleProfile
    split_ifs
    · exact rampFn_bounds (cycleV_bounds h1 h2 h3 _) ⟨le_rfl, by linarith⟩ _
    · exact ⟨le_rfl, by linarith⟩
    · exact rampFn_bounds ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ _
    · exact ⟨by linarith, le_rfl⟩
    · exact rampFn_bounds ⟨by linarith, le_rfl⟩ (cycleV_bounds h1 h2 h3 _) _
    · exact cycleV_bounds h1 h2 h3 _

lemma cyclePsi_eq_vmin_of_abs_le {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {t : ℝ} (ht : |t| ≤ cycleT C₀ 0) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t = vmin := by
  unfold cyclePsi
  dsimp only
  rw [(cycleIdx_eq_zero_iff hC₀ |t|).mpr ht]
  rfl

lemma cyclePsi_eq_cycleProfile {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : cycleT C₀ (k - 1) < t) (ht2 : t ≤ cycleT C₀ k) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t = cycleProfile umin vmin vplus umax C₀ k t := by
  have htpos : 0 < t := lt_trans (cycleT_pos hC₀ (k - 1)) ht1
  unfold cyclePsi
  dsimp only
  rw [abs_of_pos htpos, cycleIdx_eq_of_mem_Ioc hC₀ hk ht1 ht2]
  have hne : k ≠ 0 := by omega
  simp [hne]

/-! ### Local Agreement of `cyclePsi` with Constants or Single `rampFn`s -/

/-- Exact value of `cyclePsi` on `[0, T_0]`: constantly `vmin`. -/
lemma cyclePsi_eq_const_on_Ioo_neg_T0_T0 {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {t : ℝ} (ht : t ∈ Ioo (-cycleT C₀ 0) (cycleT C₀ 0)) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t = vmin :=
  cyclePsi_eq_vmin_of_abs_le hC₀ (le_of_lt (abs_lt.mpr ht))

/-- On `(T_{k-1} - L_{k-1}/2, bp1 k)` (or `(0, bp1 1)` for `k = 1`), `cyclePsi` equals Ramp `3k-2`. -/
lemma cyclePsi_eq_ramp1_on {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht1 : (if k = 1 then 0 else cycleT' C₀ (k - 1)) < t) (ht2 : t < bp1 C₀ k) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t =
      rampFn (cycleT C₀ (k - 1)) (rampW C₀ (3 * k - 2)) (cycleV vmin vplus (k - 1)) umin t := by
  have hw1 := rampW_pos hC₀ (3 * k - 2)
  have hP := plateauP_pos hC₀ hk
  have hbp1_le : bp1 C₀ k ≤ cycleT C₀ k := by
    rw [cycleT_eq_T'_add_L hk, ← bp3_add_rampW]
    unfold bp3 bp2
    have := rampW_pos hC₀ (3 * k - 1)
    have := rampW_pos hC₀ (3 * k)
    have := cycleL_pos hC₀ hk
    linarith
  rcases le_or_gt t (cycleT C₀ (k - 1)) with hle | hgt
  · rw [rampFn_eq_left hw1 hle]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte] at ht1
      have h0 : cycleV vmin vplus 0 = vmin := by simp [cycleV]
      rw [h0]
      exact cyclePsi_eq_vmin_of_abs_le hC₀ (by rw [abs_of_pos ht1]; exact hle)
    · simp only [hk1, ↓reduceIte] at ht1
      have hk' : 1 ≤ k - 1 := by omega
      have hTprev_lt : cycleT C₀ (k - 1 - 1) < t := by
        have hE := excursionE_pos hC₀ hk'
        unfold cycleT' at ht1; linarith
      rw [cyclePsi_eq_cycleProfile hC₀ hk' hTprev_lt hle]
      unfold cycleProfile
      have hnot0 : ¬ (t ≤ bp0 C₀ (k - 1)) := by
        have : bp0 C₀ (k - 1) ≤ cycleT' C₀ (k - 1) := by
          rw [← bp3_add_rampW]; unfold bp3 bp2 bp1
          have := plateauP_pos hC₀ hk'; have := rampW_pos hC₀ (3 * (k - 1) - 1); have := rampW_pos hC₀ (3 * (k - 1)); linarith
        linarith
      have hnot1 : ¬ (t ≤ bp1 C₀ (k - 1)) := by
        have : bp1 C₀ (k - 1) ≤ cycleT' C₀ (k - 1) := by
          rw [← bp3_add_rampW]; unfold bp3 bp2
          have := plateauP_pos hC₀ hk'; have := rampW_pos hC₀ (3 * (k - 1) - 1); have := rampW_pos hC₀ (3 * (k - 1)); linarith
        linarith
      have hnot2 : ¬ (t ≤ bp2 C₀ (k - 1)) := by
        have : bp2 C₀ (k - 1) ≤ cycleT' C₀ (k - 1) := by
          rw [← bp3_add_rampW]; unfold bp3
          have := plateauP_pos hC₀ hk'; have := rampW_pos hC₀ (3 * (k - 1)); linarith
        linarith
      have hnot3 : ¬ (t ≤ bp3 C₀ (k - 1)) := by
        have : bp3 C₀ (k - 1) ≤ cycleT' C₀ (k - 1) := by
          rw [← bp3_add_rampW]; have := rampW_pos hC₀ (3 * (k - 1)); linarith
        linarith
      have hnotT' : ¬ (t ≤ cycleT' C₀ (k - 1)) := not_le.mpr ht1
      simp [hnot0, hnot1, hnot2, hnot3, hnotT']
  · rw [cyclePsi_eq_cycleProfile hC₀ hk hgt (le_trans (le_of_lt ht2) hbp1_le)]
    unfold cycleProfile
    by_cases h0 : t ≤ bp0 C₀ k
    · simp [h0]
    · have h1 : t ≤ bp1 C₀ k := le_of_lt ht2
      simp only [h0, ↓reduceIte, h1]
      symm
      exact rampFn_eq_right hw1 (by unfold bp0 at h0; linarith)

/-- On `(bp0 k, bp3 k)`, `cyclePsi` equals Ramp `3k-1`. -/
lemma cyclePsi_eq_ramp2_on {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : bp0 C₀ k < t) (ht2 : t < bp3 C₀ k) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t =
      rampFn (bp1 C₀ k) (rampW C₀ (3 * k - 1)) umin umax t := by
  have hw1 := rampW_pos hC₀ (3 * k - 2)
  have hw2 := rampW_pos hC₀ (3 * k - 1)
  have hw3 := rampW_pos hC₀ (3 * k)
  have hP := plateauP_pos hC₀ hk
  have hL := cycleL_pos hC₀ hk
  have hTlt : cycleT C₀ (k - 1) < t := by unfold bp0 at ht1; linarith
  have hTle : t ≤ cycleT C₀ k := by
    rw [cycleT_eq_T'_add_L hk, ← bp3_add_rampW]; linarith
  rw [cyclePsi_eq_cycleProfile hC₀ hk hTlt hTle]
  unfold cycleProfile
  have hnot0 : ¬ (t ≤ bp0 C₀ k) := not_le.mpr ht1
  simp only [hnot0, ↓reduceIte]
  by_cases h1 : t ≤ bp1 C₀ k
  · simp only [h1, ↓reduceIte]; exact (rampFn_eq_left hw2 h1).symm
  · by_cases h2 : t ≤ bp2 C₀ k
    · simp [h1, h2]
    · have h3 : t ≤ bp3 C₀ k := le_of_lt ht2
      simp only [h1, h2, ↓reduceIte, h3]
      exact (rampFn_eq_right hw2 (by unfold bp2 at h2; linarith)).symm

/-- On `(bp2 k, cycleT k)`, `cyclePsi` equals Ramp `3k`. -/
lemma cyclePsi_eq_ramp3_on {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : bp2 C₀ k < t) (ht2 : t < cycleT C₀ k) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t =
      rampFn (bp3 C₀ k) (rampW C₀ (3 * k)) umax (cycleV vmin vplus k) t := by
  have hw1 := rampW_pos hC₀ (3 * k - 2)
  have hw2 := rampW_pos hC₀ (3 * k - 1)
  have hw3 := rampW_pos hC₀ (3 * k)
  have hP := plateauP_pos hC₀ hk
  have hTlt : cycleT C₀ (k - 1) < t := by unfold bp2 bp1 bp0 at ht1; linarith
  rw [cyclePsi_eq_cycleProfile hC₀ hk hTlt (le_of_lt ht2)]
  unfold cycleProfile
  have hnot0 : ¬ (t ≤ bp0 C₀ k) := by unfold bp2 bp1 at ht1; linarith
  have hnot1 : ¬ (t ≤ bp1 C₀ k) := by unfold bp2 at ht1; linarith
  have hnot2 : ¬ (t ≤ bp2 C₀ k) := not_le.mpr ht1
  simp only [hnot0, hnot1, hnot2, ↓reduceIte]
  by_cases h3 : t ≤ bp3 C₀ k
  · simp only [h3, ↓reduceIte]; exact (rampFn_eq_left hw3 h3).symm
  · by_cases hT' : t ≤ cycleT' C₀ k
    · simp [h3, hT']
    · simp only [h3, hT', ↓reduceIte]
      exact (rampFn_eq_right hw3 (by rw [bp3_add_rampW]; linarith)).symm

/-- On `(cycleT' k, cycleT k)` (`k ≥ 1`), `cyclePsi` is constant `cycleV vmin vplus k`. -/
lemma cyclePsi_eq_main_on {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : cycleT' C₀ k < t) (ht2 : t ≤ cycleT C₀ k) :
    cyclePsi umin vmin vplus umax C₀ hC₀ t = cycleV vmin vplus k := by
  have hw1 := rampW_pos hC₀ (3 * k - 2)
  have hw2 := rampW_pos hC₀ (3 * k - 1)
  have hw3 := rampW_pos hC₀ (3 * k)
  have hP := plateauP_pos hC₀ hk
  have hE := excursionE_pos hC₀ hk
  have hTlt : cycleT C₀ (k - 1) < t := by unfold cycleT' at ht1; linarith
  rw [cyclePsi_eq_cycleProfile hC₀ hk hTlt ht2]
  unfold cycleProfile
  have hbp3 : bp3 C₀ k < cycleT' C₀ k := by rw [← bp3_add_rampW]; linarith
  have hbp2 : bp2 C₀ k < bp3 C₀ k := by unfold bp3; linarith
  have hbp1 : bp1 C₀ k < bp2 C₀ k := by unfold bp2; linarith
  have hbp0 : bp0 C₀ k < bp1 C₀ k := by unfold bp1; linarith
  simp [not_le.mpr (lt_trans hbp0 (lt_trans hbp1 (lt_trans hbp2 (lt_trans hbp3 ht1)))),
        not_le.mpr (lt_trans hbp1 (lt_trans hbp2 (lt_trans hbp3 ht1))),
        not_le.mpr (lt_trans hbp2 (lt_trans hbp3 ht1)),
        not_le.mpr (lt_trans hbp3 ht1),
        not_le.mpr ht1]

/-- Master local-agreement lemma: near every `t ≥ 0`, `cyclePsi` agrees on an open neighborhood
with either the constant `vmin` or one of the 3 ramps of some cycle `k ≥ 1`. -/
lemma cyclePsi_local_nonneg {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) {t : ℝ} (ht : 0 ≤ t) :
    (cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 t] fun _ => vmin) ∨
    (∃ k : ℕ, 1 ≤ k ∧
      (cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 t]
          rampFn (cycleT C₀ (k - 1)) (rampW C₀ (3 * k - 2)) (cycleV vmin vplus (k - 1)) umin ∨
       cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 t]
          rampFn (bp1 C₀ k) (rampW C₀ (3 * k - 1)) umin umax ∨
       cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 t]
          rampFn (bp3 C₀ k) (rampW C₀ (3 * k)) umax (cycleV vmin vplus k))) := by
  by_cases ht0 : t < cycleT C₀ 0
  · left
    have hneg : -cycleT C₀ 0 < t := by linarith [cycleT_pos hC₀ 0]
    filter_upwards [Ioo_mem_nhds hneg ht0] with s hs
    exact cyclePsi_eq_const_on_Ioo_neg_T0_T0 hC₀ hs
  · push Not at ht0
    right
    by_cases hEq0 : t = cycleT C₀ 0
    · refine ⟨1, le_rfl, Or.inl ?_⟩
      have hpos : (0 : ℝ) < cycleT C₀ 0 := cycleT_pos hC₀ 0
      have hbp1 : cycleT C₀ 0 < bp1 C₀ 1 := by
        unfold bp1 bp0; have := rampW_pos hC₀ 1; have := plateauP_pos hC₀ le_rfl; linarith
      filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < t) (by linarith : t < bp1 C₀ 1)] with s hs
      exact cyclePsi_eq_ramp1_on hC₀ le_rfl (by simpa using hs.1) hs.2
    · have htgt : cycleT C₀ 0 < t := lt_of_le_of_ne ht0 (Ne.symm hEq0)
      set k := cycleIdx C₀ hC₀ t
      have hk0 : k ≠ 0 := fun h => not_le.mpr htgt ((cycleIdx_eq_zero_iff hC₀ t).mp h)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hTprev_lt : cycleT C₀ (k - 1) < t := cycleT_pred_lt_of_pos hC₀ hk1
      have hTle : t ≤ cycleT C₀ k := le_cycleT_cycleIdx hC₀ t
      have hw1 := rampW_pos hC₀ (3 * k - 2)
      have hw2 := rampW_pos hC₀ (3 * k - 1)
      have hw3 := rampW_pos hC₀ (3 * k)
      have hP := plateauP_pos hC₀ hk1
      have hL := cycleL_pos hC₀ hk1
      have hTk := cycleT_eq_T'_add_L (C₀ := C₀) hk1
      have hbp3w := bp3_add_rampW C₀ k
      by_cases hlt1 : t < bp1 C₀ k
      · refine ⟨k, hk1, Or.inl ?_⟩
        have hlo : (if k = 1 then 0 else cycleT' C₀ (k - 1)) < t := by
          split_ifs with h
          · linarith [cycleT_pos hC₀ 0]
          · have hk' : 1 ≤ k - 1 := by omega
            have hT'lt : cycleT' C₀ (k - 1) < cycleT C₀ (k - 1) := by
              rw [cycleT_eq_T'_add_L (C₀ := C₀) hk']; linarith [cycleL_pos hC₀ hk']
            linarith
        filter_upwards [Ioo_mem_nhds hlo hlt1] with s hs
        exact cyclePsi_eq_ramp1_on hC₀ hk1 hs.1 hs.2
      · push Not at hlt1
        by_cases hlt3 : t < bp3 C₀ k
        · refine ⟨k, hk1, Or.inr (Or.inl ?_)⟩
          have hlo : bp0 C₀ k < t := by unfold bp1 at hlt1; linarith
          filter_upwards [Ioo_mem_nhds hlo hlt3] with s hs
          exact cyclePsi_eq_ramp2_on hC₀ hk1 hs.1 hs.2
        · push Not at hlt3
          by_cases hltT : t < cycleT C₀ k
          · refine ⟨k, hk1, Or.inr (Or.inr ?_)⟩
            have hlo : bp2 C₀ k < t := by unfold bp3 at hlt3; linarith
            filter_upwards [Ioo_mem_nhds hlo hltT] with s hs
            exact cyclePsi_eq_ramp3_on hC₀ hk1 hs.1 hs.2
          · have hEqT : t = cycleT C₀ k := le_antisymm hTle (not_lt.mp hltT)
            refine ⟨k + 1, by omega, Or.inl ?_⟩
            have hlo : (if k + 1 = 1 then 0 else cycleT' C₀ (k + 1 - 1)) < t := by
              have hne : k + 1 ≠ 1 := by omega
              simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
              linarith
            have hhi : t < bp1 C₀ (k + 1) := by
              unfold bp1 bp0; simp only [Nat.add_sub_cancel]
              have hw := rampW_pos hC₀ (3 * (k + 1) - 2)
              have hP1 := plateauP_pos hC₀ (show 1 ≤ k + 1 by omega)
              linarith
            filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
            exact cyclePsi_eq_ramp1_on hC₀ (by omega) hs.1 hs.2

/-! ### Part 4: Smoothness, Derivative Bounds, and Midpoints of `cyclePhi` -/

lemma contDiff_cyclePsi {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ContDiff ℝ (⊤ : ℕ∞) (cyclePsi umin vmin vplus umax C₀ hC₀) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases le_or_gt 0 t with ht | ht
  · rcases cyclePsi_local_nonneg (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀ ht with
      hC | ⟨k, _, h1 | h2 | h3⟩
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq hC
    · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h1
    · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h2
    · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h3
  · have hNeg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => cyclePsi umin vmin vplus umax C₀ hC₀ (-s)) t := by
      have hPos : ContDiffAt ℝ (⊤ : ℕ∞) (cyclePsi umin vmin vplus umax C₀ hC₀) (-t) := by
        rcases cyclePsi_local_nonneg (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax)
          hC₀ (by linarith : 0 ≤ -t) with hC | ⟨k, _, h1 | h2 | h3⟩
        · exact contDiff_const.contDiffAt.congr_of_eventuallyEq hC
        · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h1
        · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h2
        · exact (contDiff_rampFn _ _ _ _).contDiffAt.congr_of_eventuallyEq h3
      exact hPos.comp t contDiff_neg.contDiffAt
    refine hNeg.congr_of_eventuallyEq ?_
    filter_upwards with s
    exact (cyclePsi_even umin vmin vplus umax C₀ hC₀ s).symm

lemma hasDerivAt_cyclePhi {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) (t : ℝ) :
    HasDerivAt (cyclePhi umin vmin vplus umax C₀ hC₀)
      (cyclePsi umin vmin vplus umax C₀ hC₀ t) t := by
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hCont.intervalIntegrable 0 t) (hCont.stronglyMeasurableAtFilter _ _) hCont.continuousAt

lemma deriv_cyclePhi {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    deriv (cyclePhi umin vmin vplus umax C₀ hC₀) = cyclePsi umin vmin vplus umax C₀ hC₀ :=
  funext fun t => (hasDerivAt_cyclePhi hC₀ t).deriv

lemma contDiff_cyclePhi {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ContDiff ℝ (⊤ : ℕ∞) (cyclePhi umin vmin vplus umax C₀ hC₀) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_cyclePhi hC₀ t).differentiableAt, ?_⟩
  rw [deriv_cyclePhi]
  exact contDiff_cyclePsi hC₀

lemma cyclePhi_zero (umin vmin vplus umax C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    cyclePhi umin vmin vplus umax C₀ hC₀ 0 = 0 := by
  simp [cyclePhi]

lemma cyclePhi_odd (umin vmin vplus umax C₀ : ℝ) (hC₀ : 1 ≤ C₀) (t : ℝ) :
    cyclePhi umin vmin vplus umax C₀ hC₀ (-t) = -cyclePhi umin vmin vplus umax C₀ hC₀ t := by
  unfold cyclePhi
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
    (f := cyclePsi umin vmin vplus umax C₀ hC₀)
  simp only [neg_zero] at h
  have hEv : (fun x => cyclePsi umin vmin vplus umax C₀ hC₀ (-x)) =
      cyclePsi umin vmin vplus umax C₀ hC₀ := funext (cyclePsi_even umin vmin vplus umax C₀ hC₀)
  rw [hEv] at h
  rw [intervalIntegral.integral_symm (-t) 0, h]

lemma cyclePhi_strictMono {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (humin : 0 < umin) (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    StrictMono (cyclePhi umin vmin vplus umax C₀ hC₀) := by
  intro x y hxy
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  unfold cyclePhi
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) 0 x)
    (hCont.intervalIntegrable (μ := volume) x y)
  have hPos : 0 < ∫ τ in x..y, cyclePsi umin vmin vplus umax C₀ hC₀ τ :=
    intervalIntegral.integral_pos hxy hCont.continuousOn
      (fun τ _ => le_of_lt (lt_of_lt_of_le humin (cyclePsi_bounds hC₀ h1 h2 h3 τ).1))
      ⟨(x + y) / 2, ⟨by linarith, by linarith⟩,
        lt_of_lt_of_le humin (cyclePsi_bounds hC₀ h1 h2 h3 _).1⟩
  linarith

lemma iteratedDeriv_cyclePhi_succ {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) (r : ℕ) (t : ℝ) :
    iteratedDeriv (r + 1) (cyclePhi umin vmin vplus umax C₀ hC₀) t =
      iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) t := by
  rw [iteratedDeriv_succ', deriv_cyclePhi]

lemma abs_iteratedDeriv_cyclePsi_le {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax)
    {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    |iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) t| ≤
      (umax - umin) * bumpMr r / (2 * C₀) ^ r := by
  have hNonneg : ∀ s ≥ 0,
      |iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) s| ≤
        (umax - umin) * bumpMr r / (2 * C₀) ^ r := by
    intro s hs
    have hMr := bumpMr_nonneg r
    have hΔ : 0 ≤ umax - umin := by linarith
    rcases cyclePsi_local_nonneg (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀ hs with
      hC | ⟨k, hk, h1' | h2' | h3'⟩
    · rw [hC.iteratedDeriv_eq r, iteratedDeriv_const_zero_of_pos hr s, abs_zero]
      exact div_nonneg (mul_nonneg hΔ hMr) (by positivity)
    · rw [h1'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k - 2)
      have hwge := rampW_ge_two_C₀ hC₀ (show 1 ≤ 3 * k - 2 by omega)
      have hDiff : |umin - cycleV vmin vplus (k - 1)| ≤ umax - umin := by
        obtain ⟨ha, hb⟩ := cycleV_bounds h1 h2 h3 (k - 1)
        rw [abs_le]; constructor <;> linarith
      calc |iteratedDeriv r (rampFn _ (rampW C₀ (3 * k - 2)) _ _) s|
          ≤ |umin - cycleV vmin vplus (k - 1)| * bumpMr r / (rampW C₀ (3 * k - 2)) ^ r :=
            abs_iteratedDeriv_rampFn_le hw hr s
        _ ≤ (umax - umin) * bumpMr r / (2 * C₀) ^ r := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hDiff hMr)
              (by positivity) (pow_le_pow_left₀ (by linarith) hwge r)
    · rw [h2'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k - 1)
      have hwge := rampW_ge_two_C₀ hC₀ (show 1 ≤ 3 * k - 1 by omega)
      have hDiff : |umax - umin| = umax - umin := abs_of_nonneg hΔ
      calc |iteratedDeriv r (rampFn _ (rampW C₀ (3 * k - 1)) _ _) s|
          ≤ |umax - umin| * bumpMr r / (rampW C₀ (3 * k - 1)) ^ r :=
            abs_iteratedDeriv_rampFn_le hw hr s
        _ ≤ (umax - umin) * bumpMr r / (2 * C₀) ^ r := by
            rw [hDiff]
            apply div_le_div₀ (by positivity) le_rfl (by positivity)
              (pow_le_pow_left₀ (by linarith) hwge r)
    · rw [h3'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k)
      have hwge := rampW_ge_two_C₀ hC₀ (show 1 ≤ 3 * k by omega)
      have hDiff : |cycleV vmin vplus k - umax| ≤ umax - umin := by
        obtain ⟨ha, hb⟩ := cycleV_bounds h1 h2 h3 k
        rw [abs_le]; constructor <;> linarith
      calc |iteratedDeriv r (rampFn _ (rampW C₀ (3 * k)) _ _) s|
          ≤ |cycleV vmin vplus k - umax| * bumpMr r / (rampW C₀ (3 * k)) ^ r :=
            abs_iteratedDeriv_rampFn_le hw hr s
        _ ≤ (umax - umin) * bumpMr r / (2 * C₀) ^ r := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hDiff hMr)
              (by positivity) (pow_le_pow_left₀ (by linarith) hwge r)
  rcases le_or_gt 0 t with ht | ht
  · exact hNonneg t ht
  · have hEq : (fun s => cyclePsi umin vmin vplus umax C₀ hC₀ (-s)) =
        cyclePsi umin vmin vplus umax C₀ hC₀ :=
      funext (cyclePsi_even umin vmin vplus umax C₀ hC₀)
    have hNeg := iteratedDeriv_comp_neg r (cyclePsi umin vmin vplus umax C₀ hC₀) t
    rw [hEq] at hNeg
    rw [hNeg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hNonneg (-t) (by linarith)

/-- Midpoint sequence `R_j = T'_{2(j+1)} + L_{2(j+1)} / 2` where `φ'(±R_j) = vplus`, `φ''(±R_j) = 0`. -/
noncomputable def midpointSeq (C₀ : ℝ) (j : ℕ) : ℝ :=
  cycleT' C₀ (2 * (j + 1)) + cycleL C₀ (2 * (j + 1)) / 2

lemma midpointSeq_props {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    Tendsto (midpointSeq C₀) atTop atTop ∧
    ∀ j : ℕ,
      deriv (cyclePhi umin vmin vplus umax C₀ hC₀) (midpointSeq C₀ j) = vplus ∧
      deriv (cyclePhi umin vmin vplus umax C₀ hC₀) (-(midpointSeq C₀ j)) = vplus ∧
      iteratedDeriv 2 (cyclePhi umin vmin vplus umax C₀ hC₀) (midpointSeq C₀ j) = 0 ∧
      iteratedDeriv 2 (cyclePhi umin vmin vplus umax C₀ hC₀) (-(midpointSeq C₀ j)) = 0 := by
  constructor
  · have hge : ∀ j : ℕ, cycleT C₀ (2 * j + 1) ≤ midpointSeq C₀ j := by
      intro j
      unfold midpointSeq cycleT'
      have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [h1]
      have hE := excursionE_pos hC₀ (show 1 ≤ 2 * (j + 1) by omega)
      have hL := cycleL_pos hC₀ (show 1 ≤ 2 * (j + 1) by omega)
      linarith
    exact tendsto_atTop_mono hge ((tendsto_cycleT hC₀).comp
      (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2 * j + 1 by omega) tendsto_id))
  · intro j
    set k := 2 * (j + 1)
    have hk : 1 ≤ k := by omega
    have hL := cycleL_pos hC₀ hk
    have hTk := cycleT_eq_T'_add_L (C₀ := C₀) hk
    have hv : cycleV vmin vplus k = vplus := by
      unfold cycleV
      have h1 : k ≠ 0 := by omega
      have h2 : k % 2 ≠ 1 := by omega
      simp [h1, h2]
    have hEvPos : cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 (midpointSeq C₀ j)] (fun _ => vplus) := by
      have hmem : Ioo (cycleT' C₀ k) (cycleT C₀ k) ∈ 𝓝 (midpointSeq C₀ j) :=
        Ioo_mem_nhds (by unfold midpointSeq; linarith) (by unfold midpointSeq; linarith)
      filter_upwards [hmem] with s hs
      rw [cyclePsi_eq_main_on hC₀ hk hs.1 (le_of_lt hs.2), hv]
    have hEvNeg : cyclePsi umin vmin vplus umax C₀ hC₀ =ᶠ[𝓝 (-(midpointSeq C₀ j))] (fun _ => vplus) := by
      have hmem : Ioo (-(cycleT C₀ k)) (-(cycleT' C₀ k)) ∈ 𝓝 (-(midpointSeq C₀ j)) :=
        Ioo_mem_nhds (by unfold midpointSeq; linarith) (by unfold midpointSeq; linarith)
      filter_upwards [hmem] with s hs
      rw [← cyclePsi_even, cyclePsi_eq_main_on hC₀ hk (by linarith [hs.2]) (by linarith [hs.1]), hv]
    have h1 := hEvPos.self_of_nhds
    have h2 := hEvNeg.self_of_nhds
    have hd1 : iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) (midpointSeq C₀ j) = 0 := by
      rw [hEvPos.iteratedDeriv_eq 1]; simp [iteratedDeriv_succ]
    have hd2 : iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) (-(midpointSeq C₀ j)) = 0 := by
      rw [hEvNeg.iteratedDeriv_eq 1]; simp [iteratedDeriv_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [deriv_cyclePhi]; exact h1
    · rw [deriv_cyclePhi]; exact h2
    · rw [iteratedDeriv_cyclePhi_succ hC₀ 1]; exact hd1
    · rw [iteratedDeriv_cyclePhi_succ hC₀ 1]; exact hd2

/-! ### Part 5: Total Ramp Variation Integrals (`∫ |φ'''|` and `∫ (φ'')²`) -/

/-- Left endpoint of the `j`-th positive ramp (`j ≥ 1`). -/
def rampStart (C₀ : ℝ) (j : ℕ) : ℝ :=
  let k := (j + 2) / 3
  if j % 3 = 1 then cycleT C₀ (k - 1)
  else if j % 3 = 2 then bp1 C₀ k
  else bp3 C₀ k

/-- Symmetric open ramp pair `±(a_j, a_j + W_j)`. -/
def rampSymm (C₀ : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (rampStart C₀ j) (rampStart C₀ j + rampW C₀ j) ∪
  Ioo (-(rampStart C₀ j + rampW C₀ j)) (-(rampStart C₀ j))

lemma measurableSet_rampSymm (C₀ : ℝ) (j : ℕ) : MeasurableSet (rampSymm C₀ j) :=
  measurableSet_Ioo.union measurableSet_Ioo

lemma neg_mem_rampSymm_iff (C₀ : ℝ) (j : ℕ) (t : ℝ) :
    -t ∈ rampSymm C₀ j ↔ t ∈ rampSymm C₀ j := by
  simp only [rampSymm, mem_union, mem_Ioo]
  constructor <;> (rintro (⟨a, b⟩ | ⟨a, b⟩); exact Or.inr ⟨by linarith, by linarith⟩; exact Or.inl ⟨by linarith, by linarith⟩)

/-- Every point `t ∈ ℝ` where `iteratedDeriv r cyclePsi t ≠ 0` lies in some `rampSymm C₀ (j + 1)`
with `|iteratedDeriv r cyclePsi t| ≤ Δ * M_r / W_{j+1}^r`. -/
lemma iteratedDeriv_cyclePsi_ramp_witness {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax)
    {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) t = 0 ∨
    ∃ j : ℕ, t ∈ rampSymm C₀ (j + 1) ∧
      |iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) t| ≤
        (umax - umin) * bumpMr r / (rampW C₀ (j + 1)) ^ r := by
  have hNonneg : ∀ s ≥ 0,
      iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) s = 0 ∨
      ∃ j : ℕ, s ∈ rampSymm C₀ (j + 1) ∧
        |iteratedDeriv r (cyclePsi umin vmin vplus umax C₀ hC₀) s| ≤
          (umax - umin) * bumpMr r / (rampW C₀ (j + 1)) ^ r := by
    intro s hs
    rcases cyclePsi_local_nonneg (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀ hs with
      hC | ⟨k, hk, h1' | h2' | h3'⟩
    · left
      rw [hC.iteratedDeriv_eq r]
      exact iteratedDeriv_const_zero_of_pos hr s
    · rw [h1'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k - 2)
      by_cases hmem : s ∈ Ioo (cycleT C₀ (k - 1)) (cycleT C₀ (k - 1) + rampW C₀ (3 * k - 2))
      · right
        refine ⟨3 * k - 3, ?_, ?_⟩
        · have hj1 : 3 * k - 3 + 1 = 3 * k - 2 := by omega
          have hStart : rampStart C₀ (3 * k - 3 + 1) = cycleT C₀ (k - 1) := by
            unfold rampStart; rw [hj1]
            have hmod : (3 * k - 2) % 3 = 1 := by omega
            have hdiv : (3 * k - 2 + 2) / 3 = k := by omega
            simp [hmod, hdiv]
          exact Or.inl (by rwa [hStart, hj1])
        · have hj1 : 3 * k - 3 + 1 = 3 * k - 2 := by omega
          have hDiff : |umin - cycleV vmin vplus (k - 1)| ≤ umax - umin := by
            obtain ⟨ha, hb⟩ := cycleV_bounds h1 h2 h3 (k - 1); rw [abs_le]; constructor <;> linarith
          rw [hj1]
          exact le_trans (abs_iteratedDeriv_rampFn_le hw hr s)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDiff (bumpMr_nonneg r)) (by positivity))
      · left; exact iteratedDeriv_rampFn_eq_zero_of_not_mem hw hr hmem
    · rw [h2'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k - 1)
      by_cases hmem : s ∈ Ioo (bp1 C₀ k) (bp1 C₀ k + rampW C₀ (3 * k - 1))
      · right
        refine ⟨3 * k - 2, ?_, ?_⟩
        · have hj1 : 3 * k - 2 + 1 = 3 * k - 1 := by omega
          have hStart : rampStart C₀ (3 * k - 2 + 1) = bp1 C₀ k := by
            unfold rampStart; rw [hj1]
            have hmod : (3 * k - 1) % 3 = 2 := by omega
            have hdiv : (3 * k - 1 + 2) / 3 = k := by omega
            simp [hmod, hdiv]
          exact Or.inl (by rwa [hStart, hj1])
        · have hj1 : 3 * k - 2 + 1 = 3 * k - 1 := by omega
          have hDiff : |umax - umin| = umax - umin := abs_of_nonneg (by linarith)
          rw [hj1, ← hDiff]
          exact abs_iteratedDeriv_rampFn_le hw hr s
      · left; exact iteratedDeriv_rampFn_eq_zero_of_not_mem hw hr hmem
    · rw [h3'.iteratedDeriv_eq r]
      have hw := rampW_pos hC₀ (3 * k)
      by_cases hmem : s ∈ Ioo (bp3 C₀ k) (bp3 C₀ k + rampW C₀ (3 * k))
      · right
        refine ⟨3 * k - 1, ?_, ?_⟩
        · have hj1 : 3 * k - 1 + 1 = 3 * k := by omega
          have hStart : rampStart C₀ (3 * k - 1 + 1) = bp3 C₀ k := by
            unfold rampStart; rw [hj1]
            have hmod : (3 * k) % 3 = 0 := by omega
            have hdiv : (3 * k + 2) / 3 = k := by omega
            simp [hmod, hdiv]
          exact Or.inl (by rwa [hStart, hj1])
        · have hj1 : 3 * k - 1 + 1 = 3 * k := by omega
          have hDiff : |cycleV vmin vplus k - umax| ≤ umax - umin := by
            obtain ⟨ha, hb⟩ := cycleV_bounds h1 h2 h3 k; rw [abs_le]; constructor <;> linarith
          rw [hj1]
          exact le_trans (abs_iteratedDeriv_rampFn_le hw hr s)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDiff (bumpMr_nonneg r)) (by positivity))
      · left; exact iteratedDeriv_rampFn_eq_zero_of_not_mem hw hr hmem
  rcases le_or_gt 0 t with ht | ht
  · exact hNonneg t ht
  · have hEq : (fun s => cyclePsi umin vmin vplus umax C₀ hC₀ (-s)) =
        cyclePsi umin vmin vplus umax C₀ hC₀ :=
      funext (cyclePsi_even umin vmin vplus umax C₀ hC₀)
    have hNeg := iteratedDeriv_comp_neg r (cyclePsi umin vmin vplus umax C₀ hC₀) t
    rw [hEq] at hNeg
    rcases hNonneg (-t) (by linarith) with hz | ⟨j, hmem, hle⟩
    · left; rw [hNeg, hz, smul_zero]
    · right
      refine ⟨j, (neg_mem_rampSymm_iff C₀ (j + 1) t).mp hmem, ?_⟩
      rw [hNeg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hle

lemma lintegral_rampSymm_indicator {C₀ c : ℝ} (hC₀ : 1 ≤ C₀) (j : ℕ) (hc : 0 ≤ c) :
    ∫⁻ t, (rampSymm C₀ j).indicator (fun _ => ENNReal.ofReal c) t ≤
      ENNReal.ofReal (2 * rampW C₀ j * c) := by
  have hw := rampW_pos hC₀ j
  have hle : ∀ t : ℝ,
      (rampSymm C₀ j).indicator (fun _ => ENNReal.ofReal c) t ≤
      (Ioo (rampStart C₀ j) (rampStart C₀ j + rampW C₀ j)).indicator (fun _ => ENNReal.ofReal c) t +
      (Ioo (-(rampStart C₀ j + rampW C₀ j)) (-(rampStart C₀ j))).indicator (fun _ => ENNReal.ofReal c) t := by
    intro t
    by_cases h1 : t ∈ Ioo (rampStart C₀ j) (rampStart C₀ j + rampW C₀ j)
    · rw [Set.indicator_of_mem (show t ∈ rampSymm C₀ j from Or.inl h1), Set.indicator_of_mem h1]
      exact le_self_add
    · by_cases h2 : t ∈ Ioo (-(rampStart C₀ j + rampW C₀ j)) (-(rampStart C₀ j))
      · rw [Set.indicator_of_mem (show t ∈ rampSymm C₀ j from Or.inr h2), Set.indicator_of_notMem h1,
          Set.indicator_of_mem h2, zero_add]
      · rw [Set.indicator_of_notMem (by simp only [rampSymm, mem_union, not_or]; exact ⟨h1, h2⟩)]
        exact bot_le
  calc ∫⁻ t, (rampSymm C₀ j).indicator (fun _ => ENNReal.ofReal c) t
      ≤ ∫⁻ t, ((Ioo (rampStart C₀ j) (rampStart C₀ j + rampW C₀ j)).indicator (fun _ => ENNReal.ofReal c) t +
          (Ioo (-(rampStart C₀ j + rampW C₀ j)) (-(rampStart C₀ j))).indicator (fun _ => ENNReal.ofReal c) t) :=
        lintegral_mono hle
    _ = ENNReal.ofReal c * volume (Ioo (rampStart C₀ j) (rampStart C₀ j + rampW C₀ j)) +
        ENNReal.ofReal c * volume (Ioo (-(rampStart C₀ j + rampW C₀ j)) (-(rampStart C₀ j))) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
          lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
          setLIntegral_const, setLIntegral_const]
    _ = ENNReal.ofReal (2 * rampW C₀ j * c) := by
        rw [Real.volume_Ioo, Real.volume_Ioo]
        have h1 : rampStart C₀ j + rampW C₀ j - rampStart C₀ j = rampW C₀ j := by ring
        have h2 : -rampStart C₀ j - -(rampStart C₀ j + rampW C₀ j) = rampW C₀ j := by ring
        rw [h1, h2, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma cyclePhi_int_deriv3 {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    Integrable (fun t => |iteratedDeriv 3 (cyclePhi umin vmin vplus umax C₀ hC₀) t|) ∧
    (∫ t : ℝ, |iteratedDeriv 3 (cyclePhi umin vmin vplus umax C₀ hC₀) t|) ≤
      2 * (umax - umin) * bumpMr 2 / C₀ := by
  have hEq : (fun t => |iteratedDeriv 3 (cyclePhi umin vmin vplus umax C₀ hC₀) t|) =
      (fun t => |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t|) :=
    funext fun t => by rw [iteratedDeriv_cyclePhi_succ hC₀ 2 t]
  rw [hEq]
  have hCont : Continuous (fun t => |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t|) :=
    ((contDiff_cyclePsi hC₀).continuous_iteratedDeriv 2 (by simp)).abs
  have hΔ : 0 ≤ umax - umin := by linarith
  have hM2 := bumpMr_nonneg 2
  have hLint : ∫⁻ t, ENNReal.ofReal |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t| ≤
      ENNReal.ofReal (2 * (umax - umin) * bumpMr 2 / C₀) := by
    calc ∫⁻ t, ENNReal.ofReal |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t|
        ≤ ∫⁻ t, ∑' j : ℕ, (rampSymm C₀ (j + 1)).indicator
            (fun _ => ENNReal.ofReal ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2)) t := by
          refine lintegral_mono fun t => ?_
          rcases iteratedDeriv_cyclePsi_ramp_witness hC₀ h1 h2 h3 (r := 2) (by omega) t with
            hz | ⟨j, hmem, hle⟩
          · rw [hz, abs_zero, ENNReal.ofReal_zero]; exact bot_le
          · calc ENNReal.ofReal |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t|
                ≤ ENNReal.ofReal ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hle
              _ = (rampSymm C₀ (j + 1)).indicator
                    (fun _ => ENNReal.ofReal ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2)) t := by
                  rw [Set.indicator_of_mem hmem]
              _ ≤ _ := ENNReal.le_tsum (f := fun i : ℕ => (rampSymm C₀ (i + 1)).indicator
                    (fun _ => ENNReal.ofReal ((umax - umin) * bumpMr 2 / (rampW C₀ (i + 1)) ^ 2)) t) j
      _ = ∑' j : ℕ, ∫⁻ t, (rampSymm C₀ (j + 1)).indicator
            (fun _ => ENNReal.ofReal ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2)) t :=
          lintegral_tsum fun j => (measurable_const.indicator (measurableSet_rampSymm C₀ (j + 1))).aemeasurable
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * rampW C₀ (j + 1) * ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2)) :=
          ENNReal.tsum_le_tsum fun j =>
            lintegral_rampSymm_indicator hC₀ (j + 1) (by have := rampW_pos hC₀ (j + 1); positivity)
      _ = ENNReal.ofReal (2 * (umax - umin) * bumpMr 2 / C₀) := by
          have hTerm : ∀ j : ℕ,
              2 * rampW C₀ (j + 1) * ((umax - umin) * bumpMr 2 / (rampW C₀ (j + 1)) ^ 2) =
                ((umax - umin) * bumpMr 2 / C₀) * (1 / 2 : ℝ) ^ j := by
            intro j; unfold rampW
            have hC0 : C₀ ≠ 0 := by linarith
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            rw [pow_succ, one_div, inv_pow]; field_simp [hC0, h2j]
          simp_rw [hTerm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
          congr 1; ring
  have hInt : Integrable (fun t => |iteratedDeriv 2 (cyclePsi umin vmin vplus umax C₀ hC₀) t|) := by
    refine ⟨hCont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    exact lt_of_le_of_lt hLint ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hCont.aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLint
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

lemma cyclePhi_int_deriv2_sq {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    Integrable (fun t => (iteratedDeriv 2 (cyclePhi umin vmin vplus umax C₀ hC₀) t) ^ 2) ∧
    (∫ t : ℝ, (iteratedDeriv 2 (cyclePhi umin vmin vplus umax C₀ hC₀) t) ^ 2) ≤
      2 * (umax - umin) ^ 2 * (bumpMr 1) ^ 2 / C₀ := by
  have hEq : (fun t => (iteratedDeriv 2 (cyclePhi umin vmin vplus umax C₀ hC₀) t) ^ 2) =
      (fun t => (iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2) :=
    funext fun t => by rw [iteratedDeriv_cyclePhi_succ hC₀ 1 t]
  rw [hEq]
  have hCont : Continuous (fun t => (iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2) :=
    ((contDiff_cyclePsi hC₀).continuous_iteratedDeriv 1 (by simp)).pow 2
  have hΔ : 0 ≤ umax - umin := by linarith
  have hM1 := bumpMr_nonneg 1
  have hLint : ∫⁻ t, ENNReal.ofReal ((iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2) ≤
      ENNReal.ofReal (2 * (umax - umin) ^ 2 * (bumpMr 1) ^ 2 / C₀) := by
    calc ∫⁻ t, ENNReal.ofReal ((iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2)
        ≤ ∫⁻ t, ∑' j : ℕ, (rampSymm C₀ (j + 1)).indicator
            (fun _ => ENNReal.ofReal (((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2)) t := by
          refine lintegral_mono fun t => ?_
          rcases iteratedDeriv_cyclePsi_ramp_witness hC₀ h1 h2 h3 (r := 1) le_rfl t with
            hz | ⟨j, hmem, hle⟩
          · rw [hz, sq, mul_zero, ENNReal.ofReal_zero]; exact bot_le
          · simp only [pow_one] at hle
            have hsq : (iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2 ≤
                ((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            calc ENNReal.ofReal ((iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2)
                ≤ ENNReal.ofReal (((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hsq
              _ = (rampSymm C₀ (j + 1)).indicator
                    (fun _ => ENNReal.ofReal (((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2)) t := by
                  rw [Set.indicator_of_mem hmem]
              _ ≤ _ := ENNReal.le_tsum (f := fun i : ℕ => (rampSymm C₀ (i + 1)).indicator
                    (fun _ => ENNReal.ofReal (((umax - umin) * bumpMr 1 / rampW C₀ (i + 1)) ^ 2)) t) j
      _ = ∑' j : ℕ, ∫⁻ t, (rampSymm C₀ (j + 1)).indicator
            (fun _ => ENNReal.ofReal (((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2)) t :=
          lintegral_tsum fun j => (measurable_const.indicator (measurableSet_rampSymm C₀ (j + 1))).aemeasurable
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * rampW C₀ (j + 1) * ((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2) :=
          ENNReal.tsum_le_tsum fun j => lintegral_rampSymm_indicator hC₀ (j + 1) (sq_nonneg _)
      _ = ENNReal.ofReal (2 * (umax - umin) ^ 2 * (bumpMr 1) ^ 2 / C₀) := by
          have hTerm : ∀ j : ℕ,
              2 * rampW C₀ (j + 1) * ((umax - umin) * bumpMr 1 / rampW C₀ (j + 1)) ^ 2 =
                ((umax - umin) ^ 2 * (bumpMr 1) ^ 2 / C₀) * (1 / 2 : ℝ) ^ j := by
            intro j; unfold rampW
            have hC0 : C₀ ≠ 0 := by linarith
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            rw [pow_succ, one_div, inv_pow, div_pow, mul_pow, mul_pow]
            field_simp [hC0, h2j]
          simp_rw [hTerm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
          congr 1; ring
  have hInt : Integrable (fun t => (iteratedDeriv 1 (cyclePsi umin vmin vplus umax C₀ hC₀) t) ^ 2) := by
    refine ⟨hCont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hLint ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hCont.aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLint
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end Lane1
end KLLevelZero
end
