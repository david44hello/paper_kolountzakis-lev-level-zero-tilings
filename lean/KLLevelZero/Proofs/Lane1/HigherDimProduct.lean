/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import KLLevelZero.Defs.HigherDim
public import KLLevelZero.Defs.SpectralObjects

/-!
# Higher-Dimensional Product Lattices, Density Spectra, Perturbation Invariance, and Tiling Obstruction (Theorem 4, Part 1 & Helpers)

Proves all higher-dimensional product and perturbation results for `d ≥ 2`:
1. `prodPoint_uniformlyDiscreteRd`, `prodPoint_relativelyDenseRd`, `prodPoint_boundedDensityRd`
2. `perturbed_prod_spectra_eq` (uniformly discrete, relatively dense, bounded density, and `O(R⁻¹)`
   ball-packing boundary-shell invariance of `beurlingSpectrumRd` and `symSpectrumRd` for both
   `K = .cube` and `K = .ball`)
3. `prodPoint_fourierVanishesOnRd` (Fubini slice reduction to `FourierVanishesOn1D`)
4. `prodPoint_spectra_cube_and_ball` (cube product counting + bounded `u`-layer-cake DCT for balls)
5. `prodPoint_no_nonzero_tiling` (cube Fubini non-existence of nonzero-level `L¹(ℝ^d)` tilings)
-/

@[expose] public section

namespace KLLevelZero.Lane1

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform RealInnerProductSpace

/-! ### Section 1: Geometry, Volume, and Disjoint-Ball Shell Packing in `Euc d` -/

/-- The `d`-dimensional volume constant `C_K`: `2^d` for `.cube`, `vol(B_d(0, 1))` for `.ball`. -/
noncomputable def windowConst (d : ℕ) (K : WindowShape) : ℝ :=
  match K with
  | .cube => (2 : ℝ) ^ d
  | .ball => (volume (Metric.ball (0 : Euc d) 1)).toReal

lemma windowConst_pos {d : ℕ} (_hd : 1 ≤ d) (K : WindowShape) : 0 < windowConst d K := by
  cases K with
  | cube => dsimp [windowConst]; positivity
  | ball =>
    dsimp [windowConst]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one).ne'
      (measure_ball_lt_top.ne)

lemma measurableSet_windowSet (d : ℕ) (K : WindowShape) (x : Euc d) (R : ℝ) :
    MeasurableSet (windowSet d K x R) := by
  cases K with
  | cube =>
    have hEq : windowSet d .cube x R =
        ⋂ i : Fin d, {y : Euc d | |y i - x i| ≤ R} := by
      ext y; simp [windowSet]
    rw [hEq]
    refine MeasurableSet.iInter fun i => ?_
    have hc : Continuous (fun y : Euc d => |y i - x i|) :=
      ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
    exact measurableSet_le hc.measurable measurable_const
  | ball =>
    exact measurableSet_ball

lemma measurableSet_unitCube (d : ℕ) (x : Euc d) : MeasurableSet (unitCube d x) := by
  have hEq : unitCube d x = ⋂ i : Fin d, {y : Euc d | x i ≤ y i ∧ y i < x i + 1} := by
    ext y; simp [unitCube]
  rw [hEq]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous (fun y : Euc d => y i) := (EuclideanSpace.proj i).continuous
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_lt hc.measurable measurable_const)

lemma volume_windowSet_cube (d : ℕ) (x : Euc d) {R : ℝ} (hR : 0 ≤ R) :
    volume (windowSet d .cube x R) = ENNReal.ofReal ((2 * R) ^ d) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) ⁻¹' windowSet d .cube x R =
      Set.univ.pi (fun i : Fin d => Icc (x i - R) (x i + R)) := by
    ext f
    simp only [mem_preimage, windowSet, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_windowSet d .cube x R).nullMeasurableSet, hpre]
  change Measure.pi (fun _ : Fin d => volume) (Set.univ.pi (fun i : Fin d => Icc (x i - R) (x i + R))) = _
  rw [Measure.pi_pi]
  have hfac : ∀ i : Fin d, volume (Icc (x i - R) (x i + R)) = ENNReal.ofReal (2 * R) := fun i => by
    rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

lemma volume_windowSet_ball {d : ℕ} (hd : 1 ≤ d) (x : Euc d) {R : ℝ} (hR : 0 ≤ R) :
    volume (windowSet d .ball x R) = ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : Euc d) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  change volume (Metric.ball x R) = _
  rw [Measure.addHaar_ball volume x hR, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR]

lemma volume_windowSet_toReal {d : ℕ} (hd : 1 ≤ d) (K : WindowShape) (x : Euc d) {R : ℝ} (hR : 0 ≤ R) :
    (volume (windowSet d K x R)).toReal = windowConst d K * R ^ d := by
  cases K with
  | cube =>
    rw [volume_windowSet_cube d x hR, ENNReal.toReal_ofReal (by positivity), windowConst, mul_pow]
  | ball =>
    rw [volume_windowSet_ball hd x hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      windowConst, mul_comm]

lemma volume_unitCube (d : ℕ) (x : Euc d) : volume (unitCube d x) = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) ⁻¹' unitCube d x =
      Set.univ.pi (fun i : Fin d => Ico (x i) (x i + 1)) := by
    ext f; simp [unitCube]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_unitCube d x).nullMeasurableSet, hpre]
  change Measure.pi (fun _ : Fin d => volume) (Set.univ.pi (fun i : Fin d => Ico (x i) (x i + 1))) = 1
  rw [Measure.pi_pi]
  have hfac : ∀ i : Fin d, volume (Ico (x i) (x i + 1)) = 1 := fun i => by
    rw [Real.volume_Ico]; norm_num
  simp [hfac]

lemma coord_abs_sub_le_dist {d : ℕ} (y x : Euc d) (i : Fin d) : |y i - x i| ≤ dist y x := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (y - x) i
  simpa [Real.norm_eq_abs] using h

lemma norm_le_sqrt_mul_max_coord {d : ℕ} (v : Euc d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin d, |v i| ≤ B) : ‖v‖ ≤ Real.sqrt (d : ℝ) * B := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin d, ‖v i‖ ^ 2) ≤ (d : ℝ) * B ^ 2 := by
    calc (∑ i : Fin d, ‖v i‖ ^ 2)
        ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using h i) 2
      _ = (d : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * B := by rw [Real.sqrt_sq hB]

lemma windowSet_mono {d : ℕ} (K : WindowShape) (x : Euc d) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    windowSet d K x r₁ ⊆ windowSet d K x r₂ := by
  cases K with
  | cube => intro y hy i; exact (hy i).trans h
  | ball => exact Metric.ball_subset_ball h

lemma ball_subset_windowSet_expand {d : ℕ} (K : WindowShape) (x p : Euc d) {r s : ℝ}
    (hp : p ∈ windowSet d K x r) (_hs : 0 < s) :
    Metric.ball p s ⊆ windowSet d K x (r + s) := by
  intro y hy
  cases K with
  | cube =>
    intro i
    have h1 : |y i - p i| < s := lt_of_le_of_lt (coord_abs_sub_le_dist y p i) (Metric.mem_ball.mp hy)
    have h2 : |p i - x i| ≤ r := hp i
    have htri : |y i - x i| ≤ |y i - p i| + |p i - x i| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y i - p i) (p i - x i)
    linarith
  | ball =>
    rw [windowSet, Metric.mem_ball] at hp ⊢
    exact lt_of_le_of_lt (dist_triangle y p x) (by linarith [Metric.mem_ball.mp hy])

lemma ball_disjoint_windowSet_shrink {d : ℕ} (K : WindowShape) (x p : Euc d) {r s : ℝ}
    (hp : p ∉ windowSet d K x r) (_hs : 0 < s) :
    Disjoint (Metric.ball p s) (windowSet d K x (r - s)) := by
  rw [Set.disjoint_left]
  intro y hyB hyW
  apply hp
  cases K with
  | cube =>
    intro i
    have h1 : |p i - y i| < s := by
      rw [abs_sub_comm]; exact lt_of_le_of_lt (coord_abs_sub_le_dist y p i) (Metric.mem_ball.mp hyB)
    have h2 : |y i - x i| ≤ r - s := hyW i
    have htri : |p i - x i| ≤ |p i - y i| + |y i - x i| := by
      simpa [sub_add_sub_cancel] using abs_add_le (p i - y i) (y i - x i)
    linarith
  | ball =>
    rw [windowSet, Metric.mem_ball] at hyW ⊢
    have h1 : dist p y < s := by rw [dist_comm]; exact Metric.mem_ball.mp hyB
    exact lt_of_le_of_lt (dist_triangle p y x) (by linarith)

/-- Universal disjoint-ball packing bound for any uniformly discrete `Λ ⊂ ℝ^d` (separation `s₀ > 0`):
both finiteness of `Λ ∩ windowSet d K x R` and the shell cardinality bound
`#(Λ ∩ (W(x, r₂) \ W(x, r₁))) ≤ (windowConst d K / vol(B(0, s₀/2))) * ((r₂ + s₀/2)^d - (r₁ - s₀/2)^d)`. -/
lemma ball_packing_window_and_shell {d : ℕ} (hd : 1 ≤ d) {Λ : Set (Euc d)} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hSep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → s₀ ≤ dist x y)
    (K : WindowShape) (x : Euc d) :
    (∀ R : ℝ, (Λ ∩ windowSet d K x R).Finite) ∧
    (∀ r₁ r₂ : ℝ, s₀ / 2 ≤ r₁ → r₁ ≤ r₂ →
      ((Λ ∩ (windowSet d K x r₂ \ windowSet d K x r₁)).ncard : ℝ) ≤
        (windowConst d K / (windowConst d .ball * (s₀ / 2) ^ d)) *
          ((r₂ + s₀ / 2) ^ d - (r₁ - s₀ / 2) ^ d)) := by
  have hs2 : 0 < s₀ / 2 := half_pos hs₀
  have hBall_vol : ∀ p : Euc d, volume (Metric.ball p (s₀ / 2)) =
      ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d) := fun p => by
    change volume (windowSet d .ball p (s₀ / 2)) = _
    rw [← volume_windowSet_toReal hd .ball p hs2.le, ENNReal.ofReal_toReal (show volume (windowSet d .ball p (s₀ / 2)) ≠ ⊤ from measure_ball_lt_top.ne)]
  have hBall_pos : 0 < windowConst d .ball * (s₀ / 2) ^ d :=
    mul_pos (windowConst_pos hd .ball) (pow_pos hs2 d)
  have hDisj : Set.PairwiseDisjoint Λ (fun p => Metric.ball p (s₀ / 2)) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro y hyp hyq
    have h1 := Metric.mem_ball.mp hyp
    have h2 := Metric.mem_ball.mp hyq
    have h3 := hSep p hp q hq hpq
    have h4 : dist p q ≤ dist p y + dist y q := dist_triangle p y q
    rw [dist_comm p y] at h4
    linarith
  have hFin : ∀ R : ℝ, (Λ ∩ windowSet d K x R).Finite := by
    intro R
    rcases lt_or_ge R 0 with hRneg | hRnn
    · have hemp : windowSet d K x R = ∅ := by
        cases K with
        | cube =>
          ext y; simp only [windowSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
          exact ⟨⟨0, by omega⟩, by linarith [abs_nonneg (y ⟨0, by omega⟩ - x ⟨0, by omega⟩)]⟩
        | ball => exact Metric.ball_eq_empty.mpr hRneg.le
      rw [hemp, inter_empty]; exact finite_empty
    · set Mmax : ℕ := Nat.ceil (windowConst d K * (R + s₀ / 2) ^ d / (windowConst d .ball * (s₀ / 2) ^ d))
      by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Mmax + 1)
      have hUsub : (⋃ p ∈ F, Metric.ball p (s₀ / 2)) ⊆ windowSet d K x (R + s₀ / 2) := by
        refine iUnion₂_subset fun p hp => ?_
        exact ball_subset_windowSet_expand K x p (hFsub hp).2 hs2
      have hmeas_sum : (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d) ≤
          volume (windowSet d K x (R + s₀ / 2)) := by
        calc (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d)
            = ∑ p ∈ F, volume (Metric.ball p (s₀ / 2)) := by
                simp_rw [hBall_vol, Finset.sum_const, nsmul_eq_mul]
          _ = volume (⋃ p ∈ F, Metric.ball p (s₀ / 2)) :=
                (measure_biUnion_finset (fun p hp q hq hpq => hDisj (hFsub hp).1 (hFsub hq).1 hpq)
                  (fun _ _ => measurableSet_ball)).symm
          _ ≤ volume (windowSet d K x (R + s₀ / 2)) := measure_mono hUsub
      have hFinVol : volume (windowSet d K x (R + s₀ / 2)) ≠ ⊤ := by
        cases K with
        | cube => rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
        | ball => exact measure_ball_lt_top.ne
      have hreal := ENNReal.toReal_mono hFinVol hmeas_sum
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hBall_pos.le,
        volume_windowSet_toReal hd K x (by linarith), hFcard] at hreal
      have hle_div : ((Mmax + 1 : ℕ) : ℝ) ≤
          windowConst d K * (R + s₀ / 2) ^ d / (windowConst d .ball * (s₀ / 2) ^ d) :=
        (le_div_iff₀ hBall_pos).mpr hreal
      have hceil := Nat.le_ceil (windowConst d K * (R + s₀ / 2) ^ d / (windowConst d .ball * (s₀ / 2) ^ d))
      push_cast at hle_div
      linarith
  refine ⟨hFin, fun r₁ r₂ hr₁ hr₁₂ => ?_⟩
  set S : Set (Euc d) := Λ ∩ (windowSet d K x r₂ \ windowSet d K x r₁)
  have hSfin : S.Finite := (hFin r₂).subset (fun p hp => ⟨hp.1, hp.2.1⟩)
  set F : Finset (Euc d) := hSfin.toFinset
  have hUsub : (⋃ p ∈ F, Metric.ball p (s₀ / 2)) ⊆
      windowSet d K x (r₂ + s₀ / 2) \ windowSet d K x (r₁ - s₀ / 2) := by
    refine iUnion₂_subset fun p hp => ?_
    have hpS : p ∈ S := hSfin.mem_toFinset.mp hp
    intro y hy
    refine ⟨ball_subset_windowSet_expand K x p hpS.2.1 hs2 hy, ?_⟩
    exact Set.disjoint_left.mp (ball_disjoint_windowSet_shrink K x p hpS.2.2 hs2) hy
  have hVol_diff : volume (windowSet d K x (r₂ + s₀ / 2) \ windowSet d K x (r₁ - s₀ / 2)) =
      volume (windowSet d K x (r₂ + s₀ / 2)) - volume (windowSet d K x (r₁ - s₀ / 2)) := by
    have hsub : windowSet d K x (r₁ - s₀ / 2) ⊆ windowSet d K x (r₂ + s₀ / 2) :=
      windowSet_mono K x (by linarith)
    have hfin1 : volume (windowSet d K x (r₁ - s₀ / 2)) ≠ ⊤ := by
      cases K with
      | cube => rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
      | ball => exact measure_ball_lt_top.ne
    exact measure_sdiff hsub (measurableSet_windowSet d K x (r₁ - s₀ / 2)).nullMeasurableSet hfin1
  have hmeas_sum : (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d) ≤
      volume (windowSet d K x (r₂ + s₀ / 2)) - volume (windowSet d K x (r₁ - s₀ / 2)) := by
    calc (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d)
        = ∑ p ∈ F, volume (Metric.ball p (s₀ / 2)) := by
            simp_rw [hBall_vol, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ p ∈ F, Metric.ball p (s₀ / 2)) :=
            (measure_biUnion_finset (fun p hp q hq hpq =>
                hDisj (hSfin.mem_toFinset.mp hp).1 (hSfin.mem_toFinset.mp hq).1 hpq)
              (fun _ _ => measurableSet_ball)).symm
      _ ≤ volume (windowSet d K x (r₂ + s₀ / 2) \ windowSet d K x (r₁ - s₀ / 2)) := measure_mono hUsub
      _ = volume (windowSet d K x (r₂ + s₀ / 2)) - volume (windowSet d K x (r₁ - s₀ / 2)) := hVol_diff
  have hFin2 : volume (windowSet d K x (r₂ + s₀ / 2)) ≠ ⊤ := by
    cases K with
    | cube => rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
    | ball => exact measure_ball_lt_top.ne
  have hFin1 : volume (windowSet d K x (r₁ - s₀ / 2)) ≠ ⊤ := by
    cases K with
    | cube => rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
    | ball => exact measure_ball_lt_top.ne
  have hSubLe : volume (windowSet d K x (r₁ - s₀ / 2)) ≤ volume (windowSet d K x (r₂ + s₀ / 2)) :=
    measure_mono (windowSet_mono K x (by linarith))
  have hreal := ENNReal.toReal_mono (ENNReal.sub_ne_top hFin2) hmeas_sum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hBall_pos.le,
    ENNReal.toReal_sub_of_le hSubLe hFin2,
    volume_windowSet_toReal hd K x (by linarith),
    volume_windowSet_toReal hd K x (by linarith)] at hreal
  rw [Set.ncard_eq_toFinset_card S hSfin]
  have hle : (F.card : ℝ) ≤ (windowConst d K * (r₂ + s₀ / 2) ^ d - windowConst d K * (r₁ - s₀ / 2) ^ d) /
      (windowConst d .ball * (s₀ / 2) ^ d) := (le_div_iff₀ hBall_pos).mpr hreal
  calc (F.card : ℝ)
      ≤ (windowConst d K * (r₂ + s₀ / 2) ^ d - windowConst d K * (r₁ - s₀ / 2) ^ d) /
          (windowConst d .ball * (s₀ / 2) ^ d) := hle
    _ = (windowConst d K / (windowConst d .ball * (s₀ / 2) ^ d)) *
          ((r₂ + s₀ / 2) ^ d - (r₁ - s₀ / 2) ^ d) := by ring

/-- Measure-preserving equivalence `Euc d ≃ᵐ (Fin d → ℝ)`. -/
noncomputable def eucPiMeasurableEquiv (d : ℕ) : Euc d ≃ᵐ (Fin d → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.volume_preserving_ofLp (Fin d)).measurable
  measurable_invFun := (PiLp.volume_preserving_toLp (Fin d)).measurable

/-- Measure-preserving splitting `Euc (m + 1) ≃ᵐ ℝ × Euc m` separating coordinate `0` from the
remaining `m` coordinates. -/
noncomputable def eucSplitEquiv (m : ℕ) : Euc (m + 1) ≃ᵐ ℝ × Euc m :=
  (eucPiMeasurableEquiv (m + 1)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (eucPiMeasurableEquiv m).symm))

lemma eucSplitEquiv_apply (m : ℕ) (x : Euc (m + 1)) :
    eucSplitEquiv m x = (x 0, WithLp.toLp 2 (fun j : Fin m => x j.succ)) := rfl

lemma eucSplitEquiv_symm_apply (m : ℕ) (p : ℝ × Euc m) :
    (eucSplitEquiv m).symm p = WithLp.toLp 2 (Fin.cons p.1 (fun j : Fin m => p.2 j)) := by
  ext i
  cases i using Fin.cases <;>
    simp [eucSplitEquiv, eucPiMeasurableEquiv, MeasurableEquiv.piFinSuccAbove] <;> rfl

lemma volume_preserving_eucSplitEquiv (m : ℕ) :
    MeasurePreserving (eucSplitEquiv m) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (eucPiMeasurableEquiv (m + 1)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (eucPiMeasurableEquiv m).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
  exact (h3.comp h2).comp h1

lemma eucSplitEquiv_norm_sq (m : ℕ) (x : Euc (m + 1)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(eucSplitEquiv m x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [eucSplitEquiv_apply, Real.norm_eq_abs, sq_abs]

lemma eucSplitEquiv_inner (m : ℕ) (x y : Euc (m + 1)) :
    ⟪x, y⟫ = x 0 * y 0 + ⟪(eucSplitEquiv m x).2, (eucSplitEquiv m y).2⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [eucSplitEquiv_apply, mul_comm]

/-! ### Section 2: Product Lattice Basic Properties & Perturbation Invariance -/

lemma prodPoint_coord_zero {d : ℕ} (hd : 1 ≤ d) (lam₁ : ℤ → ℝ) (n : Fin d → ℤ) :
    prodPoint d lam₁ n ⟨0, by omega⟩ = lam₁ (n ⟨0, by omega⟩) := by
  simp [prodPoint]

lemma prodPoint_coord_pos {d : ℕ} (lam₁ : ℤ → ℝ) (n : Fin d → ℤ) {i : Fin d} (hi : i.val ≠ 0) :
    prodPoint d lam₁ n i = (n i : ℝ) := by
  simp [prodPoint, hi]

lemma strictMono_of_pos_gaps {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    StrictMono lam₁ ∧ ∀ m n : ℤ, m ≠ n → g_min ≤ |lam₁ m - lam₁ n| := by
  have hMono : StrictMono lam₁ :=
    strictMono_int_of_lt_succ fun k => by linarith [hGap k]
  refine ⟨hMono, fun m n hmn => ?_⟩
  have hsep : ∀ p q : ℤ, p < q → g_min ≤ lam₁ q - lam₁ p := fun p q hpq => by
    have h1 := hMono.monotone (show p + 1 ≤ q by omega)
    linarith [hGap p]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hMono hlt))]; exact hsep m n hlt
  · rw [abs_of_pos (sub_pos.mpr (hMono hgt))]; exact hsep n m hgt

lemma prodPoint_dist_ge {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) {m n : Fin d → ℤ} (hmn : m ≠ n) :
    min g_min 1 ≤ dist (prodPoint d lam₁ m) (prodPoint d lam₁ n) := by
  have hDiff : ∃ i : Fin d, m i ≠ n i := by
    by_contra h; push Not at h; exact hmn (funext h)
  obtain ⟨i, hi⟩ := hDiff
  have hcoord := coord_abs_sub_le_dist (prodPoint d lam₁ m) (prodPoint d lam₁ n) i
  by_cases hi0 : i.val = 0
  · have hEq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hEq0] at hcoord hi
    rw [prodPoint_coord_zero hd, prodPoint_coord_zero hd] at hcoord
    exact (min_le_left _ _).trans (((strictMono_of_pos_gaps hg_min hGap).2 _ _ hi).trans hcoord)
  · rw [prodPoint_coord_pos _ _ hi0, prodPoint_coord_pos _ _ hi0] at hcoord
    have h1 : (1 : ℝ) ≤ |(m i : ℝ) - (n i : ℝ)| := by
      have : (1 : ℤ) ≤ |m i - n i| := Int.one_le_abs (sub_ne_zero.mpr hi)
      exact_mod_cast this
    exact (min_le_right _ _).trans (h1.trans hcoord)

/-- **Uniform discreteness of `Λ_prod = Λ₁ × ℤ^{d-1}`.** -/
theorem prodPoint_uniformlyDiscreteRd {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    UniformlyDiscreteRd d (Set.range (prodPoint d lam₁)) := by
  refine ⟨min g_min 1, lt_min hg_min zero_lt_one, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  exact prodPoint_dist_ge hd hg_min hGap (fun h => hne (congrArg _ h))

/-- **Relative density of `Λ_prod = Λ₁ × ℤ^{d-1}`.** -/
theorem prodPoint_relativelyDenseRd {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min g_max : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max) :
    RelativelyDenseRd d (Set.range (prodPoint d lam₁)) := by
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min (hGap 0).1 |>.trans_le (hGap 0).2
  have h1D_cover : ∀ t : ℝ, ∃ k : ℤ, |lam₁ k - t| ≤ g_max := by
    intro t
    have hMono : StrictMono lam₁ := (strictMono_of_pos_gaps hg_min (fun k => (hGap k).1)).1
    have hUpper : ∀ k : ℕ, lam₁ 0 + (k : ℝ) * g_min ≤ lam₁ (k : ℤ) := by
      intro k; induction k with
      | zero => simp
      | succ m ih => push_cast; linarith [(hGap (m : ℤ)).1]
    have hLower : ∀ k : ℕ, lam₁ (-(k : ℤ)) ≤ lam₁ 0 - (k : ℝ) * g_min := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        have hstep := (hGap (-((m + 1 : ℕ) : ℤ))).1
        have heq : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
        rw [heq] at hstep; push_cast at hstep ⊢; linarith
    -- Find largest k₀ with lam₁ k₀ ≤ t
    set N : ℕ := Nat.ceil ((|t - lam₁ 0| + 1) / g_min) + 1
    have hN_ge : (|t - lam₁ 0| + 1) / g_min ≤ (N : ℝ) := by
      have := Nat.le_ceil ((|t - lam₁ 0| + 1) / g_min); dsimp [N]; push_cast; linarith
    have hN_mul : |t - lam₁ 0| + 1 ≤ (N : ℝ) * g_min := (div_le_iff₀ hg_min).mp hN_ge
    have hlo : lam₁ (-(N : ℤ)) ≤ t := by
      have := hLower N; linarith [neg_abs_le (t - lam₁ 0)]
    have hhi : t < lam₁ (N : ℤ) := by
      have := hUpper N; linarith [le_abs_self (t - lam₁ 0)]
    set F : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k => lam₁ k ≤ t)
    have hFne : F.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo⟩⟩
    set k₀ := F.max' hFne
    have hk₀_mem := Finset.mem_filter.mp (F.max'_mem hFne)
    have hk₀_le : lam₁ k₀ ≤ t := hk₀_mem.2
    have hk₀_ltN : k₀ < (N : ℤ) := by
      by_contra hge; push Not at hge
      have h1 : lam₁ (N : ℤ) ≤ lam₁ k₀ := hMono.monotone hge
      linarith
    have hk₀_succ_gt : t < lam₁ (k₀ + 1) := by
      by_contra hle; push Not at hle
      have hmem : k₀ + 1 ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk₀_mem.1).1; omega, by omega⟩, hle⟩
      have := F.le_max' (k₀ + 1) hmem
      omega
    exact ⟨k₀, abs_le.mpr ⟨by linarith [(hGap k₀).2], by linarith⟩⟩
  refine ⟨Real.sqrt (d : ℝ) * max g_max 1 + 1, by positivity, fun x => ?_⟩
  obtain ⟨k₀, hk₀⟩ := h1D_cover (x ⟨0, by omega⟩)
  let n : Fin d → ℤ := fun i => if i.val = 0 then k₀ else Int.floor (x i)
  refine ⟨prodPoint d lam₁ n, ⟨n, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hcoord : ∀ i : Fin d, |(prodPoint d lam₁ n - x) i| ≤ max g_max 1 := by
    intro i
    change |prodPoint d lam₁ n i - x i| ≤ max g_max 1
    by_cases hi0 : i.val = 0
    · have hEq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hEq0]
      simp only [prodPoint_coord_zero hd, n, ↓reduceIte]
      exact hk₀.trans (le_max_left _ _)
    · simp only [prodPoint_coord_pos _ _ hi0, n, hi0, ↓reduceIte]
      have h1 := Int.floor_le (x i)
      have h2 := Int.lt_floor_add_one (x i)
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)
  exact lt_of_le_of_lt (norm_le_sqrt_mul_max_coord _ (by positivity) hcoord) (lt_add_one _)

/-- **Bounded density of `Λ_prod = Λ₁ × ℤ^{d-1}`.** -/
theorem prodPoint_boundedDensityRd {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    BoundedDensityRd d (Set.range (prodPoint d lam₁)) := by
  obtain ⟨s₀, hs₀, hSep⟩ := prodPoint_uniformlyDiscreteRd hd hg_min hGap
  have hpack := ball_packing_window_and_shell hd hs₀ hSep .cube
  set M : ℕ := Nat.ceil (windowConst d .cube * (1 + s₀ / 2) ^ d / (windowConst d .ball * (s₀ / 2) ^ d))
  refine ⟨M, fun x => ?_⟩
  have hsub : unitCube d x ⊆ windowSet d .cube x 1 := fun y hy i =>
    abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  have hfin : (Set.range (prodPoint d lam₁) ∩ unitCube d x).Finite :=
    ((hpack x).1 1).subset (inter_subset_inter_right _ hsub)
  refine ⟨hfin, ?_⟩
  -- Use disjoint-ball packing inside windowSet d .cube x (1 + s₀/2)
  have hs2 : 0 < s₀ / 2 := half_pos hs₀
  have hBall_pos : 0 < windowConst d .ball * (s₀ / 2) ^ d :=
    mul_pos (windowConst_pos hd .ball) (pow_pos hs2 d)
  set F : Finset (Euc d) := hfin.toFinset
  have hDisj : Set.PairwiseDisjoint (F : Set (Euc d)) (fun p => Metric.ball p (s₀ / 2)) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro y hyp hyq
    have h3 := hSep p (hfin.mem_toFinset.mp hp).1 q (hfin.mem_toFinset.mp hq).1 hpq
    have h4 : dist p q ≤ dist p y + dist y q := dist_triangle p y q
    rw [dist_comm p y] at h4
    linarith [Metric.mem_ball.mp hyp, Metric.mem_ball.mp hyq]
  have hUsub : (⋃ p ∈ F, Metric.ball p (s₀ / 2)) ⊆ windowSet d .cube x (1 + s₀ / 2) :=
    iUnion₂_subset fun p hp => ball_subset_windowSet_expand .cube x p (hsub (hfin.mem_toFinset.mp hp).2) hs2
  have hBall_vol : ∀ p : Euc d, volume (Metric.ball p (s₀ / 2)) =
      ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d) := fun p => by
    change volume (windowSet d .ball p (s₀ / 2)) = _
    rw [← volume_windowSet_toReal hd .ball p hs2.le, ENNReal.ofReal_toReal (show volume (windowSet d .ball p (s₀ / 2)) ≠ ⊤ from measure_ball_lt_top.ne)]
  have hmeas : (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₀ / 2) ^ d) ≤
      volume (windowSet d .cube x (1 + s₀ / 2)) := by
    calc _ = ∑ p ∈ F, volume (Metric.ball p (s₀ / 2)) := by simp_rw [hBall_vol, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ p ∈ F, Metric.ball p (s₀ / 2)) :=
            (measure_biUnion_finset (fun p hp q hq hpq => hDisj hp hq hpq) (fun _ _ => measurableSet_ball)).symm
      _ ≤ volume (windowSet d .cube x (1 + s₀ / 2)) := measure_mono hUsub
  have hFinVol : volume (windowSet d .cube x (1 + s₀ / 2)) ≠ ⊤ := by
    rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hFinVol hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hBall_pos.le,
    volume_windowSet_toReal hd .cube x (by linarith)] at hreal
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : (F.card : ℝ) ≤ windowConst d .cube * (1 + s₀ / 2) ^ d / (windowConst d .ball * (s₀ / 2) ^ d) :=
    (le_div_iff₀ hBall_pos).mpr hreal
  exact_mod_cast (hle.trans (Nat.le_ceil _))

/-- **Perturbation invariance in `ℝ^d` (`perturbed_prod_spectra_eq`):**
For any `Λ₀ = range (prodPoint d lam₁)` with `g_min ≤ lam₁ (n + 1) - lam₁ n ≤ g_max` (`0 < g_min`)
and any bounded perturbation `v : (Fin d → ℤ) → Euc d` with `‖v n‖ ≤ δ < (1/4) * min g_min 1`,
`Λ = range (fun n => prodPoint d lam₁ n + v n)` is uniformly discrete, relatively dense,
has bounded density, and preserves `beurlingSpectrumRd d K` and `symSpectrumRd d K` for BOTH
`K = .cube` and `K = .ball`. -/
theorem perturbed_prod_spectra_eq {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min g_max : ℝ}
    (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max)
    {v : (Fin d → ℤ) → Euc d} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < (1 / 4) * min g_min 1)
    (hv : ∀ n : Fin d → ℤ, ‖v n‖ ≤ δ) :
    let Λ₀ : Set (Euc d) := Set.range (prodPoint d lam₁)
    let Λ : Set (Euc d) := Set.range (fun n : Fin d → ℤ => prodPoint d lam₁ n + v n)
    UniformlyDiscreteRd d Λ ∧
    RelativelyDenseRd d Λ ∧
    BoundedDensityRd d Λ ∧
    (∀ K : WindowShape,
      beurlingSpectrumRd d K Λ = beurlingSpectrumRd d K Λ₀ ∧
      symSpectrumRd d K Λ = symSpectrumRd d K Λ₀) := by
  intro Λ₀ Λ
  set s₀ : ℝ := min g_min 1
  have hs₀ : 0 < s₀ := lt_min hg_min zero_lt_one
  have hμ_sep : ∀ m n : Fin d → ℤ, m ≠ n → s₀ ≤ dist (prodPoint d lam₁ m) (prodPoint d lam₁ n) :=
    fun m n hmn => prodPoint_dist_ge hd hg_min (fun k => (hGap k).1) hmn
  have hμ_inj : Function.Injective (prodPoint d lam₁) := fun m n h => by
    by_contra hne; have := hμ_sep m n hne; rw [h, dist_self] at this; linarith
  have hp_sep : ∀ m n : Fin d → ℤ, m ≠ n →
      s₀ / 2 ≤ dist (prodPoint d lam₁ m + v m) (prodPoint d lam₁ n + v n) := by
    intro m n hmn
    have h1 := hμ_sep m n hmn
    have h2 : dist (prodPoint d lam₁ m) (prodPoint d lam₁ n) ≤
        dist (prodPoint d lam₁ m) (prodPoint d lam₁ m + v m) +
        dist (prodPoint d lam₁ m + v m) (prodPoint d lam₁ n + v n) +
        dist (prodPoint d lam₁ n + v n) (prodPoint d lam₁ n) := by
      have a := dist_triangle (prodPoint d lam₁ m) (prodPoint d lam₁ m + v m) (prodPoint d lam₁ n)
      have b := dist_triangle (prodPoint d lam₁ m + v m) (prodPoint d lam₁ n + v n) (prodPoint d lam₁ n)
      linarith
    have h3 : dist (prodPoint d lam₁ m) (prodPoint d lam₁ m + v m) ≤ δ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv m
    have h4 : dist (prodPoint d lam₁ n + v n) (prodPoint d lam₁ n) ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hv n
    linarith
  have hp_inj : Function.Injective (fun n => prodPoint d lam₁ n + v n) := fun m n h => by
    by_contra hne; have := hp_sep m n hne; dsimp only at h; rw [h, dist_self] at this; linarith
  have hUD : UniformlyDiscreteRd d Λ := by
    refine ⟨s₀ / 2, half_pos hs₀, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact hp_sep m n (fun h => hne (congrArg (fun k => prodPoint d lam₁ k + v k) h))
  have hRD : RelativelyDenseRd d Λ := by
    obtain ⟨R₀, hR₀, hcov⟩ := prodPoint_relativelyDenseRd hd hg_min hGap
    refine ⟨R₀ + δ + 1, by linarith, fun x => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := hcov x
    refine ⟨prodPoint d lam₁ n + v n, ⟨n, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hx ⊢
    have h1 : dist (prodPoint d lam₁ n + v n) (prodPoint d lam₁ n) ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hv n
    exact lt_of_le_of_lt (dist_triangle _ (prodPoint d lam₁ n) x) (by linarith)
  have hBD : BoundedDensityRd d Λ := by
    obtain ⟨s₁, hs₁, hSep₁⟩ := hUD
    have hpack := ball_packing_window_and_shell hd hs₁ hSep₁ .cube
    set M : ℕ := Nat.ceil (windowConst d .cube * (1 + s₁ / 2) ^ d / (windowConst d .ball * (s₁ / 2) ^ d))
    refine ⟨M, fun x => ?_⟩
    have hsub : unitCube d x ⊆ windowSet d .cube x 1 := fun y hy i =>
      abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    have hfin : (Λ ∩ unitCube d x).Finite := ((hpack x).1 1).subset (inter_subset_inter_right _ hsub)
    refine ⟨hfin, ?_⟩
    have hs2 : 0 < s₁ / 2 := half_pos hs₁
    have hBall_pos : 0 < windowConst d .ball * (s₁ / 2) ^ d :=
      mul_pos (windowConst_pos hd .ball) (pow_pos hs2 d)
    set F : Finset (Euc d) := hfin.toFinset
    have hDisj : Set.PairwiseDisjoint (F : Set (Euc d)) (fun p => Metric.ball p (s₁ / 2)) := by
      intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      intro y hyp hyq
      have h3 := hSep₁ p (hfin.mem_toFinset.mp hp).1 q (hfin.mem_toFinset.mp hq).1 hpq
      have h4 : dist p q ≤ dist p y + dist y q := dist_triangle p y q
      rw [dist_comm p y] at h4
      linarith [Metric.mem_ball.mp hyp, Metric.mem_ball.mp hyq]
    have hUsub : (⋃ p ∈ F, Metric.ball p (s₁ / 2)) ⊆ windowSet d .cube x (1 + s₁ / 2) :=
      iUnion₂_subset fun p hp => ball_subset_windowSet_expand .cube x p (hsub (hfin.mem_toFinset.mp hp).2) hs2
    have hBall_vol : ∀ p : Euc d, volume (Metric.ball p (s₁ / 2)) =
        ENNReal.ofReal (windowConst d .ball * (s₁ / 2) ^ d) := fun p => by
      change volume (windowSet d .ball p (s₁ / 2)) = _
      rw [← volume_windowSet_toReal hd .ball p hs2.le, ENNReal.ofReal_toReal (show volume (windowSet d .ball p (s₁ / 2)) ≠ ⊤ from measure_ball_lt_top.ne)]
    have hmeas : (F.card : ENNReal) * ENNReal.ofReal (windowConst d .ball * (s₁ / 2) ^ d) ≤
        volume (windowSet d .cube x (1 + s₁ / 2)) := by
      calc _ = ∑ p ∈ F, volume (Metric.ball p (s₁ / 2)) := by simp_rw [hBall_vol, Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ p ∈ F, Metric.ball p (s₁ / 2)) :=
              (measure_biUnion_finset (fun p hp q hq hpq => hDisj hp hq hpq) (fun _ _ => measurableSet_ball)).symm
        _ ≤ volume (windowSet d .cube x (1 + s₁ / 2)) := measure_mono hUsub
    have hFinVol : volume (windowSet d .cube x (1 + s₁ / 2)) ≠ ⊤ := by
      rw [volume_windowSet_cube d x (by linarith)]; exact ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hFinVol hmeas
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hBall_pos.le,
      volume_windowSet_toReal hd .cube x (by linarith)] at hreal
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hle : (F.card : ℝ) ≤ windowConst d .cube * (1 + s₁ / 2) ^ d / (windowConst d .ball * (s₁ / 2) ^ d) :=
      (le_div_iff₀ hBall_pos).mpr hreal
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  -- Uniform O(1/R) density difference for every window shape K ∈ {cube, ball}!
  have hSep₀ : ∀ p ∈ Λ₀, ∀ q ∈ Λ₀, p ≠ q → s₀ ≤ dist p q := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne; exact hμ_sep m n (fun h => hne (congrArg _ h))
  have hDiff_tendsto : ∀ (K : WindowShape) (x : ℕ → Euc d) (R : ℕ → ℝ),
      Tendsto R atTop atTop →
      Tendsto (fun m =>
        ((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) / (volume (windowSet d K (x m) (R m))).toReal -
        ((Λ₀ ∩ windowSet d K (x m) (R m)).ncard : ℝ) / (volume (windowSet d K (x m) (R m))).toReal)
        atTop (𝓝 0) := by
    intro K x R hRtop
    set Cpack : ℝ := 1 / (windowConst d .ball * (s₀ / 2) ^ d)
    have hCpack_nn : 0 ≤ Cpack := by
      dsimp [Cpack]; exact div_nonneg zero_le_one (mul_pos (windowConst_pos hd .ball) (pow_pos (half_pos hs₀) d)).le
    have hShell_zero : Tendsto (fun m =>
        Cpack * (((1 + (δ + s₀ / 2) / R m) ^ d) - ((1 - (δ + s₀ / 2) / R m) ^ d))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m => (δ + s₀ / 2) / R m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hRtop
      have h1 : Tendsto (fun m => (1 + (δ + s₀ / 2) / R m) ^ d) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow d
      have h2 : Tendsto (fun m => (1 - (δ + s₀ / 2) / R m) ^ d) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow d
      simpa using ((tendsto_const_nhds (x := Cpack)).mul (h1.sub h2))
    refine squeeze_zero_norm' ?_ hShell_zero
    filter_upwards [hRtop.eventually (eventually_gt_atTop (δ + s₀ + 1))] with m hm
    have hRm_pos : 0 < R m := by linarith
    have hpack := ball_packing_window_and_shell hd hs₀ hSep₀ K (x m)
    -- Sandwich #(Λ ∩ W(x m, R m)) between #(Λ₀ ∩ W(x m, R m - δ)) and #(Λ₀ ∩ W(x m, R m + δ))
    set S₀_lo : Set (Fin d → ℤ) := {n | prodPoint d lam₁ n ∈ windowSet d K (x m) (R m - δ)}
    set S₀_mid : Set (Fin d → ℤ) := {n | prodPoint d lam₁ n ∈ windowSet d K (x m) (R m)}
    set S₀_hi : Set (Fin d → ℤ) := {n | prodPoint d lam₁ n ∈ windowSet d K (x m) (R m + δ)}
    set SP_mid : Set (Fin d → ℤ) := {n | prodPoint d lam₁ n + v n ∈ windowSet d K (x m) (R m)}
    have hEq_lo : Λ₀ ∩ windowSet d K (x m) (R m - δ) = prodPoint d lam₁ '' S₀_lo := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    have hEq_mid : Λ₀ ∩ windowSet d K (x m) (R m) = prodPoint d lam₁ '' S₀_mid := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    have hEq_hi : Λ₀ ∩ windowSet d K (x m) (R m + δ) = prodPoint d lam₁ '' S₀_hi := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    have hEq_P : Λ ∩ windowSet d K (x m) (R m) = (fun n => prodPoint d lam₁ n + v n) '' SP_mid := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    have hSub_lo_P : S₀_lo ⊆ SP_mid := by
      intro n hn
      cases K with
      | cube =>
        intro i
        have h1 : |v n i| ≤ δ := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v n) i : |v n i| ≤ ‖v n‖).trans (hv n)
        have h2 : |prodPoint d lam₁ n i - x m i| ≤ R m - δ := hn i
        have htri : |(prodPoint d lam₁ n + v n) i - x m i| ≤ |prodPoint d lam₁ n i - x m i| + |v n i| := by
          have : (prodPoint d lam₁ n + v n) i - x m i = (prodPoint d lam₁ n i - x m i) + v n i := by simp; ring
          rw [this]; exact abs_add_le _ _
        linarith
      | ball =>
        change prodPoint d lam₁ n ∈ Metric.ball (x m) (R m - δ) at hn
        change prodPoint d lam₁ n + v n ∈ Metric.ball (x m) (R m)
        rw [Metric.mem_ball] at hn ⊢
        have h1 : dist (prodPoint d lam₁ n + v n) (prodPoint d lam₁ n) ≤ δ := by
          rw [dist_eq_norm, add_sub_cancel_left]; exact hv n
        exact lt_of_le_of_lt (dist_triangle _ (prodPoint d lam₁ n) (x m)) (by linarith)
    have hSub_P_hi : SP_mid ⊆ S₀_hi := by
      intro n hn
      cases K with
      | cube =>
        intro i
        have h1 : |v n i| ≤ δ := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v n) i : |v n i| ≤ ‖v n‖).trans (hv n)
        have h2 : |(prodPoint d lam₁ n + v n) i - x m i| ≤ R m := hn i
        have htri : |prodPoint d lam₁ n i - x m i| ≤ |(prodPoint d lam₁ n + v n) i - x m i| + |v n i| := by
          have : prodPoint d lam₁ n i - x m i = ((prodPoint d lam₁ n + v n) i - x m i) - v n i := by simp; ring
          rw [this]; exact abs_sub _ _
        linarith
      | ball =>
        change prodPoint d lam₁ n + v n ∈ Metric.ball (x m) (R m) at hn
        change prodPoint d lam₁ n ∈ Metric.ball (x m) (R m + δ)
        rw [Metric.mem_ball] at hn ⊢
        have h1 : dist (prodPoint d lam₁ n) (prodPoint d lam₁ n + v n) ≤ δ := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv n
        exact lt_of_le_of_lt (dist_triangle _ (prodPoint d lam₁ n + v n) (x m)) (by linarith)
    have hFin_hi : S₀_hi.Finite := Set.Finite.of_finite_image (hEq_hi ▸ hpack.1 (R m + δ)) hμ_inj.injOn
    have hFin_P : SP_mid.Finite := hFin_hi.subset hSub_P_hi
    have hCard_lo_le_P : (Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard ≤ (Λ ∩ windowSet d K (x m) (R m)).ncard := by
      rw [hEq_lo, hEq_P, Set.ncard_image_of_injective _ hμ_inj, Set.ncard_image_of_injective _ hp_inj]
      exact Set.ncard_le_ncard hSub_lo_P hFin_P
    have hCard_P_le_hi : (Λ ∩ windowSet d K (x m) (R m)).ncard ≤ (Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard := by
      rw [hEq_P, hEq_hi, Set.ncard_image_of_injective _ hp_inj, Set.ncard_image_of_injective _ hμ_inj]
      exact Set.ncard_le_ncard hSub_P_hi hFin_hi
    have hCard_lo_le_mid : (Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard ≤ (Λ₀ ∩ windowSet d K (x m) (R m)).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ (windowSet_mono K (x m) (by linarith))) (hpack.1 (R m))
    have hCard_mid_le_hi : (Λ₀ ∩ windowSet d K (x m) (R m)).ncard ≤ (Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ (windowSet_mono K (x m) (by linarith))) (hpack.1 (R m + δ))
    have hShell_diff : ((Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard : ℝ) -
        ((Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard : ℝ) =
        ((Λ₀ ∩ (windowSet d K (x m) (R m + δ) \ windowSet d K (x m) (R m - δ))).ncard : ℝ) := by
      have hU : (Λ₀ ∩ windowSet d K (x m) (R m - δ)) ∪
          (Λ₀ ∩ (windowSet d K (x m) (R m + δ) \ windowSet d K (x m) (R m - δ))) =
          Λ₀ ∩ windowSet d K (x m) (R m + δ) := by
        ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, windowSet_mono K (x m) (by linarith) h2⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases h3 : y ∈ windowSet d K (x m) (R m - δ)
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h2, h3⟩
      have hD : Disjoint (Λ₀ ∩ windowSet d K (x m) (R m - δ))
          (Λ₀ ∩ (windowSet d K (x m) (R m + δ) \ windowSet d K (x m) (R m - δ))) :=
        Set.disjoint_left.mpr fun y h1 h2 => h2.2.2 h1.2
      have hAdd := Set.ncard_union_eq hD (hpack.1 (R m - δ))
        ((hpack.1 (R m + δ)).subset (fun y hy => ⟨hy.1, hy.2.1⟩))
      rw [hU] at hAdd
      have hCast : ((Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard : ℝ) =
          ((Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard : ℝ) +
          ((Λ₀ ∩ (windowSet d K (x m) (R m + δ) \ windowSet d K (x m) (R m - δ))).ncard : ℝ) := by
        exact_mod_cast hAdd
      linarith
    have hAbs_le : |((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) -
        ((Λ₀ ∩ windowSet d K (x m) (R m)).ncard : ℝ)| ≤
        ((Λ₀ ∩ (windowSet d K (x m) (R m + δ) \ windowSet d K (x m) (R m - δ))).ncard : ℝ) := by
      rw [← hShell_diff, abs_le]
      have h1 : ((Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard : ℝ) ≤ ((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) := by exact_mod_cast hCard_lo_le_P
      have h2 : ((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) ≤ ((Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard : ℝ) := by exact_mod_cast hCard_P_le_hi
      have h3 : ((Λ₀ ∩ windowSet d K (x m) (R m - δ)).ncard : ℝ) ≤ ((Λ₀ ∩ windowSet d K (x m) (R m)).ncard : ℝ) := by exact_mod_cast hCard_lo_le_mid
      have h4 : ((Λ₀ ∩ windowSet d K (x m) (R m)).ncard : ℝ) ≤ ((Λ₀ ∩ windowSet d K (x m) (R m + δ)).ncard : ℝ) := by exact_mod_cast hCard_mid_le_hi
      exact ⟨by linarith, by linarith⟩
    have hVol_pos : 0 < (volume (windowSet d K (x m) (R m))).toReal := by
      rw [volume_windowSet_toReal hd K (x m) hRm_pos.le]
      exact mul_pos (windowConst_pos hd K) (pow_pos hRm_pos d)
    have hShell_bd := hpack.2 (R m - δ) (R m + δ) (by linarith) (by linarith)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hVol_pos]
    calc |((Λ ∩ windowSet d K (x m) (R m)).ncard : ℝ) - ((Λ₀ ∩ windowSet d K (x m) (R m)).ncard : ℝ)| /
            (volume (windowSet d K (x m) (R m))).toReal
        ≤ ((windowConst d K / (windowConst d .ball * (s₀ / 2) ^ d)) *
            ((R m + δ + s₀ / 2) ^ d - (R m - δ - s₀ / 2) ^ d)) /
            (windowConst d K * (R m) ^ d) := by
          rw [volume_windowSet_toReal hd K (x m) hRm_pos.le]
          exact div_le_div_of_nonneg_right (hAbs_le.trans hShell_bd) (mul_pos (windowConst_pos hd K) (pow_pos hRm_pos d)).le
      _ = Cpack * ((1 + (δ + s₀ / 2) / R m) ^ d - (1 - (δ + s₀ / 2) / R m) ^ d) := by
          have h1 : (R m + δ + s₀ / 2) / R m = 1 + (δ + s₀ / 2) / R m := by
            field_simp [hRm_pos.ne']; ring
          have h2 : (R m - δ - s₀ / 2) / R m = 1 - (δ + s₀ / 2) / R m := by
            field_simp [hRm_pos.ne']; ring
          conv_rhs => rw [← h1, ← h2, div_pow, div_pow, ← sub_div]
          dsimp [Cpack]
          have hCK : windowConst d K ≠ 0 := (windowConst_pos hd K).ne'
          have hCB : windowConst d .ball * (s₀ / 2) ^ d ≠ 0 :=
            (mul_pos (windowConst_pos hd .ball) (pow_pos (half_pos hs₀) d)).ne'
          field_simp [hCK, hCB, (pow_pos hRm_pos d).ne']
  refine ⟨hUD, hRD, hBD, fun K => ⟨?_, ?_⟩⟩
  · ext L; constructor
    · rintro ⟨x, R, hRtop, hLim⟩
      refine ⟨x, R, hRtop, ?_⟩
      simpa using hLim.sub (hDiff_tendsto K x R hRtop)
    · rintro ⟨x, R, hRtop, hLim⟩
      refine ⟨x, R, hRtop, ?_⟩
      simpa using (hDiff_tendsto K x R hRtop).add hLim
  · ext L; constructor
    · rintro ⟨R, hRtop, hLim⟩
      refine ⟨R, hRtop, ?_⟩
      simpa using hLim.sub (hDiff_tendsto K (fun _ => 0) R hRtop)
    · rintro ⟨R, hRtop, hLim⟩
      refine ⟨R, hRtop, ?_⟩
      simpa using (hDiff_tendsto K (fun _ => 0) R hRtop).add hLim

/-! ### Section 3: Distributional Fourier Vanishing for `Λ_prod = Λ₁ × ℤ^{d-1}` -/

private lemma summable_inv_one_add_abs_int_sq :
    Summable (fun j : ℤ => (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h0
    refine hshift.congr (fun n => ?_)
    push_cast; ring
  have hpos : Summable (fun n : ℕ => (1 : ℝ) / (1 + |((n : ℤ) : ℝ)|) ^ 2) :=
    hnat.congr (fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
  have hneg : Summable (fun n : ℕ => (1 : ℝ) / (1 + |((-(n : ℤ) : ℤ) : ℝ)|) ^ 2) :=
    hnat.congr (fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma summable_inv_one_add_abs_lam1 {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    Summable (fun k : ℤ => (1 : ℝ) / (1 + |lam₁ k|) ^ 2) := by
  have hUpper : ∀ n : ℕ, lam₁ 0 + (n : ℝ) * g_min ≤ lam₁ (n : ℤ) := by
    intro n; induction n with
    | zero => simp
    | succ m ih => push_cast; linarith [hGap (m : ℤ)]
  have hLower : ∀ n : ℕ, lam₁ (-(n : ℤ)) ≤ lam₁ 0 - (n : ℝ) * g_min := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hstep := hGap (-((m + 1 : ℕ) : ℤ))
      have heq : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [heq] at hstep; push_cast at hstep ⊢; linarith
  have hGrowth : ∀ k : ℤ, |(k : ℝ)| * g_min ≤ |lam₁ k - lam₁ 0| := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      have h1 := hUpper k
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Int.cast_natCast, abs_of_nonneg hk0, abs_of_nonneg (by nlinarith)]
      linarith
    · have hk' : 0 ≤ -k := by omega
      lift -k to ℕ using hk' with n hn
      have hk_eq : k = -(n : ℤ) := by omega
      rw [hk_eq]
      have h1 := hLower n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hn0,
        abs_of_nonpos (by nlinarith)]
      linarith
  set c : ℝ := min 1 g_min
  have hc : 0 < c := lt_min zero_lt_one hg_min
  set C : ℝ := ((1 + |lam₁ 0|) / c) ^ 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_inv_one_add_abs_int_sq.mul_left C)
  have htri : |lam₁ k - lam₁ 0| ≤ |lam₁ k| + |lam₁ 0| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (lam₁ k) (-lam₁ 0)
  have h1 : c * (1 + |(k : ℝ)|) ≤ (1 + |lam₁ 0|) * (1 + |lam₁ k|) := by
    have h2 : c * (1 + |(k : ℝ)|) ≤ 1 + |(k : ℝ)| * g_min := by
      have hc1 : c ≤ 1 := min_le_left _ _
      have hcg : c ≤ g_min := min_le_right _ _
      nlinarith [abs_nonneg (k : ℝ)]
    have h3 : 1 + |lam₁ 0| + |lam₁ k| ≤ (1 + |lam₁ 0|) * (1 + |lam₁ k|) := by
      nlinarith [abs_nonneg (lam₁ 0), abs_nonneg (lam₁ k)]
    linarith [hGrowth k]
  have hsq : c ^ 2 * (1 + |(k : ℝ)|) ^ 2 ≤ (1 + |lam₁ 0|) ^ 2 * (1 + |lam₁ k|) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ c * (1 + |(k : ℝ)|)) h1 2
    simpa [mul_pow] using hpow
  have hden1 : 0 < (1 + |lam₁ k|) ^ 2 := by positivity
  have hden2 : 0 < c ^ 2 * (1 + |(k : ℝ)|) ^ 2 := by positivity
  have hdiv : (1 : ℝ) / (1 + |lam₁ k|) ^ 2 ≤ (1 + |lam₁ 0|) ^ 2 / (c ^ 2 * (1 + |(k : ℝ)|) ^ 2) := by
    rw [div_le_div_iff₀ hden1 hden2]; linarith
  calc (1 : ℝ) / (1 + |lam₁ k|) ^ 2
      ≤ (1 + |lam₁ 0|) ^ 2 / (c ^ 2 * (1 + |(k : ℝ)|) ^ 2) := hdiv
    _ = C * ((1 : ℝ) / (1 + |(k : ℝ)|) ^ 2) := by
        dsimp [C]; rw [div_pow]
        have hk1 : (1 + |(k : ℝ)|) ≠ 0 := by positivity
        field_simp [hc.ne', hk1]

private def finSuccEquiv (d : ℕ) (α : Type*) : (Fin (d + 1) → α) ≃ α × (Fin d → α) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; cases i using Fin.cases <;> simp
  right_inv p := by ext <;> simp

private lemma summable_prod_fin_int : ∀ {d : ℕ} {f : Fin d → ℤ → ℝ},
    (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
    Summable (fun n : Fin d → ℤ => ∏ i : Fin d, f i (n i))
  | 0, _, _, _ => Summable.of_finite
  | d + 1, f, hf_nn, hf_sum => by
    have ih := summable_prod_fin_int (d := d) (f := fun j => f j.succ)
      (fun j k => hf_nn j.succ k) (fun j => hf_sum j.succ)
    let e := finSuccEquiv d ℤ
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) := by
      refine (summable_prod_of_nonneg fun (p : ℤ × (Fin d → ℤ)) =>
        mul_nonneg (hf_nn 0 p.1) (Finset.prod_nonneg fun j _ => hf_nn j.succ (p.2 j))).mpr ⟨?_, ?_⟩
      · intro k; exact ih.mul_left (f 0 k)
      · simp_rw [tsum_mul_left]; exact (hf_sum 0).mul_right _
    have hcomp : Summable (fun n : Fin (d + 1) → ℤ =>
        f 0 (e n).1 * ∏ j : Fin d, f j.succ ((e n).2 j)) :=
      hprod.comp_injective e.injective
    refine hcomp.congr fun n => ?_
    rw [Fin.prod_univ_succ]
    rfl

private noncomputable def smoothCompactToSchwartz {d : ℕ} {φ : Euc d → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) : 𝓢(Euc d, ℂ) where
  toFun := φ
  smooth' := hdiff
  decay' := fun k n => by
    have hcont : Continuous (fun x : Euc d => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖) :=
      (continuous_norm.pow k).mul ((hdiff.continuous_iteratedFDeriv (by simp)).norm)
    obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · have h1 := hC x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact h1.trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ n φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_iteratedFDeriv_subset n h))
      rw [hzero, norm_zero, mul_zero]
      exact le_max_right _ _

private lemma schwartz_decay_pow_mul {d : ℕ} (ψ : 𝓢(Euc d, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d,
      ‖ψ x‖ ≤ C * ∏ i : Fin d, ((1 : ℝ) / (1 + |x i|) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := ψ.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := ψ.decay' (2 * d) 0
  set B : ℝ := max 0 C₀ + max 0 C₂
  refine ⟨(2 : ℝ) ^ (2 * d) * B, by positivity, fun x => ?_⟩
  have h0 : ‖ψ x‖ ≤ max 0 C₀ :=
    (show ‖ψ.toFun x‖ ≤ C₀ by simpa using hC₀ x).trans (le_max_right 0 C₀)
  have h2 : ‖x‖ ^ (2 * d) * ‖ψ x‖ ≤ max 0 C₂ :=
    (show ‖x‖ ^ (2 * d) * ‖ψ.toFun x‖ ≤ C₂ by simpa using hC₂ x).trans (le_max_right 0 C₂)
  have hpow : (1 + ‖x‖) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (1 + ‖x‖ ^ (2 * d)) := by
    rcases le_or_gt ‖x‖ 1 with hle | hgt
    · have h1 : (1 + ‖x‖) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (2 * d)
      nlinarith [pow_nonneg (norm_nonneg x) (2 * d), pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (2 * d)]
    · have h1 : (1 + ‖x‖) ^ (2 * d) ≤ (2 * ‖x‖) ^ (2 * d) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (2 * d)
      rw [mul_pow] at h1
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (2 * d)]
  have hprod_le : (∏ i : Fin d, (1 + |x i|) ^ 2) ≤ (1 + ‖x‖) ^ (2 * d) := by
    have hfac : ∀ i : Fin d, (1 + |x i|) ^ 2 ≤ (1 + ‖x‖) ^ 2 := fun i => by
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (∏ i : Fin d, (1 + |x i|) ^ 2)
        ≤ ∏ _i : Fin d, (1 + ‖x‖) ^ 2 := by
          clear h0 h2 hpow B hC₀ hC₂ C₀ C₂ ψ
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfac a) ih
              (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = ((1 + ‖x‖) ^ 2) ^ d := by simp
      _ = (1 + ‖x‖) ^ (2 * d) := by rw [← pow_mul]
  have hprod_pos : 0 < ∏ i : Fin d, (1 + |x i|) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  have hmul : (∏ i : Fin d, (1 + |x i|) ^ 2) * ‖ψ x‖ ≤ (2 : ℝ) ^ (2 * d) * B :=
    calc (∏ i : Fin d, (1 + |x i|) ^ 2) * ‖ψ x‖
        ≤ (1 + ‖x‖) ^ (2 * d) * ‖ψ x‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ (2 * d) * (1 + ‖x‖ ^ (2 * d)) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (2 * d) * (‖ψ x‖ + ‖x‖ ^ (2 * d) * ‖ψ x‖) := by ring
      _ ≤ (2 : ℝ) ^ (2 * d) * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [B]; linarith
  have hdiv : ‖ψ x‖ ≤ ((2 : ℝ) ^ (2 * d) * B) / (∏ i : Fin d, (1 + |x i|) ^ 2) :=
    (le_div_iff₀ hprod_pos).mpr (by linarith)
  calc ‖ψ x‖
      ≤ ((2 : ℝ) ^ (2 * d) * B) / (∏ i : Fin d, (1 + |x i|) ^ 2) := hdiv
    _ = ((2 : ℝ) ^ (2 * d) * B) * ∏ i : Fin d, ((1 : ℝ) / (1 + |x i|) ^ 2) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]

private lemma fourier_euc_eq_integral_cexp {d : ℕ} (φ : Euc d → ℂ) (y : Euc d) :
    𝓕 φ y = ∫ ξ : Euc d, Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, y⟫ : ℂ)) * φ ξ := by
  rw [Real.fourier_eq]
  congr 1; ext ξ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2; push_cast; ring

private lemma continuous_eucSplitEquiv (m : ℕ) : Continuous (eucSplitEquiv m) := by
  refine Continuous.prodMk ((EuclideanSpace.proj (0 : Fin (m + 1))).continuous) ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
    (continuous_pi fun j => (EuclideanSpace.proj j.succ).continuous)

/-- Continuous linear map `(ξ₀, ξ') ↦ (eucSplitEquiv m).symm (ξ₀, ξ')` from `ℝ × Euc m` to
`Euc (m + 1)`. -/
private noncomputable def eucSplitSymmCLM (m : ℕ) : (ℝ × Euc m) →L[ℝ] Euc (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := (eucSplitEquiv m).symm
      map_add' := fun p q => by
        ext i; cases i using Fin.cases <;> simp [eucSplitEquiv_symm_apply]
      map_smul' := fun c p => by
        ext i; cases i using Fin.cases <;> simp [eucSplitEquiv_symm_apply] }

private lemma eucSplitSymmCLM_apply (m : ℕ) (p : ℝ × Euc m) :
    eucSplitSymmCLM m p = (eucSplitEquiv m).symm p := rfl

/-- Directional derivative along coordinate `0` in `Euc (m + 1)`. -/
private noncomputable def dirDeriv0 (m : ℕ) (g : Euc (m + 1) → ℂ) (x : Euc (m + 1)) : ℂ :=
  fderiv ℝ g x (eucSplitSymmCLM m (1, 0))

private lemma dirDeriv0_smooth_compact {m : ℕ} {g : Euc (m + 1) → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDeriv0 m g) ∧ HasCompactSupport (dirDeriv0 m g) ∧
    tsupport (dirDeriv0 m g) ⊆ tsupport g := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (dirDeriv0 m g) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hdiff.fderiv_right (by simp)
    exact hf.clm_apply contDiff_const
  have htsub : tsupport (dirDeriv0 m g) ⊆ tsupport g := by
    refine closure_minimal ?_ (isClosed_tsupport g)
    intro x hx
    by_contra hnot
    apply hx
    have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
    have hev : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    dsimp [dirDeriv0]
    rw [hev.fderiv_eq]; simp
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    ((subset_tsupport _).trans htsub), htsub⟩

private lemma slice_hasDerivAt {m : ℕ} (v' : Euc m) {g : Euc (m + 1) → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : HasCompactSupport g) (ξ₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ ξ' : Euc m,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) * g ((eucSplitEquiv m).symm (t, ξ')))
      (∫ ξ' : Euc m,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
          dirDeriv0 m g ((eucSplitEquiv m).symm (ξ₀, ξ')))
      ξ₀ := by
  obtain ⟨hDdiff, hDsupp, _⟩ := dirDeriv0_smooth_compact hdiff hsupp
  obtain ⟨R₀, hR₀⟩ := (hsupp.isCompact.image (continuous_snd.comp (continuous_eucSplitEquiv m))).isBounded.subset_closedBall (0 : Euc m)
  obtain ⟨B, hB⟩ := hDsupp.isCompact.exists_bound_of_continuousOn hDdiff.continuous.continuousOn
  set M : ℝ := max B 0
  let F : ℝ → Euc m → ℂ := fun t ξ' =>
    Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) * g ((eucSplitEquiv m).symm (t, ξ'))
  let F' : ℝ → Euc m → ℂ := fun t ξ' =>
    Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) * dirDeriv0 m g ((eucSplitEquiv m).symm (t, ξ'))
  let bound : Euc m → ℝ := (Metric.closedBall (0 : Euc m) R₀).indicator (fun _ => M)
  have hexp_norm : ∀ ξ' : Euc m,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ))‖ = 1 := fun ξ' => by
    have harg : -2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ) =
        ((-2 * Real.pi * ⟪ξ', v'⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hMeasF : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t => by
    have hcont : Continuous (F t) := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      · exact hdiff.continuous.comp ((eucSplitSymmCLM m).continuous.comp (continuous_const.prodMk continuous_id))
    exact hcont.aestronglyMeasurable
  have hIntF : Integrable (F ξ₀) volume := by
    have hcont : Continuous (F ξ₀) := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      · exact hdiff.continuous.comp ((eucSplitSymmCLM m).continuous.comp (continuous_const.prodMk continuous_id))
    have hcs : HasCompactSupport (F ξ₀) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc m) R₀) ?_
      intro ξ' hξ'
      have hgne : g ((eucSplitEquiv m).symm (ξ₀, ξ')) ≠ 0 := by
        intro h; apply hξ'; simp [F, h]
      have hmem : (eucSplitEquiv m).symm (ξ₀, ξ') ∈ tsupport g := subset_tsupport g hgne
      have himg : ξ' ∈ (Prod.snd ∘ eucSplitEquiv m) '' tsupport g :=
        ⟨(eucSplitEquiv m).symm (ξ₀, ξ'), hmem, by simp⟩
      exact hR₀ himg
    exact hcont.integrable_of_hasCompactSupport hcs
  have hMeasF' : AEStronglyMeasurable (F' ξ₀) volume := by
    have hcont : Continuous (F' ξ₀) := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      · exact hDdiff.continuous.comp ((eucSplitSymmCLM m).continuous.comp (continuous_const.prodMk continuous_id))
    exact hcont.aestronglyMeasurable
  have hIntBound : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hDom : ∀ᵐ ξ' ∂volume, ∀ t ∈ Metric.ball ξ₀ 1, ‖F' t ξ'‖ ≤ bound ξ' := by
    refine Eventually.of_forall fun ξ' t _ => ?_
    dsimp [F', bound]
    rw [norm_mul, hexp_norm, one_mul]
    by_cases hx : (eucSplitEquiv m).symm (t, ξ') ∈ tsupport (dirDeriv0 m g)
    · have hx0 : (eucSplitEquiv m).symm (t, ξ') ∈ tsupport g :=
        (dirDeriv0_smooth_compact hdiff hsupp).2.2 hx
      have hξ'B : ξ' ∈ Metric.closedBall (0 : Euc m) R₀ :=
        hR₀ ⟨(eucSplitEquiv m).symm (t, ξ'), hx0, by simp⟩
      rw [Set.indicator_of_mem hξ'B]
      exact (hB _ hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hDeriv : ∀ᵐ ξ' ∂volume, ∀ t ∈ Metric.ball ξ₀ 1, HasDerivAt (fun s => F s ξ') (F' t ξ') t := by
    refine Eventually.of_forall fun ξ' t _ => ?_
    have hpath : HasDerivAt (fun s : ℝ => (eucSplitEquiv m).symm (s, ξ'))
        (eucSplitSymmCLM m (1, 0)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s, ξ')) (1, (0 : Euc m)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ')
      exact (eucSplitSymmCLM m).hasFDerivAt.comp_hasDerivAt t h1
    have hgderiv : HasDerivAt (fun s : ℝ => g ((eucSplitEquiv m).symm (s, ξ')))
        (dirDeriv0 m g ((eucSplitEquiv m).symm (t, ξ'))) t := by
      have hdg := ((hdiff.differentiable (by simp)).differentiableAt (x := (eucSplitEquiv m).symm (t, ξ'))).hasFDerivAt
      exact hdg.comp_hasDerivAt t hpath
    exact hgderiv.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ₀ zero_lt_one)
    (Eventually.of_forall hMeasF) hIntF hMeasF' hDom hIntBound hDeriv).2

private lemma slice_contDiff {m : ℕ} (v' : Euc m) {φ : Euc (m + 1) → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ₀ : ℝ => ∫ ξ' : Euc m,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
        φ ((eucSplitEquiv m).symm (ξ₀, ξ'))) := by
  have hgen : ∀ k : ℕ, ∀ (g : Euc (m + 1) → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ (k : WithTop ℕ∞) (fun ξ₀ : ℝ => ∫ ξ' : Euc m,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
          g ((eucSplitEquiv m).symm (ξ₀, ξ'))) := by
    intro k
    induction k with
    | zero =>
      intro g hgd hgs
      rw [Nat.cast_zero, contDiff_zero]
      exact Differentiable.continuous (fun t => (slice_hasDerivAt v' hgd hgs t).differentiableAt)
    | succ n ih =>
      intro g hgd hgs
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (slice_hasDerivAt v' hgd hgs t).differentiableAt, ?_, ?_⟩
      · simp
      · have hderiv_eq : deriv (fun ξ₀ : ℝ => ∫ ξ' : Euc m,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
              g ((eucSplitEquiv m).symm (ξ₀, ξ'))) =
          (fun ξ₀ : ℝ => ∫ ξ' : Euc m,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
              dirDeriv0 m g ((eucSplitEquiv m).symm (ξ₀, ξ'))) := by
          ext t; exact (slice_hasDerivAt v' hgd hgs t).deriv
        rw [hderiv_eq]
        obtain ⟨hDd, hDs, _⟩ := dirDeriv0_smooth_compact hgd hgs
        exact ih (dirDeriv0 m g) hDd hDs
  exact contDiff_infty.mpr fun k => by simpa using hgen k φ hdiff hsupp

/-- **Distributional Fourier vanishing for `Λ_prod = Λ₁ × ℤ^{d-1}` (`prodPoint_fourierVanishesOnRd`):**
if `δ̂_{Λ₁} = 0` on `symBandOpen a₁ b₁`, then `δ̂_{Λ_prod} = 0` on the open slab
`{ξ : Euc d | a₁ < |ξ 0| ∧ |ξ 0| < b₁}` (in particular on `axisSlab d a₁ b₁`). -/
theorem prodPoint_fourierVanishesOnRd {d : ℕ} (hd : 2 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    {a₁ b₁ : ℝ}
    (hVanish1D : FourierVanishesOn1D (Set.range lam₁) (symBandOpen a₁ b₁)) :
    FourierVanishesOnRd d (Set.range (prodPoint d lam₁))
      {ξ : Euc d | a₁ < |ξ ⟨0, by omega⟩| ∧ |ξ ⟨0, by omega⟩| < b₁} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro φ hφ
  -- 1. Injectivity of prodPoint and lam₁
  have hμ_inj : Function.Injective (prodPoint (m + 1) lam₁) := fun p q h => by
    by_contra hne
    have hsep := prodPoint_dist_ge (by omega) hg_min hGap hne
    rw [h, dist_self] at hsep
    linarith [lt_min hg_min zero_lt_one]
  have hlam_inj : Function.Injective lam₁ := (strictMono_of_pos_gaps hg_min hGap).1.injective
  -- 2. Summability of ‖𝓕 φ (prodPoint (m + 1) lam₁ n)‖ via Schwartz rapid decay
  let φS : 𝓢(Euc (m + 1), ℂ) := smoothCompactToSchwartz hφ.1 hφ.2.1
  let ψS : 𝓢(Euc (m + 1), ℂ) := SchwartzMap.fourierTransformCLM ℂ φS
  have hψS_eq : ∀ y : Euc (m + 1), ψS y = 𝓕 φ y := fun y => rfl
  obtain ⟨C, hC, hdecay⟩ := schwartz_decay_pow_mul ψS
  have hSummable_n : Summable (fun n : Fin (m + 1) → ℤ => ‖𝓕 φ (prodPoint (m + 1) lam₁ n)‖) := by
    let f : Fin (m + 1) → ℤ → ℝ := fun i k =>
      if i.val = 0 then (1 : ℝ) / (1 + |lam₁ k|) ^ 2 else (1 : ℝ) / (1 + |(k : ℝ)|) ^ 2
    have hf_nn : ∀ i k, 0 ≤ f i k := fun i k => by dsimp [f]; split_ifs <;> positivity
    have hf_sum : ∀ i, Summable (f i) := fun i => by
      dsimp [f]; split_ifs
      · exact summable_inv_one_add_abs_lam1 hg_min hGap
      · exact summable_inv_one_add_abs_int_sq
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_prod_fin_int hf_nn hf_sum).mul_left C)
    have h1 := hdecay (prodPoint (m + 1) lam₁ n)
    rw [hψS_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hC)
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]
    by_cases hi0 : i.val = 0
    · have hEq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hEq0]; simp [prodPoint]
    · simp only [hi0, ↓reduceIte, prodPoint_coord_pos _ _ hi0]
  -- 3. Split the sum over Fin (m + 1) → ℤ into (Fin m → ℤ) × ℤ
  let eZ : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) := finSuccEquiv m ℤ
  have hprod_eq : ∀ (k₀ : ℤ) (k' : Fin m → ℤ),
      prodPoint (m + 1) lam₁ (eZ.symm (k₀, k')) =
        (eucSplitEquiv m).symm (lam₁ k₀, WithLp.toLp 2 (fun j : Fin m => (k' j : ℝ))) := by
    intro k₀ k'
    ext i
    cases i using Fin.cases with
    | zero => simp [prodPoint, eucSplitEquiv_symm_apply, eZ, finSuccEquiv]
    | succ j => simp [prodPoint, eucSplitEquiv_symm_apply, eZ, finSuccEquiv]
  have hSum_prod : Summable (fun p : (Fin m → ℤ) × ℤ =>
      𝓕 φ (prodPoint (m + 1) lam₁ (eZ.symm (p.2, p.1)))) := by
    have h1 := hSummable_n.of_norm.comp_injective eZ.symm.injective
    exact h1.comp_injective (Equiv.prodComm (Fin m → ℤ) ℤ).injective
  have hRewrite : deltaHatEvalRd (m + 1) (Set.range (prodPoint (m + 1) lam₁)) φ =
      ∑' k' : Fin m → ℤ, ∑' k₀ : ℤ,
        𝓕 φ ((eucSplitEquiv m).symm (lam₁ k₀, WithLp.toLp 2 (fun j : Fin m => (k' j : ℝ)))) := by
    unfold deltaHatEvalRd
    rw [← (Equiv.ofInjective (prodPoint (m + 1) lam₁) hμ_inj).tsum_eq
        (fun y : Set.range (prodPoint (m + 1) lam₁) => 𝓕 φ (y : Euc (m + 1)))]
    change (∑' n : Fin (m + 1) → ℤ, 𝓕 φ (prodPoint (m + 1) lam₁ n)) = _
    rw [← eZ.symm.tsum_eq, ← (Equiv.prodComm (Fin m → ℤ) ℤ).tsum_eq]
    change (∑' p : (Fin m → ℤ) × ℤ, 𝓕 φ (prodPoint (m + 1) lam₁ (eZ.symm (p.2, p.1)))) = _
    rw [hSum_prod.tsum_prod' (fun k' => hSum_prod.comp_injective (Prod.mk_right_injective k'))]
    refine tsum_congr fun k' => tsum_congr fun k₀ => ?_
    rw [hprod_eq]
  rw [hRewrite]
  -- 4. Show each inner 1D sum vanishes by applying hVanish1D to the smooth 1D slice ψ_{k'}
  have hInner_zero : ∀ k' : Fin m → ℤ,
      (∑' k₀ : ℤ,
        𝓕 φ ((eucSplitEquiv m).symm (lam₁ k₀, WithLp.toLp 2 (fun j : Fin m => (k' j : ℝ))))) = 0 := by
    intro k'
    let v' : Euc m := WithLp.toLp 2 (fun j : Fin m => (k' j : ℝ))
    let ψ : ℝ → ℂ := fun ξ₀ => ∫ ξ' : Euc m,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ', v'⟫ : ℂ)) *
        φ ((eucSplitEquiv m).symm (ξ₀, ξ'))
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := slice_contDiff v' hφ.1 hφ.2.1
    set K₀ : Set ℝ := (Prod.fst ∘ eucSplitEquiv m) '' tsupport φ
    have hK₀_comp : IsCompact K₀ :=
      hφ.2.1.isCompact.image (continuous_fst.comp (continuous_eucSplitEquiv m))
    have hK₀_sub : K₀ ⊆ symBandOpen a₁ b₁ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξU := hφ.2.2 hξ
      have h1 : a₁ < |ξ 0| := hξU.1
      have h2 : |ξ 0| < b₁ := hξU.2
      change ξ 0 ∈ Ioo (-b₁) (-a₁) ∪ Ioo a₁ b₁
      rcases le_or_gt 0 (ξ 0) with hpos | hneg
      · rw [abs_of_nonneg hpos] at h1 h2; exact Or.inr ⟨h1, h2⟩
      · rw [abs_of_neg hneg] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
    have hψ_supp_sub : Function.support ψ ⊆ K₀ := by
      intro ξ₀ hξ₀
      by_contra hnot
      apply hξ₀
      have hzero : ∀ ξ' : Euc m, φ ((eucSplitEquiv m).symm (ξ₀, ξ')) = 0 := fun ξ' => by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hnot ?_
        exact ⟨(eucSplitEquiv m).symm (ξ₀, ξ'), hmem, by simp⟩
      simp [ψ, hzero]
    have hψ_tsupp : tsupport ψ ⊆ symBandOpen a₁ b₁ :=
      (closure_minimal hψ_supp_sub hK₀_comp.isClosed).trans hK₀_sub
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hK₀_comp hψ_supp_sub
    have hFubini : ∀ y₀ : ℝ,
        𝓕 φ ((eucSplitEquiv m).symm (y₀, v')) = 𝓕 ψ y₀ := by
      intro y₀
      rw [fourier_euc_eq_integral_cexp]
      rw [← (volume_preserving_eucSplitEquiv m).symm.integral_comp'
          (g := fun ξ => Complex.exp (-2 * Real.pi * Complex.I *
            (⟪ξ, (eucSplitEquiv m).symm (y₀, v')⟫ : ℂ)) * φ ξ)]
      let G : ℝ × Euc m → ℂ := fun p =>
        Complex.exp (-2 * Real.pi * Complex.I * (p.1 * y₀ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (⟪p.2, v'⟫ : ℂ)) *
            φ ((eucSplitEquiv m).symm p))
      have hG_eq : ∀ p : ℝ × Euc m,
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪(eucSplitEquiv m).symm p, (eucSplitEquiv m).symm (y₀, v')⟫ : ℂ)) *
            φ ((eucSplitEquiv m).symm p) = G p := fun p => by
        have hin : ⟪(eucSplitEquiv m).symm p, (eucSplitEquiv m).symm (y₀, v')⟫ =
            p.1 * y₀ + ⟪p.2, v'⟫ := by
          have h := eucSplitEquiv_inner m ((eucSplitEquiv m).symm p) ((eucSplitEquiv m).symm (y₀, v'))
          rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply] at h
          simpa [eucSplitEquiv_symm_apply] using h
        rw [hin]
        dsimp [G]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hG_eq]
      have hG_cont : Continuous G := by
        refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
        · exact Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
        · exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))
        · exact hφ.1.continuous.comp (eucSplitSymmCLM m).continuous
      have hG_cs : HasCompactSupport G := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hφ.2.1.isCompact.image (continuous_eucSplitEquiv m)) ?_
        intro p hp
        have hne : φ ((eucSplitEquiv m).symm p) ≠ 0 := by
          intro h; apply hp; simp [G, h]
        exact ⟨(eucSplitEquiv m).symm p, subset_tsupport φ hne, by simp⟩
      have hG_int : Integrable G (volume.prod volume) := hG_cont.integrable_of_hasCompactSupport hG_cs
      rw [MeasureTheory.integral_prod G hG_int]
      have hinner : ∀ ξ₀ : ℝ, (∫ ξ' : Euc m, G (ξ₀, ξ')) =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ₀ : ℂ) * (y₀ : ℂ)) * ψ ξ₀ := fun ξ₀ => by
        dsimp [G, ψ]
        rw [integral_const_mul]
        congr 2; ring
      simp_rw [hinner]
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1; ext ξ₀
      rw [smul_eq_mul]; congr 2; push_cast; ring
    change (∑' k₀ : ℤ, 𝓕 φ ((eucSplitEquiv m).symm (lam₁ k₀, v'))) = 0
    simp_rw [hFubini]
    have hRange : (∑' k₀ : ℤ, 𝓕 ψ (lam₁ k₀)) = deltaHatEval1D (Set.range lam₁) ψ := by
      unfold deltaHatEval1D
      rw [← (Equiv.ofInjective lam₁ hlam_inj).tsum_eq (fun y : Set.range lam₁ => 𝓕 ψ (y : ℝ))]
      rfl
    rw [hRange]
    exact hVanish1D ψ ⟨hψ_smooth, hψ_cs, hψ_tsupp⟩
  simp_rw [hInner_zero]; exact tsum_zero

/-- Corollary: `δ̂_{Λ_prod} = 0` on `axisSlab d a₁ b₁`. -/
theorem prodPoint_fourierVanishesOn_axisSlab {d : ℕ} (hd : 2 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    {a₁ b₁ : ℝ}
    (hVanish1D : FourierVanishesOn1D (Set.range lam₁) (symBandOpen a₁ b₁)) :
    FourierVanishesOnRd d (Set.range (prodPoint d lam₁)) (axisSlab d a₁ b₁) := by
  intro φ hφ
  refine prodPoint_fourierVanishesOnRd hd hg_min hGap hVanish1D φ ⟨hφ.1, hφ.2.1, ?_⟩
  exact hφ.2.2.trans fun ξ hξ => hξ.1 (by omega)

/-! ### Section 4: Exact Cube and Euclidean-Ball Density Spectra (`prodPoint_spectra_cube_and_ball`) -/

/-! #### Part 4A: 1D Interval Counting & Asymptotic Spectrum Bounds -/

private lemma int_Icc_card_bounds {a b : ℝ} (hab : a ≤ b) :
    let S : Set ℤ := {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}
    S.Finite ∧ b - a - 1 ≤ (S.ncard : ℝ) ∧ (S.ncard : ℝ) ≤ b - a + 1 := by
  intro S
  set lo : ℤ := ⌈a⌉
  set hi : ℤ := ⌊b⌋
  have hlo1 : a ≤ (lo : ℝ) := Int.le_ceil a
  have hlo2 : (lo : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hhi1 : (hi : ℝ) ≤ b := Int.floor_le b
  have hhi2 : b - 1 < (hi : ℝ) := by linarith [Int.lt_floor_add_one b]
  have hEq : S = (Finset.Icc lo hi : Set ℤ) := by
    ext k
    simp only [S, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩,
      fun ⟨h1, h2⟩ => ⟨hlo1.trans (Int.cast_le.mpr h1), (Int.cast_le.mpr h2).trans hhi1⟩⟩
  have hFin : S.Finite := by rw [hEq]; exact (Finset.Icc lo hi).finite_toSet
  refine ⟨hFin, ?_⟩
  rw [hEq, Set.ncard_coe_finset, Int.card_Icc]
  rcases le_or_gt lo hi with hle | hgt
  · have hnn : 0 ≤ hi + 1 - lo := by omega
    have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    rw [hcast]; constructor <;> linarith
  · have hzero : (hi + 1 - lo).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hzero, Nat.cast_zero]
    have hlt_real : (hi : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast (show hi + 1 ≤ lo by omega)
    constructor <;> linarith

private lemma lam1_Icc_card_bounds {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) (a b : ℝ) (hab : a ≤ b) :
    (Set.range lam₁ ∩ Icc a b).Finite ∧
    ((Set.range lam₁ ∩ Icc a b).ncard : ℝ) ≤ (b - a) / g_min + 1 := by
  have hSep := (strictMono_of_pos_gaps hg_min hGap).2
  have hInj := (strictMono_of_pos_gaps hg_min hGap).1.injective
  set N : ℕ := Nat.floor ((b - a) / g_min) + 1
  set S : Set ℤ := {k : ℤ | lam₁ k ∈ Icc a b}
  let φ : S → Fin N := fun ⟨k, hk⟩ =>
    ⟨Nat.floor ((lam₁ k - a) / g_min), by
      have h1 : (lam₁ k - a) / g_min ≤ (b - a) / g_min :=
        div_le_div_of_nonneg_right (by linarith [hk.2]) hg_min.le
      have h2 : Nat.floor ((lam₁ k - a) / g_min) ≤ Nat.floor ((b - a) / g_min) :=
        Nat.floor_mono h1
      omega⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩ hmn
    by_contra hne
    have hmn_z : m ≠ n := fun h => hne (Subtype.ext h)
    have hfl : Nat.floor ((lam₁ m - a) / g_min) = Nat.floor ((lam₁ n - a) / g_min) :=
      congrArg Fin.val hmn
    have hm1 : (Nat.floor ((lam₁ m - a) / g_min) : ℝ) ≤ (lam₁ m - a) / g_min :=
      Nat.floor_le (div_nonneg (by linarith [hm.1]) hg_min.le)
    have hm2 : (lam₁ m - a) / g_min < (Nat.floor ((lam₁ m - a) / g_min) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn1 : (Nat.floor ((lam₁ n - a) / g_min) : ℝ) ≤ (lam₁ n - a) / g_min :=
      Nat.floor_le (div_nonneg (by linarith [hn.1]) hg_min.le)
    have hn2 : (lam₁ n - a) / g_min < (Nat.floor ((lam₁ n - a) / g_min) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfl] at hm1 hm2
    have hdiff : |(lam₁ m - a) / g_min - (lam₁ n - a) / g_min| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrew : (lam₁ m - a) / g_min - (lam₁ n - a) / g_min = (lam₁ m - lam₁ n) / g_min := by ring
    rw [hrew, abs_div, abs_of_pos hg_min, div_lt_one hg_min] at hdiff
    linarith [hSep m n hmn_z]
  have hSfin : S.Finite := Finite.of_injective φ hφ_inj
  have hImg : Set.range lam₁ ∩ Icc a b = lam₁ '' S := by
    ext y; exact ⟨fun ⟨⟨k, hk⟩, hy⟩ => ⟨k, by subst hk; exact hy, hk⟩, fun ⟨k, hk, hy⟩ => ⟨⟨k, hy⟩, by subst hy; exact hk⟩⟩
  rw [hImg]
  refine ⟨hSfin.image lam₁, ?_⟩
  rw [Set.ncard_image_of_injective S hInj]
  have hcard : S.ncard ≤ N := by
    let : Fintype S := hSfin.fintype
    have hc1 := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_fin] at hc1
    rwa [Set.ncard_eq_toFinset_card S hSfin, Set.Finite.card_toFinset]
  have hcast : (S.ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  have hfl : (Nat.floor ((b - a) / g_min) : ℝ) ≤ (b - a) / g_min :=
    Nat.floor_le (div_nonneg (by linarith) hg_min.le)
  dsimp [N] at hcast; push_cast at hcast; linarith

private lemma lam1_Ioo_Ico_Icc_diff {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) {a b : ℝ} (hab : a ≤ b) :
    let Λ₁ := Set.range lam₁
    (Λ₁ ∩ Ioo a b).Finite ∧ (Λ₁ ∩ Ico a b).Finite ∧ (Λ₁ ∩ Icc a b).Finite ∧
    (Λ₁ ∩ Ioo a b).ncard ≤ (Λ₁ ∩ Ico a b).ncard ∧
    (Λ₁ ∩ Ico a b).ncard ≤ (Λ₁ ∩ Icc a b).ncard ∧
    (Λ₁ ∩ Icc a b).ncard ≤ (Λ₁ ∩ Ico a b).ncard + 1 ∧
    (Λ₁ ∩ Icc a b).ncard ≤ (Λ₁ ∩ Ioo a b).ncard + 2 := by
  intro Λ₁
  have hfinIcc := (lam1_Icc_card_bounds hg_min hGap a b hab).1
  have hfinIco : (Λ₁ ∩ Ico a b).Finite := hfinIcc.subset (inter_subset_inter_right _ Ico_subset_Icc_self)
  have hfinIoo : (Λ₁ ∩ Ioo a b).Finite := hfinIcc.subset (inter_subset_inter_right _ Ioo_subset_Icc_self)
  have h1 : (Λ₁ ∩ Ioo a b).ncard ≤ (Λ₁ ∩ Ico a b).ncard :=
    Set.ncard_le_ncard (inter_subset_inter_right _ Ioo_subset_Ico_self) hfinIco
  have h2 : (Λ₁ ∩ Ico a b).ncard ≤ (Λ₁ ∩ Icc a b).ncard :=
    Set.ncard_le_ncard (inter_subset_inter_right _ Ico_subset_Icc_self) hfinIcc
  have h3 : (Λ₁ ∩ Icc a b).ncard ≤ (Λ₁ ∩ Ico a b).ncard + 1 := by
    have hsub : Λ₁ ∩ Icc a b ⊆ (Λ₁ ∩ Ico a b) ∪ {b} := by
      intro y ⟨hyΛ, hya, hyb⟩
      rcases eq_or_lt_of_le hyb with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hyΛ, hya, hlt⟩
    calc (Λ₁ ∩ Icc a b).ncard
        ≤ ((Λ₁ ∩ Ico a b) ∪ {b}).ncard := Set.ncard_le_ncard hsub (hfinIco.union (finite_singleton b))
      _ ≤ (Λ₁ ∩ Ico a b).ncard + ({b} : Set ℝ).ncard := Set.ncard_union_le _ _
      _ = (Λ₁ ∩ Ico a b).ncard + 1 := by simp
  have h4 : (Λ₁ ∩ Icc a b).ncard ≤ (Λ₁ ∩ Ioo a b).ncard + 2 := by
    have hsub : Λ₁ ∩ Icc a b ⊆ (Λ₁ ∩ Ioo a b) ∪ ({a} ∪ {b}) := by
      intro y ⟨hyΛ, hya, hyb⟩
      rcases eq_or_lt_of_le hya with rfl | hlta
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hyb with rfl | hltb
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hyΛ, hlta, hltb⟩
    calc (Λ₁ ∩ Icc a b).ncard
        ≤ ((Λ₁ ∩ Ioo a b) ∪ ({a} ∪ {b})).ncard :=
          Set.ncard_le_ncard hsub (hfinIoo.union ((finite_singleton a).union (finite_singleton b)))
      _ ≤ (Λ₁ ∩ Ioo a b).ncard + ({a} ∪ {b} : Set ℝ).ncard := Set.ncard_union_le _ _
      _ ≤ (Λ₁ ∩ Ioo a b).ncard + (({a} : Set ℝ).ncard + ({b} : Set ℝ).ncard) :=
          Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ = (Λ₁ ∩ Ioo a b).ncard + 2 := by simp
  exact ⟨hfinIoo, hfinIco, hfinIcc, h1, h2, h3, h4⟩

private lemma beurling1D_eventually_Ioo_bounds {lam₁ : ℤ → ℝ} {g_min Dmin Dmax : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (hBeur : beurlingSpectrum1D (Set.range lam₁) = Set.Icc Dmin Dmax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (x R : ℝ), R₀ ≤ R →
      (Dmin - ε) * (2 * R) ≤ ((Set.range lam₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) ∧
      ((Set.range lam₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) ≤ (Dmax + ε) * (2 * R) := by
  set Λ₁ : Set ℝ := Set.range lam₁
  have hLow : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ x R : ℝ, R₁ ≤ R →
      (Dmin - ε) * (2 * R) ≤ ((Λ₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) := by
    by_contra hcontra; push Not at hcontra
    have hex : ∀ k : ℕ, ∃ x R : ℝ, ((k : ℝ) + 1) ≤ R ∧
        ((Λ₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) < (Dmin - ε) * (2 * R) := fun k =>
      hcontra ((k : ℝ) + 1) (by linarith)
    choose x R hR_ge hlt using hex
    let a : ℕ → ℝ := fun k => ((Λ₁ ∩ Ico (x k - R k) (x k - R k + 2 * R k)).ncard : ℝ) / (2 * R k)
    have ha_mem : ∀ k : ℕ, a k ∈ Icc (0 : ℝ) (1 / g_min + 2) := fun k => by
      have hR1 : 1 ≤ R k := by linarith [hR_ge k]
      have h2R : 0 < 2 * R k := by linarith
      refine ⟨by positivity, ?_⟩
      have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x k - R k) (b := x k + R k) (by linarith)
      have hbd := (lam1_Icc_card_bounds hg_min hGap (x k - R k) (x k + R k) (by linarith)).2
      have hrew : x k - R k + 2 * R k = x k + R k := by ring
      have hle1 : ((Λ₁ ∩ Ico (x k - R k) (x k - R k + 2 * R k)).ncard : ℝ) ≤ (2 * R k) / g_min + 1 := by
        rw [hrew]
        have h1 : ((Λ₁ ∩ Ico (x k - R k) (x k + R k)).ncard : ℝ) ≤ ((Λ₁ ∩ Icc (x k - R k) (x k + R k)).ncard : ℝ) := by
          exact_mod_cast hdiff.2.2.2.2.1
        have h2 : x k + R k - (x k - R k) = 2 * R k := by ring
        rw [h2] at hbd; exact h1.trans hbd
      calc a k ≤ ((2 * R k) / g_min + 1) / (2 * R k) := div_le_div_of_nonneg_right hle1 h2R.le
        _ = 1 / g_min + 1 / (2 * R k) := by field_simp [h2R.ne']
        _ ≤ 1 / g_min + 2 := by
            have : 1 / (2 * R k) ≤ 1 := by rw [div_le_one h2R]; linarith
            linarith
    obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
    have h2R_top : Tendsto (fun k => 2 * R (φ k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => by linarith [hR_ge (φ k)] : ∀ k, (φ k : ℝ) + 1 ≤ 2 * R (φ k)) ?_
      exact Filter.tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hL_mem : L ∈ beurlingSpectrum1D Λ₁ := ⟨fun k => x (φ k) - R (φ k), fun k => 2 * R (φ k), h2R_top, hφ_lim⟩
    rw [hBeur] at hL_mem
    have hL_le : L ≤ Dmin - ε := by
      have hupper : ∀ k : ℕ, a (φ k) ≤ (Dmin - ε) + 2 / (2 * R (φ k)) := fun k => by
        have hR1 : 1 ≤ R (φ k) := by linarith [hR_ge (φ k)]
        have h2R : 0 < 2 * R (φ k) := by linarith
        have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x (φ k) - R (φ k)) (b := x (φ k) + R (φ k)) (by linarith)
        have hrew : x (φ k) - R (φ k) + 2 * R (φ k) = x (φ k) + R (φ k) := by ring
        have hnc : ((Λ₁ ∩ Ico (x (φ k) - R (φ k)) (x (φ k) - R (φ k) + 2 * R (φ k))).ncard : ℝ) ≤
            ((Λ₁ ∩ Ioo (x (φ k) - R (φ k)) (x (φ k) + R (φ k))).ncard : ℝ) + 2 := by
          rw [hrew]
          have h1 : (Λ₁ ∩ Ico (x (φ k) - R (φ k)) (x (φ k) + R (φ k))).ncard ≤
              (Λ₁ ∩ Ioo (x (φ k) - R (φ k)) (x (φ k) + R (φ k))).ncard + 2 :=
            hdiff.2.2.2.2.1.trans hdiff.2.2.2.2.2.2
          exact_mod_cast h1
        calc a (φ k) ≤ (((Λ₁ ∩ Ioo (x (φ k) - R (φ k)) (x (φ k) + R (φ k))).ncard : ℝ) + 2) / (2 * R (φ k)) :=
              div_le_div_of_nonneg_right hnc h2R.le
          _ ≤ ((Dmin - ε) * (2 * R (φ k)) + 2) / (2 * R (φ k)) :=
              div_le_div_of_nonneg_right (by linarith [hlt (φ k)]) h2R.le
          _ = (Dmin - ε) + 2 / (2 * R (φ k)) := by field_simp [h2R.ne']
      have hlim_rhs : Tendsto (fun k => (Dmin - ε) + 2 / (2 * R (φ k))) atTop (𝓝 (Dmin - ε)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2R_top)
      exact le_of_tendsto_of_tendsto hφ_lim hlim_rhs (Eventually.of_forall hupper)
    linarith [hL_mem.1]
  have hHigh : ∃ R₂ : ℝ, 1 ≤ R₂ ∧ ∀ x R : ℝ, R₂ ≤ R →
      ((Λ₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) ≤ (Dmax + ε) * (2 * R) := by
    by_contra hcontra; push Not at hcontra
    have hex : ∀ k : ℕ, ∃ x R : ℝ, ((k : ℝ) + 1) ≤ R ∧
        (Dmax + ε) * (2 * R) < ((Λ₁ ∩ Ioo (x - R) (x + R)).ncard : ℝ) := fun k =>
      hcontra ((k : ℝ) + 1) (by linarith)
    choose x R hR_ge hgt using hex
    let a : ℕ → ℝ := fun k => ((Λ₁ ∩ Ico (x k - R k) (x k - R k + 2 * R k)).ncard : ℝ) / (2 * R k)
    have ha_mem : ∀ k : ℕ, a k ∈ Icc (0 : ℝ) (1 / g_min + 2) := fun k => by
      have hR1 : 1 ≤ R k := by linarith [hR_ge k]
      have h2R : 0 < 2 * R k := by linarith
      refine ⟨by positivity, ?_⟩
      have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x k - R k) (b := x k + R k) (by linarith)
      have hbd := (lam1_Icc_card_bounds hg_min hGap (x k - R k) (x k + R k) (by linarith)).2
      have hrew : x k - R k + 2 * R k = x k + R k := by ring
      have hle1 : ((Λ₁ ∩ Ico (x k - R k) (x k - R k + 2 * R k)).ncard : ℝ) ≤ (2 * R k) / g_min + 1 := by
        rw [hrew]
        have h1 : ((Λ₁ ∩ Ico (x k - R k) (x k + R k)).ncard : ℝ) ≤ ((Λ₁ ∩ Icc (x k - R k) (x k + R k)).ncard : ℝ) := by
          exact_mod_cast hdiff.2.2.2.2.1
        have h2 : x k + R k - (x k - R k) = 2 * R k := by ring
        rw [h2] at hbd; exact h1.trans hbd
      calc a k ≤ ((2 * R k) / g_min + 1) / (2 * R k) := div_le_div_of_nonneg_right hle1 h2R.le
        _ = 1 / g_min + 1 / (2 * R k) := by field_simp [h2R.ne']
        _ ≤ 1 / g_min + 2 := by
            have : 1 / (2 * R k) ≤ 1 := by rw [div_le_one h2R]; linarith
            linarith
    obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
    have h2R_top : Tendsto (fun k => 2 * R (φ k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => by linarith [hR_ge (φ k)] : ∀ k, (φ k : ℝ) + 1 ≤ 2 * R (φ k)) ?_
      exact Filter.tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hL_mem : L ∈ beurlingSpectrum1D Λ₁ := ⟨fun k => x (φ k) - R (φ k), fun k => 2 * R (φ k), h2R_top, hφ_lim⟩
    rw [hBeur] at hL_mem
    have hL_ge : Dmax + ε ≤ L := by
      refine ge_of_tendsto hφ_lim (Eventually.of_forall fun k => ?_)
      have hR1 : 1 ≤ R (φ k) := by linarith [hR_ge (φ k)]
      have h2R : 0 < 2 * R (φ k) := by linarith
      have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x (φ k) - R (φ k)) (b := x (φ k) + R (φ k)) (by linarith)
      have hrew : x (φ k) - R (φ k) + 2 * R (φ k) = x (φ k) + R (φ k) := by ring
      have hnc : ((Λ₁ ∩ Ioo (x (φ k) - R (φ k)) (x (φ k) + R (φ k))).ncard : ℝ) ≤
          ((Λ₁ ∩ Ico (x (φ k) - R (φ k)) (x (φ k) - R (φ k) + 2 * R (φ k))).ncard : ℝ) := by
        rw [hrew]; exact_mod_cast hdiff.2.2.2.1
      exact (le_div_iff₀ h2R).mpr (by linarith [hgt (φ k)])
    linarith [hL_mem.2]
  obtain ⟨R₁, hR₁, hLow'⟩ := hLow
  obtain ⟨R₂, hR₂, hHigh'⟩ := hHigh
  exact ⟨max R₁ R₂, le_trans hR₁ (le_max_left _ _), fun x R hR =>
    ⟨hLow' x R ((le_max_left _ _).trans hR), hHigh' x R ((le_max_right _ _).trans hR)⟩⟩

private lemma sym1D_eventually_Ioo_bounds {lam₁ : ℤ → ℝ} {g_min dmin dmax : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (hSym : symSpectrum1D (Set.range lam₁) = Set.Icc dmin dmax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (dmin - ε) * (2 * R) ≤ ((Set.range lam₁ ∩ Ioo (-R) R).ncard : ℝ) ∧
      ((Set.range lam₁ ∩ Ioo (-R) R).ncard : ℝ) ≤ (dmax + ε) * (2 * R) := by
  set Λ₁ : Set ℝ := Set.range lam₁
  have hLow : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      (dmin - ε) * (2 * R) ≤ ((Λ₁ ∩ Ioo (-R) R).ncard : ℝ) := by
    by_contra hcontra; push Not at hcontra
    have hex : ∀ k : ℕ, ∃ R : ℝ, ((k : ℝ) + 1) ≤ R ∧
        ((Λ₁ ∩ Ioo (-R) R).ncard : ℝ) < (dmin - ε) * (2 * R) := fun k =>
      hcontra ((k : ℝ) + 1) (by linarith)
    choose R hR_ge hlt using hex
    let a : ℕ → ℝ := fun k => ((Λ₁ ∩ Icc (-(R k)) (R k)).ncard : ℝ) / (2 * R k)
    have ha_mem : ∀ k : ℕ, a k ∈ Icc (0 : ℝ) (1 / g_min + 2) := fun k => by
      have hR1 : 1 ≤ R k := by linarith [hR_ge k]
      have h2R : 0 < 2 * R k := by linarith
      refine ⟨by positivity, ?_⟩
      have hbd := (lam1_Icc_card_bounds hg_min hGap (-(R k)) (R k) (by linarith)).2
      have hrew : R k - -(R k) = 2 * R k := by ring
      rw [hrew] at hbd
      calc a k ≤ ((2 * R k) / g_min + 1) / (2 * R k) := div_le_div_of_nonneg_right hbd h2R.le
        _ = 1 / g_min + 1 / (2 * R k) := by field_simp [h2R.ne']
        _ ≤ 1 / g_min + 2 := by
            have : 1 / (2 * R k) ≤ 1 := by rw [div_le_one h2R]; linarith
            linarith
    obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
    have hR_top : Tendsto (fun k => R (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => hR_ge (φ k))
        (Filter.tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hL_mem : L ∈ symSpectrum1D Λ₁ := ⟨fun k => R (φ k), hR_top, hφ_lim⟩
    rw [hSym] at hL_mem
    have hL_le : L ≤ dmin - ε := by
      have hupper : ∀ k : ℕ, a (φ k) ≤ (dmin - ε) + 2 / (2 * R (φ k)) := fun k => by
        have hR1 : 1 ≤ R (φ k) := by linarith [hR_ge (φ k)]
        have h2R : 0 < 2 * R (φ k) := by linarith
        have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := -(R (φ k))) (b := R (φ k)) (by linarith)
        have hnc : ((Λ₁ ∩ Icc (-(R (φ k))) (R (φ k))).ncard : ℝ) ≤
            ((Λ₁ ∩ Ioo (-(R (φ k))) (R (φ k))).ncard : ℝ) + 2 := by
          exact_mod_cast hdiff.2.2.2.2.2.2
        calc a (φ k) ≤ (((Λ₁ ∩ Ioo (-(R (φ k))) (R (φ k))).ncard : ℝ) + 2) / (2 * R (φ k)) :=
              div_le_div_of_nonneg_right hnc h2R.le
          _ ≤ ((dmin - ε) * (2 * R (φ k)) + 2) / (2 * R (φ k)) :=
              div_le_div_of_nonneg_right (by linarith [hlt (φ k)]) h2R.le
          _ = (dmin - ε) + 2 / (2 * R (φ k)) := by field_simp [h2R.ne']
      have h2R_top : Tendsto (fun k => 2 * R (φ k)) atTop atTop := hR_top.const_mul_atTop (by norm_num)
      have hlim_rhs : Tendsto (fun k => (dmin - ε) + 2 / (2 * R (φ k))) atTop (𝓝 (dmin - ε)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2R_top)
      exact le_of_tendsto_of_tendsto hφ_lim hlim_rhs (Eventually.of_forall hupper)
    linarith [hL_mem.1]
  have hHigh : ∃ R₂ : ℝ, 1 ≤ R₂ ∧ ∀ R : ℝ, R₂ ≤ R →
      ((Λ₁ ∩ Ioo (-R) R).ncard : ℝ) ≤ (dmax + ε) * (2 * R) := by
    by_contra hcontra; push Not at hcontra
    have hex : ∀ k : ℕ, ∃ R : ℝ, ((k : ℝ) + 1) ≤ R ∧
        (dmax + ε) * (2 * R) < ((Λ₁ ∩ Ioo (-R) R).ncard : ℝ) := fun k =>
      hcontra ((k : ℝ) + 1) (by linarith)
    choose R hR_ge hgt using hex
    let a : ℕ → ℝ := fun k => ((Λ₁ ∩ Icc (-(R k)) (R k)).ncard : ℝ) / (2 * R k)
    have ha_mem : ∀ k : ℕ, a k ∈ Icc (0 : ℝ) (1 / g_min + 2) := fun k => by
      have hR1 : 1 ≤ R k := by linarith [hR_ge k]
      have h2R : 0 < 2 * R k := by linarith
      refine ⟨by positivity, ?_⟩
      have hbd := (lam1_Icc_card_bounds hg_min hGap (-(R k)) (R k) (by linarith)).2
      have hrew : R k - -(R k) = 2 * R k := by ring
      rw [hrew] at hbd
      calc a k ≤ ((2 * R k) / g_min + 1) / (2 * R k) := div_le_div_of_nonneg_right hbd h2R.le
        _ = 1 / g_min + 1 / (2 * R k) := by field_simp [h2R.ne']
        _ ≤ 1 / g_min + 2 := by
            have : 1 / (2 * R k) ≤ 1 := by rw [div_le_one h2R]; linarith
            linarith
    obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
    have hR_top : Tendsto (fun k => R (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => hR_ge (φ k))
        (Filter.tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hL_mem : L ∈ symSpectrum1D Λ₁ := ⟨fun k => R (φ k), hR_top, hφ_lim⟩
    rw [hSym] at hL_mem
    have hL_ge : dmax + ε ≤ L := by
      refine ge_of_tendsto hφ_lim (Eventually.of_forall fun k => ?_)
      have hR1 : 1 ≤ R (φ k) := by linarith [hR_ge (φ k)]
      have h2R : 0 < 2 * R (φ k) := by linarith
      have hdiff := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := -(R (φ k))) (b := R (φ k)) (by linarith)
      have hnc : ((Λ₁ ∩ Ioo (-(R (φ k))) (R (φ k))).ncard : ℝ) ≤
          ((Λ₁ ∩ Icc (-(R (φ k))) (R (φ k))).ncard : ℝ) := by
        exact_mod_cast (hdiff.2.2.2.1.trans hdiff.2.2.2.2.1)
      exact (le_div_iff₀ h2R).mpr (by linarith [hgt (φ k)])
    linarith [hL_mem.2]
  obtain ⟨R₁, hR₁, hLow'⟩ := hLow
  obtain ⟨R₂, hR₂, hHigh'⟩ := hHigh
  exact ⟨max R₁ R₂, le_trans hR₁ (le_max_left _ _), fun R hR =>
    ⟨hLow' R ((le_max_left _ _).trans hR), hHigh' R ((le_max_right _ _).trans hR)⟩⟩

/-! #### Part 4B: Exact Cube Spectra (`K = .cube`) -/

private lemma prodPoint_cube_ncard {m : ℕ} {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) (x : Euc (m + 1)) {R : ℝ} (hR : 0 ≤ R) :
    (Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .cube x R).ncard =
      (Set.range lam₁ ∩ Icc (x 0 - R) (x 0 + R)).ncard *
        ∏ j : Fin m, ({k : ℤ | x j.succ - R ≤ (k : ℝ) ∧ (k : ℝ) ≤ x j.succ + R}).ncard := by
  have hμ_inj : Function.Injective (prodPoint (m + 1) lam₁) := fun p q h => by
    by_contra hne
    have := prodPoint_dist_ge (by omega) hg_min hGap hne
    rw [h, dist_self] at this; linarith [lt_min hg_min zero_lt_one]
  have hlam_inj := (strictMono_of_pos_gaps hg_min hGap).1.injective
  set S₀ : Set ℤ := {k : ℤ | lam₁ k ∈ Icc (x 0 - R) (x 0 + R)}
  let Sj : Fin m → Set ℤ := fun j => {k : ℤ | x j.succ - R ≤ (k : ℝ) ∧ (k : ℝ) ≤ x j.succ + R}
  set Sprod : Set (Fin (m + 1) → ℤ) := {n | prodPoint (m + 1) lam₁ n ∈ windowSet (m + 1) .cube x R}
  have hS₀_fin : S₀.Finite := by
    have hfin := (lam1_Icc_card_bounds hg_min hGap (x 0 - R) (x 0 + R) (by linarith)).1
    exact (hfin.preimage hlam_inj.injOn).subset fun k hk => ⟨⟨k, rfl⟩, hk⟩
  have hSj_fin : ∀ j : Fin m, (Sj j).Finite := fun j =>
    (int_Icc_card_bounds (a := x j.succ - R) (b := x j.succ + R) (by linarith)).1
  have hImg_all : Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .cube x R =
      prodPoint (m + 1) lam₁ '' Sprod := by
    ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
  have hImg_0 : Set.range lam₁ ∩ Icc (x 0 - R) (x 0 + R) = lam₁ '' S₀ := by
    ext y; exact ⟨fun ⟨⟨k, hk⟩, hy⟩ => ⟨k, by subst hk; exact hy, hk⟩, fun ⟨k, hk, hy⟩ => ⟨⟨k, hy⟩, by subst hy; exact hk⟩⟩
  rw [hImg_all, hImg_0, Set.ncard_image_of_injective _ hμ_inj, Set.ncard_image_of_injective _ hlam_inj]
  let e : Sprod ≃ S₀ × ((j : Fin m) → Sj j) :=
    { toFun := fun ⟨n, hn⟩ =>
        (⟨n 0, by
            have h0 := abs_le.mp (hn 0)
            simp only [prodPoint, Fin.val_zero, ↓reduceIte] at h0
            exact ⟨by linarith, by linarith⟩⟩,
         fun j => ⟨n j.succ, by
            have hj := abs_le.mp (hn j.succ)
            rw [prodPoint_coord_pos _ _ (by intro h0; exact Fin.succ_ne_zero j (Fin.ext h0))] at hj
            exact ⟨by linarith, by linarith⟩⟩)
      invFun := fun ⟨⟨k₀, hk₀⟩, f⟩ =>
        ⟨Fin.cons k₀ (fun j => (f j).1), fun i => by
          cases i using Fin.cases with
          | zero =>
            simp only [prodPoint, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
            exact abs_le.mpr ⟨by linarith [hk₀.1], by linarith [hk₀.2]⟩
          | succ j =>
            rw [prodPoint_coord_pos _ _ (by intro h0; exact Fin.succ_ne_zero j (Fin.ext h0)), Fin.cons_succ]
            exact abs_le.mpr ⟨by linarith [(f j).2.1], by linarith [(f j).2.2]⟩⟩
      left_inv := fun ⟨n, _⟩ => by ext i; cases i using Fin.cases <;> simp
      right_inv := fun ⟨⟨k₀, _⟩, f⟩ => by ext <;> simp }
  let : Fintype S₀ := hS₀_fin.fintype
  let : ∀ j : Fin m, Fintype (Sj j) := fun j => (hSj_fin j).fintype
  let : Fintype Sprod := Fintype.ofEquiv _ e.symm
  have hSprod_fin : Sprod.Finite := Set.toFinite Sprod
  rw [Set.ncard_eq_toFinset_card Sprod hSprod_fin, Set.Finite.card_toFinset,
    Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]
  rw [Set.ncard_eq_toFinset_card S₀ hS₀_fin, Set.Finite.card_toFinset]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Set.ncard_eq_toFinset_card (Sj j) (hSj_fin j), Set.Finite.card_toFinset]

private lemma prodPoint_cube_spectra {m : ℕ} {lam₁ : ℤ → ℝ} {g_min : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    let Λprod := Set.range (prodPoint (m + 1) lam₁)
    let Λ₁ := Set.range lam₁
    beurlingSpectrumRd (m + 1) .cube Λprod = beurlingSpectrum1D Λ₁ ∧
    symSpectrumRd (m + 1) .cube Λprod = symSpectrum1D Λ₁ := by
  intro Λprod Λ₁
  have hZratio : ∀ (x : ℕ → Euc (m + 1)) (R : ℕ → ℝ), Tendsto R atTop atTop →
      Tendsto (fun k =>
        ((∏ j : Fin m, ({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℕ) : ℝ) /
          (2 * R k) ^ m) atTop (𝓝 1) := by
    intro x R hRtop
    have hlo_lim : Tendsto (fun k => (1 - 1 / (2 * R k)) ^ m) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k => 1 / (2 * R k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hRtop.const_mul_atTop (by norm_num))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow m
    have hhi_lim : Tendsto (fun k => (1 + 1 / (2 * R k)) ^ m) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k => 1 / (2 * R k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hRtop.const_mul_atTop (by norm_num))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hRtop.eventually (eventually_gt_atTop 1)] with k hk
      have h2R : 0 < 2 * R k := by linarith
      have hfac : ∀ j : Fin m, (2 * R k - 1) ≤
          (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ) := fun j => by
        have hb := (int_Icc_card_bounds (a := x k j.succ - R k) (b := x k j.succ + R k) (by linarith)).2.1
        linarith
      have hprod : (2 * R k - 1) ^ m ≤
          ∏ j : Fin m, (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ) := by
        have h1 : (∏ _j : Fin m, (2 * R k - 1)) ≤
            ∏ j : Fin m, (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ) := by
          clear hlo_lim hhi_lim hRtop
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            exact mul_le_mul (hfac j) ih
              (Finset.prod_nonneg fun _ _ => by linarith) (Nat.cast_nonneg _)
        simpa using h1
      rw [Nat.cast_prod]
      have hrew : 1 - 1 / (2 * R k) = (2 * R k - 1) / (2 * R k) := by field_simp [h2R.ne']
      rw [hrew, div_pow]
      exact div_le_div_of_nonneg_right hprod (by positivity)
    · filter_upwards [hRtop.eventually (eventually_gt_atTop 1)] with k hk
      have h2R : 0 < 2 * R k := by linarith
      have hfac : ∀ j : Fin m,
          (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ) ≤
            (2 * R k + 1) := fun j => by
        have hb := (int_Icc_card_bounds (a := x k j.succ - R k) (b := x k j.succ + R k) (by linarith)).2.2
        linarith
      have hprod : (∏ j : Fin m, (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ)) ≤
          (2 * R k + 1) ^ m := by
        have h1 : (∏ j : Fin m, (({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℝ)) ≤
            ∏ _j : Fin m, (2 * R k + 1) := by
          clear hlo_lim hhi_lim hRtop
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            exact mul_le_mul (hfac j) ih
              (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
        simpa using h1
      rw [Nat.cast_prod]
      have hrew : 1 + 1 / (2 * R k) = (2 * R k + 1) / (2 * R k) := by field_simp [h2R.ne']
      rw [hrew, div_pow]
      exact div_le_div_of_nonneg_right hprod (by positivity)
  have hFactor : ∀ (x : ℕ → Euc (m + 1)) (R : ℕ → ℝ), Tendsto R atTop atTop →
      ∀ᶠ k in atTop,
        ((Λprod ∩ windowSet (m + 1) .cube (x k) (R k)).ncard : ℝ) /
          (volume (windowSet (m + 1) .cube (x k) (R k))).toReal =
        (((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) / (2 * R k)) *
          (((∏ j : Fin m, ({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℕ) : ℝ) /
            (2 * R k) ^ m) := by
    intro x R hRtop
    filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with k hk
    rw [volume_windowSet_cube (m + 1) (x k) hk.le, ENNReal.toReal_ofReal (by positivity),
      prodPoint_cube_ncard hg_min hGap (x k) hk.le, Nat.cast_mul, pow_succ']
    ring
  constructor
  · ext L; constructor
    · rintro ⟨x, R, hRtop, hLim⟩
      have h2R_top : Tendsto (fun k => 2 * R k) atTop atTop := hRtop.const_mul_atTop (by norm_num)
      have h1D_Icc : Tendsto (fun k => ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) / (2 * R k)) atTop (𝓝 L) := by
        have hratio := hZratio x R hRtop
        have hdiv : Tendsto (fun k =>
            (((Λprod ∩ windowSet (m + 1) .cube (x k) (R k)).ncard : ℝ) /
              (volume (windowSet (m + 1) .cube (x k) (R k))).toReal) /
            (((∏ j : Fin m, ({n : ℤ | x k j.succ - R k ≤ (n : ℝ) ∧ (n : ℝ) ≤ x k j.succ + R k}).ncard : ℕ) : ℝ) /
              (2 * R k) ^ m)) atTop (𝓝 (L / 1)) :=
          hLim.div hratio one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hFactor x R hRtop, hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hF hpos
        rw [hF, mul_div_cancel_right₀ _ (by linarith)]
      have hIco_diff : Tendsto (fun k =>
          ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) / (2 * R k) -
          ((Λ₁ ∩ Ico (x k 0 - R k) (x k 0 - R k + 2 * R k)).ncard : ℝ) / (2 * R k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop h2R_top : Tendsto (fun k => (1 : ℝ) / (2 * R k)) atTop (𝓝 0))
        filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with k hk
        have hrew : x k 0 - R k + 2 * R k = x k 0 + R k := by ring
        rw [hrew, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (show 0 < 2 * R k by linarith)]
        have hd := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x k 0 - R k) (b := x k 0 + R k) (by linarith)
        have h1 : ((Λ₁ ∩ Ico (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) ≤
            ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) := by exact_mod_cast hd.2.2.2.2.1
        have h2 : ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) ≤
            ((Λ₁ ∩ Ico (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) + 1 := by exact_mod_cast hd.2.2.2.2.2.1
        rw [abs_of_nonneg (by linarith)]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      refine ⟨fun k => x k 0 - R k, fun k => 2 * R k, h2R_top, ?_⟩
      simpa using h1D_Icc.sub hIco_diff
    · rintro ⟨y, T, hTtop, hLim⟩
      let x : ℕ → Euc (m + 1) := fun k => (eucSplitEquiv m).symm (y k + T k / 2, 0)
      let R : ℕ → ℝ := fun k => T k / 2
      have hRtop : Tendsto R atTop atTop := by
        simpa [R, div_eq_inv_mul] using hTtop.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      have hx0 : ∀ k, x k 0 = y k + T k / 2 := fun k => by
        simp [x, eucSplitEquiv_symm_apply]
      have hIcc_lim : Tendsto (fun k =>
          ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) / (2 * R k)) atTop (𝓝 L) := by
        have hdiff : Tendsto (fun k =>
            ((Λ₁ ∩ Icc (x k 0 - R k) (x k 0 + R k)).ncard : ℝ) / (2 * R k) -
            ((Λ₁ ∩ Ico (y k) (y k + T k)).ncard : ℝ) / T k) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hTtop : Tendsto (fun k => (1 : ℝ) / T k) atTop (𝓝 0))
          filter_upwards [hTtop.eventually (eventually_gt_atTop 0)] with k hk
          have hlo : x k 0 - R k = y k := by rw [hx0]; dsimp [R]; ring
          have hhi : x k 0 + R k = y k + T k := by rw [hx0]; dsimp [R]; ring
          have h2R : 2 * R k = T k := by dsimp [R]; ring
          rw [hlo, hhi, h2R, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hk]
          have hd := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := y k) (b := y k + T k) (by linarith)
          have h1 : ((Λ₁ ∩ Ico (y k) (y k + T k)).ncard : ℝ) ≤ ((Λ₁ ∩ Icc (y k) (y k + T k)).ncard : ℝ) := by
            exact_mod_cast hd.2.2.2.2.1
          have h2 : ((Λ₁ ∩ Icc (y k) (y k + T k)).ncard : ℝ) ≤ ((Λ₁ ∩ Ico (y k) (y k + T k)).ncard : ℝ) + 1 := by
            exact_mod_cast hd.2.2.2.2.2.1
          rw [abs_of_nonneg (by linarith)]
          exact div_le_div_of_nonneg_right (by linarith) hk.le
        simpa using hdiff.add hLim
      refine ⟨x, R, hRtop, ?_⟩
      have hprod := hIcc_lim.mul (hZratio x R hRtop)
      rw [mul_one] at hprod
      exact hprod.congr' (by filter_upwards [hFactor x R hRtop] with k hk; exact hk.symm)
  · ext L; constructor
    · rintro ⟨R, hRtop, hLim⟩
      have hratio := hZratio (fun _ => 0) R hRtop
      have hdiv : Tendsto (fun k =>
          (((Λprod ∩ windowSet (m + 1) .cube 0 (R k)).ncard : ℝ) /
            (volume (windowSet (m + 1) .cube 0 (R k))).toReal) /
          (((∏ j : Fin m, ({n : ℤ | (0 : Euc (m + 1)) j.succ - R k ≤ (n : ℝ) ∧
              (n : ℝ) ≤ (0 : Euc (m + 1)) j.succ + R k}).ncard : ℕ) : ℝ) /
            (2 * R k) ^ m)) atTop (𝓝 (L / 1)) := hLim.div hratio one_ne_zero
      rw [div_one] at hdiv
      refine ⟨R, hRtop, hdiv.congr' ?_⟩
      filter_upwards [hFactor (fun _ => 0) R hRtop,
        hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hF hpos
      rw [hF, mul_div_cancel_right₀ _ (by linarith)]
      simp
    · rintro ⟨R, hRtop, hLim⟩
      refine ⟨R, hRtop, ?_⟩
      have hprod := hLim.mul (hZratio (fun _ => 0) R hRtop)
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [hFactor (fun _ => 0) R hRtop] with k hk
      simpa using hk.symm

/-! #### Part 4C: Gauss Lattice Ball Count in `ℝ^m` (`m ≥ 1`) -/

private lemma intLattice_ball_count {m : ℕ} (hm : 1 ≤ m) (x' : Euc m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let S : Set (Fin m → ℤ) := {k | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}
    S.Finite ∧
    windowConst m .ball * (max 0 (ρ - Real.sqrt (m : ℝ))) ^ m ≤ (S.ncard : ℝ) ∧
    (S.ncard : ℝ) ≤ windowConst m .ball * (ρ + Real.sqrt (m : ℝ)) ^ m := by
  intro S
  set s : ℝ := Real.sqrt (m : ℝ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  let emb : (Fin m → ℤ) → Euc m := fun k => WithLp.toLp 2 (fun j => (k j : ℝ))
  have hSfin : S.Finite := by
    let B : Finset (Fin m → ℤ) := Fintype.piFinset fun j => Finset.Icc ⌊x' j - ρ⌋ ⌈x' j + ρ⌉
    refine B.finite_toSet.subset fun k hk => ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hj : |(k j : ℝ) - x' j| < ρ := by
      have h1 : |(k j : ℝ) - x' j| ≤ ‖emb k - x'‖ := by
        simpa [Real.norm_eq_abs, emb] using PiLp.norm_apply_le (emb k - x') j
      exact lt_of_le_of_lt h1 hk
    rw [Finset.mem_Icc]
    have habs := abs_lt.mp hj
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  have hDisj : Set.PairwiseDisjoint (hSfin.toFinset : Set (Fin m → ℤ)) (fun k => unitCube m (emb k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext j
    have h1 := hy₁ j
    have h2 := hy₂ j
    simp only [emb] at h1 h2
    have hlt1 : (k₁ j : ℝ) < (k₂ j : ℝ) + 1 := by linarith
    have hlt2 : (k₂ j : ℝ) < (k₁ j : ℝ) + 1 := by linarith
    have h1z : k₁ j < k₂ j + 1 := by exact_mod_cast hlt1
    have h2z : k₂ j < k₁ j + 1 := by exact_mod_cast hlt2
    omega
  have hCube_diam : ∀ (k : Fin m → ℤ) (y : Euc m), y ∈ unitCube m (emb k) → ‖y - emb k‖ ≤ s := by
    intro k y hy
    have hcoord : ∀ j : Fin m, |(y - emb k) j| ≤ 1 := fun j => by
      change |y j - (k j : ℝ)| ≤ 1
      have hj := hy j; simp only [emb] at hj
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [s] using norm_le_sqrt_mul_max_coord (y - emb k) zero_le_one hcoord
  have hUpper : (S.ncard : ℝ) ≤ windowConst m .ball * (ρ + s) ^ m := by
    have hUsub : (⋃ k ∈ hSfin.toFinset, unitCube m (emb k)) ⊆ Metric.ball x' (ρ + s) := by
      refine iUnion₂_subset fun k hk y hy => ?_
      have hkS : ‖emb k - x'‖ < ρ := hSfin.mem_toFinset.mp hk
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y - x'‖ ≤ ‖y - emb k‖ + ‖emb k - x'‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - emb k) (emb k - x')
      linarith [hCube_diam k y hy]
    have hmeas : (hSfin.toFinset.card : ENNReal) ≤ volume (Metric.ball x' (ρ + s)) := by
      calc (hSfin.toFinset.card : ENNReal)
          = ∑ k ∈ hSfin.toFinset, volume (unitCube m (emb k)) := by
              simp [volume_unitCube]
        _ = volume (⋃ k ∈ hSfin.toFinset, unitCube m (emb k)) :=
              (measure_biUnion_finset (fun k₁ h₁ k₂ h₂ hne => hDisj h₁ h₂ hne)
                (fun k _ => measurableSet_unitCube m (emb k))).symm
        _ ≤ volume (Metric.ball x' (ρ + s)) := measure_mono hUsub
    have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hmeas
    rw [ENNReal.toReal_natCast] at hreal
    change (hSfin.toFinset.card : ℝ) ≤ (volume (windowSet m .ball x' (ρ + s))).toReal at hreal
    rw [volume_windowSet_toReal hm .ball x' (by linarith)] at hreal
    rwa [Set.ncard_eq_toFinset_card S hSfin]
  have hLower : windowConst m .ball * (max 0 (ρ - s)) ^ m ≤ (S.ncard : ℝ) := by
    rcases le_or_gt ρ s with hle | hgt
    · have hmax : max 0 (ρ - s) = 0 := max_eq_left (by linarith)
      rw [hmax, zero_pow (by omega), mul_zero]
      exact Nat.cast_nonneg _
    · have hmax : max 0 (ρ - s) = ρ - s := max_eq_right (by linarith)
      rw [hmax]
      have hBsub : Metric.ball x' (ρ - s) ⊆ ⋃ k ∈ hSfin.toFinset, unitCube m (emb k) := by
        intro y hy
        let k : Fin m → ℤ := fun j => Int.floor (y j)
        have hyk : y ∈ unitCube m (emb k) := fun j => by
          simp only [emb, k]; exact ⟨Int.floor_le (y j), Int.lt_floor_add_one (y j)⟩
        have hkS : k ∈ S := by
          have h1 : ‖y - x'‖ < ρ - s := by rwa [Metric.mem_ball, dist_eq_norm] at hy
          have h2 : ‖emb k - y‖ ≤ s := by rw [norm_sub_rev]; exact hCube_diam k y hyk
          have htri : ‖emb k - x'‖ ≤ ‖emb k - y‖ + ‖y - x'‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (emb k - y) (y - x')
          change ‖emb k - x'‖ < ρ
          linarith
        exact mem_iUnion₂.mpr ⟨k, hSfin.mem_toFinset.mpr hkS, hyk⟩
      have hmeas : volume (Metric.ball x' (ρ - s)) ≤ (hSfin.toFinset.card : ENNReal) := by
        calc volume (Metric.ball x' (ρ - s))
            ≤ volume (⋃ k ∈ hSfin.toFinset, unitCube m (emb k)) := measure_mono hBsub
          _ = ∑ k ∈ hSfin.toFinset, volume (unitCube m (emb k)) :=
                measure_biUnion_finset (fun k₁ h₁ k₂ h₂ hne => hDisj h₁ h₂ hne)
                  (fun k _ => measurableSet_unitCube m (emb k))
          _ = (hSfin.toFinset.card : ENNReal) := by simp [volume_unitCube]
      have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hmeas
      rw [ENNReal.toReal_natCast] at hreal
      change (volume (windowSet m .ball x' (ρ - s))).toReal ≤ (hSfin.toFinset.card : ℝ) at hreal
      rw [volume_windowSet_toReal hm .ball x' (by linarith)] at hreal
      rwa [Set.ncard_eq_toFinset_card S hSfin]
  exact ⟨hSfin, hLower, hUpper⟩

private lemma intLattice_ball_count_error {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x' : Euc m) (ρ : ℝ), 0 ≤ ρ →
      |(({k : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}).ncard : ℝ) -
        windowConst m .ball * ρ ^ m| ≤ C * (ρ + 1) ^ (m - 1) := by
  set s : ℝ := Real.sqrt (m : ℝ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  set ω : ℝ := windowConst m .ball
  have hω_pos : 0 < ω := windowConst_pos hm .ball
  set C : ℝ := max (ω * (2 * s) ^ m) (ω * (2 * s) * (m : ℝ) * (1 + s) ^ (m - 1))
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun x' ρ hρ => ?_⟩
  obtain ⟨_, hLo, hHi⟩ := intLattice_ball_count hm x' hρ
  rcases le_or_gt ρ s with hle | hgt
  · have h1 : (({k : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}).ncard : ℝ) ≤
        ω * (2 * s) ^ m :=
      hHi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) m) hω_pos.le)
    have h2 : ω * ρ ^ m ≤ ω * (2 * s) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (by linarith) m) hω_pos.le
    have habs : |(({k : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}).ncard : ℝ) - ω * ρ ^ m| ≤
        ω * (2 * s) ^ m := by
      rw [abs_le]
      have hnn1 : (0 : ℝ) ≤ (({k : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}).ncard : ℝ) :=
        Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ω * ρ ^ m := by positivity
      exact ⟨by linarith, by linarith⟩
    have hpow1 : (1 : ℝ) ≤ (ρ + 1) ^ (m - 1) := one_le_pow₀ (by linarith)
    calc _ ≤ ω * (2 * s) ^ m := habs
      _ ≤ C := le_max_left _ _
      _ ≤ C * (ρ + 1) ^ (m - 1) := le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) hpow1
  · have hmax : max 0 (ρ - s) = ρ - s := max_eq_right (by linarith)
    rw [hmax] at hLo
    have hpow_lo : (ρ - s) ^ m ≤ ρ ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have hpow_hi : ρ ^ m ≤ (ρ + s) ^ m := pow_le_pow_left₀ hρ (by linarith) m
    have habs : |(({k : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k j : ℝ)) - x'‖ < ρ}).ncard : ℝ) - ω * ρ ^ m| ≤
        ω * ((ρ + s) ^ m - (ρ - s) ^ m) := by
      rw [abs_le]
      have h1 : ω * (ρ - s) ^ m ≤ ω * ρ ^ m := mul_le_mul_of_nonneg_left hpow_lo hω_pos.le
      have h2 : ω * ρ ^ m ≤ ω * (ρ + s) ^ m := mul_le_mul_of_nonneg_left hpow_hi hω_pos.le
      exact ⟨by linarith, by linarith⟩
    have hdiff : (ρ + s) ^ m - (ρ - s) ^ m ≤ (2 * s) * (m : ℝ) * (ρ + s) ^ (m - 1) := by
      have hgeom := geom_sum₂_mul (ρ + s) (ρ - s) m
      have hsub : (ρ + s) - (ρ - s) = 2 * s := by ring
      rw [hsub] at hgeom
      rw [← hgeom]
      have hsum : (∑ i ∈ Finset.range m, (ρ + s) ^ i * (ρ - s) ^ (m - 1 - i)) ≤
          (m : ℝ) * (ρ + s) ^ (m - 1) := by
        calc (∑ i ∈ Finset.range m, (ρ + s) ^ i * (ρ - s) ^ (m - 1 - i))
            ≤ ∑ _i ∈ Finset.range m, (ρ + s) ^ (m - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i < m := Finset.mem_range.mp hi
              have h1 : (ρ - s) ^ (m - 1 - i) ≤ (ρ + s) ^ (m - 1 - i) :=
                pow_le_pow_left₀ (by linarith) (by linarith) _
              calc (ρ + s) ^ i * (ρ - s) ^ (m - 1 - i)
                  ≤ (ρ + s) ^ i * (ρ + s) ^ (m - 1 - i) := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (ρ + s) ^ (i + (m - 1 - i)) := (pow_add _ _ _).symm
                _ = (ρ + s) ^ (m - 1) := by congr 1; omega
          _ = (m : ℝ) * (ρ + s) ^ (m - 1) := by simp
      nlinarith
    have hscale : (ρ + s) ^ (m - 1) ≤ (1 + s) ^ (m - 1) * (ρ + 1) ^ (m - 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ (m - 1)
      nlinarith
    calc _ ≤ ω * ((ρ + s) ^ m - (ρ - s) ^ m) := habs
      _ ≤ ω * ((2 * s) * (m : ℝ) * (ρ + s) ^ (m - 1)) := mul_le_mul_of_nonneg_left hdiff hω_pos.le
      _ ≤ ω * ((2 * s) * (m : ℝ) * ((1 + s) ^ (m - 1) * (ρ + 1) ^ (m - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity)) hω_pos.le
      _ = (ω * (2 * s) * (m : ℝ) * (1 + s) ^ (m - 1)) * (ρ + 1) ^ (m - 1) := by ring
      _ ≤ C * (ρ + 1) ^ (m - 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! #### Part 4D: Bounded `u`-Layer-Cake Formula & Probability Weight `w(u)` -/

/-- Slice half-length `r(u) = √(1 - u^{2/m})` for `u ∈ (0, 1)` (`m = d - 1 ≥ 1`). -/
private noncomputable def sliceRadius (m : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (1 - u ^ ((2 : ℝ) / (m : ℝ)))

/-- Bounded continuous probability weight `w(u) = (2 ω_m / ω_{m+1}) r(u)` on `(0, 1)`. -/
private noncomputable def sliceWeight (m : ℕ) (u : ℝ) : ℝ :=
  (2 * windowConst m .ball / windowConst (m + 1) .ball) * sliceRadius m u

private lemma sliceRadius_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    sliceRadius m u ∈ Ioo (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / (m : ℝ) := div_pos two_pos hm_pos
  have hu_pow_pos : 0 < u ^ ((2 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hu.1 _
  have hu_pow_lt : u ^ ((2 : ℝ) / (m : ℝ)) < 1 := Real.rpow_lt_one hu.1.le hu.2 hexp_pos
  dsimp [sliceRadius]
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [Real.sqrt_lt' zero_lt_one]; linarith

private lemma continuousOn_sliceRadius {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (sliceRadius m) (Icc (0 : ℝ) 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ContinuousOn.sqrt (continuousOn_const.sub ?_)
  exact continuousOn_id.rpow_const fun _ _ => Or.inr (div_pos two_pos hm_pos).le

private lemma abs_lt_sliceRadius_iff {m : ℕ} (hm : 1 ≤ m) {t u : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    |t| < sliceRadius m u ↔ u < (1 - t ^ 2) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1t2_pos : 0 < 1 - t ^ 2 := by linarith
  have hexp1 : (0 : ℝ) < (2 : ℝ) / (m : ℝ) := div_pos two_pos hm_pos
  have hexp2 : (0 : ℝ) < (m : ℝ) / 2 := div_pos hm_pos two_pos
  have hu_pow_lt : u ^ ((2 : ℝ) / (m : ℝ)) < 1 := Real.rpow_lt_one hu.1.le hu.2 hexp1
  constructor
  · intro h
    have hsq : |t| ^ 2 < (sliceRadius m u) ^ 2 :=
      pow_lt_pow_left₀ h (abs_nonneg t) (by norm_num)
    rw [sq_abs, sliceRadius, Real.sq_sqrt (by linarith)] at hsq
    have hlt : u ^ ((2 : ℝ) / (m : ℝ)) < 1 - t ^ 2 := by linarith
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hu.1.le _) hlt hexp2
    rw [← Real.rpow_mul hu.1.le, div_mul_div_cancel₀ hm_pos.ne',
      div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hrp
    exact hrp
  · intro h
    have hrp := Real.rpow_lt_rpow hu.1.le h hexp1
    rw [← Real.rpow_mul h1t2_pos.le, mul_comm ((m : ℝ) / 2),
      div_mul_div_cancel₀ hm_pos.ne',
      div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hrp
    have hsq : t ^ 2 < 1 - u ^ ((2 : ℝ) / (m : ℝ)) := by linarith
    dsimp [sliceRadius]
    rw [Real.lt_sqrt (abs_nonneg t), sq_abs]
    exact hsq

private lemma integral_indicator_sliceRadius {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (∫ u in Ioo (0 : ℝ) 1, if |t| < sliceRadius m u then (1 : ℝ) else 0) =
      (1 - t ^ 2) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1t2_pos : 0 < 1 - t ^ 2 := by linarith
  have h1t2_le : 1 - t ^ 2 ≤ 1 := by nlinarith
  set c : ℝ := (1 - t ^ 2) ^ ((m : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos h1t2_pos _
  have hc_le : c ≤ 1 := Real.rpow_le_one h1t2_pos.le h1t2_le (by positivity)
  have hcongr : EqOn (fun u => if |t| < sliceRadius m u then (1 : ℝ) else 0)
      ((Ioo (0 : ℝ) c).indicator (fun _ => (1 : ℝ))) (Ioo (0 : ℝ) 1) := by
    intro u hu
    by_cases h : |t| < sliceRadius m u
    · have huc : u < c := (abs_lt_sliceRadius_iff hm ht hu).mp h
      simp [h, Set.indicator_of_mem (show u ∈ Ioo 0 c from ⟨hu.1, huc⟩)]
    · have huc : ¬ (u < c) := fun hlt => h ((abs_lt_sliceRadius_iff hm ht hu).mpr hlt)
      simp [h, Set.indicator_of_notMem (show u ∉ Ioo 0 c from fun hmem => huc hmem.2)]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Ioo_subset_Ioo_right hc_le),
    setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one, sub_zero]

private lemma windowConst_ball_succ_eq_integral {m : ℕ} (hm : 1 ≤ m) :
    windowConst (m + 1) .ball =
      windowConst m .ball * ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ ((m : ℝ) / 2) := by
  have hB_pre : (eucSplitEquiv m).symm ⁻¹' Metric.ball (0 : Euc (m + 1)) 1 =
      {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} := by
    ext ⟨t, y'⟩
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    have hnsq := eucSplitEquiv_norm_sq m ((eucSplitEquiv m).symm (t, y'))
    rw [MeasurableEquiv.apply_symm_apply] at hnsq
    have h0 : ((eucSplitEquiv m).symm (t, y')) 0 = t := by simp [eucSplitEquiv_symm_apply]
    rw [h0] at hnsq
    constructor
    · intro h
      have hsq : ‖(eucSplitEquiv m).symm (t, y')‖ ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
      linarith
    · intro h
      have hsq : ‖(eucSplitEquiv m).symm (t, y')‖ ^ 2 < 1 ^ 2 := by linarith
      nlinarith [norm_nonneg ((eucSplitEquiv m).symm (t, y'))]
  have hMeasS : MeasurableSet {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} := by
    rw [← hB_pre]
    exact measurableSet_ball.preimage (eucSplitEquiv m).symm.measurable
  have hVol : volume (Metric.ball (0 : Euc (m + 1)) 1) =
      ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}) := by
    rw [← (volume_preserving_eucSplitEquiv m).symm.measure_preimage measurableSet_ball.nullMeasurableSet,
      hB_pre, Measure.prod_apply hMeasS]
  have hFiber : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}) =
        (Ioo (-1 : ℝ) 1).indicator
          (fun s => ENNReal.ofReal (windowConst m .ball * (1 - s ^ 2) ^ ((m : ℝ) / 2))) t := by
    intro t
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have h1t2_pos : 0 < 1 - t ^ 2 := by linarith
      have hEq : Prod.mk t ⁻¹' {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} =
          Metric.ball (0 : Euc m) (Real.sqrt (1 - t ^ 2)) := by
        ext y'
        simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        rw [Real.lt_sqrt (norm_nonneg y')]
        constructor <;> intro h <;> linarith
      rw [hEq]
      change volume (windowSet m .ball 0 (Real.sqrt (1 - t ^ 2))) = _
      have hfin : volume (windowSet m .ball 0 (Real.sqrt (1 - t ^ 2))) ≠ ⊤ := measure_ball_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin, volume_windowSet_toReal hm .ball 0 (Real.sqrt_nonneg _)]
      congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t2_pos.le]
      congr 1; ring
    · rw [Set.indicator_of_notMem ht]
      have ht2_ge : 1 ≤ t ^ 2 := by
        have habs : 1 ≤ |t| := by
          by_contra hlt; push Not at hlt; exact ht (abs_lt.mp hlt)
        nlinarith [sq_abs t]
      have hemp : Prod.mk t ⁻¹' {p : ℝ × Euc m | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} = ∅ := by
        ext y'; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg ‖y'‖]
      rw [hemp, measure_empty]
  simp_rw [hFiber] at hVol
  rw [lintegral_indicator measurableSet_Ioo] at hVol
  have hInt : IntegrableOn (fun s : ℝ => windowConst m .ball * (1 - s ^ 2) ^ ((m : ℝ) / 2)) (Ioo (-1 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun s : ℝ => windowConst m .ball * (1 - s ^ 2) ^ ((m : ℝ) / 2)) (Icc (-1 : ℝ) 1) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
      intro s _; exact Or.inr (by positivity)
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ s ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      0 ≤ windowConst m .ball * (1 - s ^ 2) ^ ((m : ℝ) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact mul_nonneg (windowConst_pos hm .ball).le (Real.rpow_nonneg h1s _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn] at hVol
  have hInt_nn : 0 ≤ ∫ s in Ioo (-1 : ℝ) 1, windowConst m .ball * (1 - s ^ 2) ^ ((m : ℝ) / 2) :=
    integral_nonneg_of_ae hnn
  have htoReal := congrArg ENNReal.toReal hVol
  rw [ENNReal.toReal_ofReal hInt_nn] at htoReal
  change windowConst (m + 1) .ball = _ at htoReal
  rw [htoReal, integral_const_mul]

private lemma integral_sliceWeight_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (∫ u in Ioo (0 : ℝ) 1, sliceWeight m u) = 1 := by
  have hω_pos : 0 < windowConst (m + 1) .ball := windowConst_pos (by omega) .ball
  have hFub : (∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ ((m : ℝ) / 2)) =
      ∫ u in Ioo (0 : ℝ) 1, 2 * sliceRadius m u := by
    have hLHS : (∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ ((m : ℝ) / 2)) =
        ∫ t in Ioo (-1 : ℝ) 1, ∫ u in Ioo (0 : ℝ) 1, if |t| < sliceRadius m u then (1 : ℝ) else 0 :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => (integral_indicator_sliceRadius hm ht).symm
    rw [hLHS]
    let S : Set (ℝ × ℝ) := {p | |p.1| < sliceRadius m p.2}
    have hS_meas : MeasurableSet (S ∩ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
      have hsr_meas : Measurable (fun p : ℝ × ℝ => sliceRadius m p.2) := by
        have h1 : Measurable (fun u : ℝ => u ^ ((2 : ℝ) / (m : ℝ))) :=
          measurable_id.pow_const _
        exact (measurable_const.sub h1).sqrt.comp measurable_snd
      exact (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) hsr_meas).inter
        (measurableSet_Ioo.prod measurableSet_Ioo)
    have hInt_prod : Integrable (fun p : ℝ × ℝ => if |p.1| < sliceRadius m p.2 then (1 : ℝ) else 0)
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hFin : IsFiniteMeasure ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        infer_instance
      have hsr_meas : Measurable (fun p : ℝ × ℝ => sliceRadius m p.2) :=
        ((measurable_const.sub (measurable_id.pow_const _)).sqrt).comp measurable_snd
      have hmeas : Measurable (fun p : ℝ × ℝ => if |p.1| < sliceRadius m p.2 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) hsr_meas)
          measurable_const measurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      split_ifs <;> norm_num
    rw [MeasureTheory.integral_integral_swap hInt_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hr := sliceRadius_mem_Ioo hm hu
    have hcongr : EqOn (fun t => if |t| < sliceRadius m u then (1 : ℝ) else 0)
        ((Ioo (-(sliceRadius m u)) (sliceRadius m u)).indicator (fun _ => (1 : ℝ))) (Ioo (-1 : ℝ) 1) := by
      intro t _
      by_cases h : |t| < sliceRadius m u
      · simp [h, Set.indicator_of_mem (show t ∈ Ioo (-(sliceRadius m u)) (sliceRadius m u) from abs_lt.mp h)]
      · simp [h, Set.indicator_of_notMem (show t ∉ Ioo (-(sliceRadius m u)) (sliceRadius m u) from fun ht' => h (abs_lt.mpr ht'))]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Ioo_subset_Ioo (by linarith [hr.2]) hr.2.le),
      setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [hr.1]), smul_eq_mul, mul_one]
    ring
  have hVol := windowConst_ball_succ_eq_integral hm
  rw [hFub] at hVol
  have hEq : (∫ u in Ioo (0 : ℝ) 1, sliceWeight m u) =
      (windowConst m .ball * ∫ u in Ioo (0 : ℝ) 1, 2 * sliceRadius m u) / windowConst (m + 1) .ball := by
    have h1 : ∀ u : ℝ, sliceWeight m u =
        (windowConst m .ball / windowConst (m + 1) .ball) * (2 * sliceRadius m u) := fun u => by
      dsimp [sliceWeight]; ring
    simp_rw [h1, integral_const_mul]
    ring
  rw [hEq, ← hVol, div_self hω_pos.ne']

/-- **Bounded `u`-layer-cake identity for Euclidean balls in `ℝ^{m+1}` (`m ≥ 1`):**
`#(Λ_prod ∩ B_{m+1}(x, R)) / (ω_{m+1} R^{m+1})` equals
`∫ u in Ioo 0 1, (ω_m / ω_{m+1}) * (#(Λ₁ ∩ Ioo (x₀ - r(u) R) (x₀ + r(u) R)) / R) du`
up to a uniform `O(1 / R)` error! -/
private lemma prodPoint_ball_density_layerCake {m : ℕ} (hm : 1 ≤ m) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ (x : Euc (m + 1)) (R : ℝ), 1 ≤ R →
      |((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball x R).ncard : ℝ) /
          (volume (windowSet (m + 1) .ball x R)).toReal -
        ∫ u in Ioo (0 : ℝ) 1,
          (windowConst m .ball / windowConst (m + 1) .ball) *
            (((Set.range lam₁ ∩ Ioo (x 0 - sliceRadius m u * R) (x 0 + sliceRadius m u * R)).ncard : ℝ) / R)| ≤
        C_err / R := by
  obtain ⟨Cg, hCg, hGauss⟩ := intLattice_ball_count_error hm
  set ωm : ℝ := windowConst m .ball
  set ωd : ℝ := windowConst (m + 1) .ball
  have hωm_pos : 0 < ωm := windowConst_pos hm .ball
  have hωd_pos : 0 < ωd := windowConst_pos (by omega) .ball
  have hμ_inj : Function.Injective (prodPoint (m + 1) lam₁) := fun p q h => by
    by_contra hne
    have := prodPoint_dist_ge (by omega) hg_min hGap hne
    rw [h, dist_self] at this; linarith [lt_min hg_min zero_lt_one]
  have hlam_inj := (strictMono_of_pos_gaps hg_min hGap).1.injective
  set C_err : ℝ := (Cg * (2 : ℝ) ^ (m - 1) * (2 / g_min + 1)) / ωd
  refine ⟨C_err, by positivity, fun x R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  set x' : Euc m := (eucSplitEquiv m x).2
  set F_set : Set ℝ := Set.range lam₁ ∩ Ioo (x 0 - R) (x 0 + R)
  have hF_fin : F_set.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x 0 - R) (b := x 0 + R) (by linarith)).1
  set F : Finset ℝ := hF_fin.toFinset
  let fiber : ℝ → Set (Fin m → ℤ) := fun y₀ =>
    {k' : Fin m → ℤ | ‖WithLp.toLp 2 (fun j => (k' j : ℝ)) - x'‖ < Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)}
  -- 1. Decompose #(Λprod ∩ B(x, R)) = ∑ y₀ ∈ F, #(fiber y₀)
  have hCard_sum : ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball x R).ncard : ℝ) =
      ∑ y₀ ∈ F, ((fiber y₀).ncard : ℝ) := by
    set Sprod : Set (Fin (m + 1) → ℤ) := {n | prodPoint (m + 1) lam₁ n ∈ Metric.ball x R}
    have hImg : Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball x R =
        prodPoint (m + 1) lam₁ '' Sprod := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    rw [hImg, Set.ncard_image_of_injective _ hμ_inj]
    have hMem_iff : ∀ n : Fin (m + 1) → ℤ,
        n ∈ Sprod ↔ lam₁ (n 0) ∈ F_set ∧ (fun j : Fin m => n j.succ) ∈ fiber (lam₁ (n 0)) := by
      intro n
      have hnsq := eucSplitEquiv_norm_sq m (prodPoint (m + 1) lam₁ n - x)
      have h0 : (prodPoint (m + 1) lam₁ n - x) 0 = lam₁ (n 0) - x 0 := by
        change prodPoint (m + 1) lam₁ n 0 - x 0 = _; simp [prodPoint]
      have h2 : (eucSplitEquiv m (prodPoint (m + 1) lam₁ n - x)).2 =
          WithLp.toLp 2 (fun j : Fin m => (n j.succ : ℝ)) - x' := by
        ext j
        change prodPoint (m + 1) lam₁ n j.succ - x j.succ = (n j.succ : ℝ) - x j.succ
        rw [prodPoint_coord_pos _ _ (by intro h; exact Fin.succ_ne_zero j (Fin.ext h))]
      rw [h0, h2] at hnsq
      simp only [Sprod, mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, F_set, mem_inter_iff,
        mem_Ioo, fiber]
      constructor
      · intro hlt
        have hsq : (lam₁ (n 0) - x 0) ^ 2 + ‖WithLp.toLp 2 (fun j => (n j.succ : ℝ)) - x'‖ ^ 2 < R ^ 2 := by
          have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
          linarith
        have hy0_sq : (lam₁ (n 0) - x 0) ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 (fun j => (n j.succ : ℝ)) - x'‖]
        have hy0_abs : |lam₁ (n 0) - x 0| < R := by
          have : |lam₁ (n 0) - x 0| ^ 2 < R ^ 2 := by rwa [sq_abs]
          nlinarith [abs_nonneg (lam₁ (n 0) - x 0)]
        refine ⟨⟨⟨n 0, rfl⟩, by linarith [(abs_lt.mp hy0_abs).1], by linarith [(abs_lt.mp hy0_abs).2]⟩, ?_⟩
        rw [Real.lt_sqrt (norm_nonneg _)]
        linarith
      · rintro ⟨⟨_, hlo, hhi⟩, hfib⟩
        have hsq_y : (lam₁ (n 0) - x 0) ^ 2 < R ^ 2 := by
          have habs : |lam₁ (n 0) - x 0| < R := abs_lt.mpr ⟨by linarith, by linarith⟩
          have := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
          rwa [sq_abs] at this
        have hfib_sq : ‖WithLp.toLp 2 (fun j => (n j.succ : ℝ)) - x'‖ ^ 2 < R ^ 2 - (lam₁ (n 0) - x 0) ^ 2 :=
          (Real.lt_sqrt (norm_nonneg _)).mp hfib
        have hlt_sq : ‖prodPoint (m + 1) lam₁ n - x‖ ^ 2 < R ^ 2 := by linarith
        nlinarith [norm_nonneg (prodPoint (m + 1) lam₁ n - x)]
    have hFib_fin : ∀ y₀ ∈ F, (fiber y₀).Finite := fun y₀ _ =>
      (intLattice_ball_count hm x' (Real.sqrt_nonneg _)).1
    let : ∀ y₀ : F, Fintype (fiber y₀.1) := fun y₀ => (hFib_fin y₀.1 y₀.2).fintype
    let e : Sprod ≃ (y₀ : F) × fiber y₀.1 :=
      { toFun := fun ⟨n, hn⟩ =>
          ⟨⟨lam₁ (n 0), hF_fin.mem_toFinset.mpr ((hMem_iff n).mp hn).1⟩,
           ⟨fun j => n j.succ, ((hMem_iff n).mp hn).2⟩⟩
        invFun := fun ⟨⟨y₀, hy₀⟩, ⟨k', hk'⟩⟩ =>
          ⟨Fin.cons (Classical.choose (hF_fin.mem_toFinset.mp hy₀).1) k', by
            rw [hMem_iff]
            have hch : lam₁ (Classical.choose (hF_fin.mem_toFinset.mp hy₀).1) = y₀ :=
              Classical.choose_spec (hF_fin.mem_toFinset.mp hy₀).1
            simpa [hch] using ⟨hF_fin.mem_toFinset.mp hy₀, hk'⟩⟩
        left_inv := fun ⟨n, hn⟩ => by
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            exact hlam_inj (Classical.choose_spec ((hMem_iff n).mp hn).1.1)
          | succ j => simp
        right_inv := fun ⟨⟨y₀, hy₀⟩, ⟨k', hk'⟩⟩ => by
          have hch : lam₁ (Classical.choose (hF_fin.mem_toFinset.mp hy₀).1) = y₀ :=
            Classical.choose_spec (hF_fin.mem_toFinset.mp hy₀).1
          dsimp only
          apply Sigma.ext
          · exact Subtype.ext (by simp [hch])
          · refine (Subtype.heq_iff_coe_eq (fun _ => by simp [hch])).mpr ?_
            ext j; simp }
    let : Fintype Sprod := Fintype.ofEquiv _ e.symm
    have hSprod_fin : Sprod.Finite := Set.toFinite Sprod
    have hnat : Sprod.ncard = ∑ y₀ ∈ F, (fiber y₀).ncard := by
      rw [Set.ncard_eq_toFinset_card Sprod hSprod_fin, Set.Finite.card_toFinset,
        Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [Set.ncard_eq_toFinset_card (fiber y₀.1) (hFib_fin y₀.1 y₀.2), Set.Finite.card_toFinset]
    exact_mod_cast hnat
  -- 2. Main term = integral via integral_indicator_sliceRadius!
  have hMain_eq : (∑ y₀ ∈ F, ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m) / (ωd * R ^ (m + 1)) =
      ∫ u in Ioo (0 : ℝ) 1,
        (ωm / ωd) * (((Set.range lam₁ ∩ Ioo (x 0 - sliceRadius m u * R) (x 0 + sliceRadius m u * R)).ncard : ℝ) / R) := by
    have hterm : ∀ y₀ ∈ F,
        (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m =
          R ^ m * ∫ u in Ioo (0 : ℝ) 1, if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0 := fun y₀ hy₀ => by
      have hyF : y₀ ∈ F_set := hF_fin.mem_toFinset.mp hy₀
      have ht_mem : (y₀ - x 0) / R ∈ Ioo (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hR_pos]; linarith [hyF.2.1]
        · rw [div_lt_iff₀ hR_pos]; linarith [hyF.2.2]
      rw [integral_indicator_sliceRadius hm ht_mem]
      have hfac : R ^ 2 - (y₀ - x 0) ^ 2 = R ^ 2 * (1 - ((y₀ - x 0) / R) ^ 2) := by
        field_simp [hR_pos.ne']
      have h1t_nn : 0 ≤ 1 - ((y₀ - x 0) / R) ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
      rw [hfac, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le, mul_pow]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t_nn]
      congr 1; ring
    have hInt_ind : ∀ y₀ ∈ F, IntegrableOn (fun u : ℝ => if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0)
        (Ioo (0 : ℝ) 1) volume := fun y₀ _ => by
      have hsr_meas : Measurable (sliceRadius m) :=
        (measurable_const.sub (measurable_id.pow_const _)).sqrt
      have hmeas : Measurable (fun u : ℝ => if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const hsr_meas) measurable_const measurable_const
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      split_ifs <;> norm_num
    calc (∑ y₀ ∈ F, ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m) / (ωd * R ^ (m + 1))
        = (ωm * R ^ m / (ωd * R ^ (m + 1))) *
            ∑ y₀ ∈ F, ∫ u in Ioo (0 : ℝ) 1, if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0 := by
          rw [Finset.sum_congr rfl fun y₀ hy₀ => by rw [hterm y₀ hy₀]]
          simp_rw [← mul_assoc, ← Finset.mul_sum]; ring
      _ = (ωm / ωd / R) *
            ∫ u in Ioo (0 : ℝ) 1, ∑ y₀ ∈ F, if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0 := by
          rw [integral_finsetSum F hInt_ind]
          congr 1
          rw [pow_succ]; field_simp [hωd_pos.ne', (pow_pos hR_pos m).ne', hR_pos.ne']
      _ = ∫ u in Ioo (0 : ℝ) 1,
            (ωm / ωd / R) * (∑ y₀ ∈ F, if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0) :=
          (integral_const_mul _ _).symm
      _ = ∫ u in Ioo (0 : ℝ) 1,
            (ωm / ωd) * (((Set.range lam₁ ∩ Ioo (x 0 - sliceRadius m u * R) (x 0 + sliceRadius m u * R)).ncard : ℝ) / R) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
          have hr := sliceRadius_mem_Ioo hm hu
          have hsum_eq : (∑ y₀ ∈ F, if |(y₀ - x 0) / R| < sliceRadius m u then (1 : ℝ) else 0) =
              ((Set.range lam₁ ∩ Ioo (x 0 - sliceRadius m u * R) (x 0 + sliceRadius m u * R)).ncard : ℝ) := by
            classical
            rw [Finset.sum_boole]
            congr 1
            have hEq_set : (F.filter (fun y₀ => |(y₀ - x 0) / R| < sliceRadius m u) : Set ℝ) =
                Set.range lam₁ ∩ Ioo (x 0 - sliceRadius m u * R) (x 0 + sliceRadius m u * R) := by
              ext y₀
              simp only [Finset.mem_coe, Finset.mem_filter, F, hF_fin.mem_toFinset, F_set, mem_inter_iff, mem_Ioo]
              rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos, abs_lt]
              constructor
              · rintro ⟨⟨hyΛ, _, _⟩, h1, h2⟩; exact ⟨hyΛ, by linarith, by linarith⟩
              · rintro ⟨hyΛ, h1, h2⟩
                exact ⟨⟨hyΛ, by nlinarith [hr.2], by nlinarith [hr.2]⟩, by linarith, by linarith⟩
            rw [← Set.ncard_coe_finset, hEq_set]
          rw [hsum_eq]; ring
  -- 3. Bound the error ∑ y₀ ∈ F, |#(fiber y₀) - ωm √(R^2 - (y₀ - x₀)^2)^m| / (ωd R^{m+1}) ≤ C_err / R
  rw [volume_windowSet_toReal (by omega) .ball x hR_pos.le, hCard_sum, ← hMain_eq, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos (mul_pos hωd_pos (pow_pos hR_pos (m + 1)))]
  have hsum_err : |∑ y₀ ∈ F, (((fiber y₀).ncard : ℝ) - ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m)| ≤
      (F.card : ℝ) * (Cg * (2 * R) ^ (m - 1)) := by
    calc |∑ y₀ ∈ F, (((fiber y₀).ncard : ℝ) - ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m)|
        ≤ ∑ y₀ ∈ F, |((fiber y₀).ncard : ℝ) - ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y₀ ∈ F, (Cg * (2 * R) ^ (m - 1)) := by
          refine Finset.sum_le_sum fun y₀ hy₀ => ?_
          have hρ := Real.sqrt_nonneg (R ^ 2 - (y₀ - x 0) ^ 2)
          have hG := hGauss x' (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) hρ
          have hle_R : Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2) ≤ R := by
            rw [Real.sqrt_le_iff]
            exact ⟨hR_pos.le, by nlinarith [sq_nonneg (y₀ - x 0)]⟩
          have hpow : (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2) + 1) ^ (m - 1) ≤ (2 * R) ^ (m - 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) (m - 1)
          exact hG.trans (mul_le_mul_of_nonneg_left hpow hCg)
      _ = (F.card : ℝ) * (Cg * (2 * R) ^ (m - 1)) := by simp
  have hF_card : (F.card : ℝ) ≤ (2 / g_min + 1) * R := by
    have hsub : F_set ⊆ Set.range lam₁ ∩ Icc (x 0 - R) (x 0 + R) :=
      inter_subset_inter_right _ Ioo_subset_Icc_self
    have hbd := lam1_Icc_card_bounds hg_min hGap (x 0 - R) (x 0 + R) (by linarith)
    have hle1 : (F.card : ℝ) ≤ ((Set.range lam₁ ∩ Icc (x 0 - R) (x 0 + R)).ncard : ℝ) := by
      rw [← Set.ncard_eq_toFinset_card F_set hF_fin]
      exact_mod_cast Set.ncard_le_ncard hsub hbd.1
    have hrew : x 0 + R - (x 0 - R) = 2 * R := by ring
    rw [hrew] at hbd
    have hle2 := hle1.trans hbd.2
    have h1 : 2 * R / g_min + 1 ≤ (2 / g_min + 1) * R := by
      have : 2 * R / g_min = (2 / g_min) * R := by ring
      linarith
    exact hle2.trans h1
  calc |∑ y₀ ∈ F, (((fiber y₀).ncard : ℝ) - ωm * (Real.sqrt (R ^ 2 - (y₀ - x 0) ^ 2)) ^ m)| /
          (ωd * R ^ (m + 1))
      ≤ ((F.card : ℝ) * (Cg * (2 * R) ^ (m - 1))) / (ωd * R ^ (m + 1)) :=
        div_le_div_of_nonneg_right hsum_err (by positivity)
    _ ≤ (((2 / g_min + 1) * R) * (Cg * (2 * R) ^ (m - 1))) / (ωd * R ^ (m + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF_card (by positivity)) (by positivity)
    _ = C_err / R := by
        dsimp [C_err]
        rw [mul_pow]
        have hpow_eq : R * R ^ (m - 1) = R ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        have hpow_succ : R ^ (m + 1) = R ^ m * R := pow_succ R m
        rw [hpow_succ]
        have hnum : (2 / g_min + 1) * R * (Cg * (2 ^ (m - 1) * R ^ (m - 1))) =
            Cg * 2 ^ (m - 1) * (2 / g_min + 1) * (R * R ^ (m - 1)) := by ring
        rw [hnum, hpow_eq]
        field_simp [hωd_pos.ne', (pow_pos hR_pos m).ne', hR_pos.ne']

/-! #### Part 4E: Ball Spectra via DCT, Subinterval Squeezing, and Discrete IVT -/

private lemma layerCake_integrand_meas_and_bound {m : ℕ} (hm : 1 ≤ m) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (x₀ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    let g : ℝ → ℝ := fun u =>
      (windowConst m .ball / windowConst (m + 1) .ball) *
        (((Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R)).ncard : ℝ) / R)
    AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ g u ∧
      g u ≤ (windowConst m .ball / windowConst (m + 1) .ball) * (2 / g_min + 1) := by
  intro g
  have hR_pos : 0 < R := by linarith
  have hω_nn : 0 ≤ windowConst m .ball / windowConst (m + 1) .ball :=
    div_nonneg (windowConst_pos hm .ball).le (windowConst_pos (by omega) .ball).le
  set F_set : Set ℝ := Set.range lam₁ ∩ Ioo (x₀ - R) (x₀ + R)
  have hF_fin : F_set.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap (a := x₀ - R) (b := x₀ + R) (by linarith)).1
  set F : Finset ℝ := hF_fin.toFinset
  have hEq_ae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u => (windowConst m .ball / windowConst (m + 1) .ball / R) *
        ∑ y₀ ∈ F, if |(y₀ - x₀) / R| < sliceRadius m u then (1 : ℝ) else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hr := sliceRadius_mem_Ioo hm hu
    have hsum_eq : (∑ y₀ ∈ F, if |(y₀ - x₀) / R| < sliceRadius m u then (1 : ℝ) else 0) =
        ((Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R)).ncard : ℝ) := by
      classical
      rw [Finset.sum_boole]
      congr 1
      have hEq_set : (F.filter (fun y₀ => |(y₀ - x₀) / R| < sliceRadius m u) : Set ℝ) =
          Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R) := by
        ext y₀
        simp only [Finset.mem_coe, Finset.mem_filter, F, hF_fin.mem_toFinset, F_set, mem_inter_iff, mem_Ioo]
        rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos, abs_lt]
        constructor
        · rintro ⟨⟨hyΛ, _, _⟩, h1, h2⟩; exact ⟨hyΛ, by linarith, by linarith⟩
        · rintro ⟨hyΛ, h1, h2⟩
          exact ⟨⟨hyΛ, by nlinarith [hr.2], by nlinarith [hr.2]⟩, by linarith, by linarith⟩
      rw [← Set.ncard_coe_finset, hEq_set]
    dsimp [g]; rw [hsum_eq]; ring
  have hmeas_rhs : Measurable (fun u : ℝ =>
      (windowConst m .ball / windowConst (m + 1) .ball / R) *
        ∑ y₀ ∈ F, if |(y₀ - x₀) / R| < sliceRadius m u then (1 : ℝ) else 0) := by
    have hsr : Measurable (sliceRadius m) := (measurable_const.sub (measurable_id.pow_const _)).sqrt
    refine measurable_const.mul (Finset.measurable_sum F fun y₀ _ => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const hsr) measurable_const measurable_const
  refine ⟨hmeas_rhs.aestronglyMeasurable.congr hEq_ae.symm, fun u hu => ?_⟩
  have hr := sliceRadius_mem_Ioo hm hu
  refine ⟨mul_nonneg hω_nn (div_nonneg (Nat.cast_nonneg _) hR_pos.le), ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hω_nn
  have hsub : Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R) ⊆
      Set.range lam₁ ∩ Icc (x₀ - R) (x₀ + R) :=
    inter_subset_inter_right _ (fun y hy => ⟨by nlinarith [hy.1, hr.2], by nlinarith [hy.2, hr.2]⟩)
  have hbd := lam1_Icc_card_bounds hg_min hGap (x₀ - R) (x₀ + R) (by linarith)
  have hle1 : ((Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R)).ncard : ℝ) ≤
      ((Set.range lam₁ ∩ Icc (x₀ - R) (x₀ + R)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub hbd.1)
  have hrew : x₀ + R - (x₀ - R) = 2 * R := by ring
  rw [hrew] at hbd
  have hle2 : ((Set.range lam₁ ∩ Ioo (x₀ - sliceRadius m u * R) (x₀ + sliceRadius m u * R)).ncard : ℝ) ≤
      (2 / g_min + 1) * R := by
    have := hle1.trans hbd.2
    have h1 : 2 * R / g_min = (2 / g_min) * R := by ring
    linarith
  exact (div_le_iff₀ hR_pos).mpr hle2

private lemma ball_density_tendsto_of_1D_squeeze {m : ℕ} (hm : 1 ≤ m) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (x : ℕ → Euc (m + 1)) (R : ℕ → ℝ) (hRtop : Tendsto R atTop atTop) (L : ℝ)
    (hSqueeze : ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k => ((Set.range lam₁ ∩ Ioo (x k 0 - s * R k) (x k 0 + s * R k)).ncard : ℝ) /
        (2 * s * R k)) atTop (𝓝 L)) :
    Tendsto (fun k =>
      ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball (x k) (R k)).ncard : ℝ) /
        (volume (windowSet (m + 1) .ball (x k) (R k))).toReal) atTop (𝓝 L) := by
  obtain ⟨C_err, hC_err, hLC⟩ := prodPoint_ball_density_layerCake hm hg_min hGap
  let I : ℕ → ℝ := fun k =>
    ∫ u in Ioo (0 : ℝ) 1,
      (windowConst m .ball / windowConst (m + 1) .ball) *
        (((Set.range lam₁ ∩ Ioo (x k 0 - sliceRadius m u * R k) (x k 0 + sliceRadius m u * R k)).ncard : ℝ) / R k)
  have hDiff_zero : Tendsto (fun k =>
      ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball (x k) (R k)).ncard : ℝ) /
        (volume (windowSet (m + 1) .ball (x k) (R k))).toReal - I k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hRtop : Tendsto (fun k => C_err / R k) atTop (𝓝 0))
    filter_upwards [hRtop.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
    simpa [Real.norm_eq_abs, I] using hLC (x k) (R k) hk
  have hI_lim : Tendsto I atTop (𝓝 L) := by
    obtain ⟨N₀, hN₀⟩ := (hRtop.eventually (eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
    have hshift : Tendsto (fun n => I (n + N₀)) atTop (𝓝 L) := by
      have hTarget : L = ∫ u in Ioo (0 : ℝ) 1, sliceWeight m u * L := by
        rw [integral_mul_const, integral_sliceWeight_eq_one hm, one_mul]
      rw [hTarget]
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      set B : ℝ := (windowConst m .ball / windowConst (m + 1) .ball) * (2 / g_min + 1)
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
      · intro n
        exact (layerCake_integrand_meas_and_bound hm hg_min hGap (x (n + N₀) 0) (hN₀ (n + N₀) (by omega))).1
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hbd := (layerCake_integrand_meas_and_bound hm hg_min hGap (x (n + N₀) 0) (hN₀ (n + N₀) (by omega))).2 u hu
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        exact hbd.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hr := sliceRadius_mem_Ioo hm hu
        have h1 := (hSqueeze (sliceRadius m u) hr).comp (tendsto_add_atTop_nat N₀)
        have h2 := h1.const_mul (sliceWeight m u)
        refine h2.congr fun n => ?_
        dsimp [sliceWeight]
        have hr_ne : sliceRadius m u ≠ 0 := hr.1.ne'
        field_simp [hr_ne]
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  simpa using hDiff_zero.add hI_lim

private lemma beurling1D_subinterval_squeeze_endpoints {lam₁ : ℤ → ℝ} {g_min Dmin Dmax : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (hDle : Dmin ≤ Dmax)
    (hBeur : beurlingSpectrum1D (Set.range lam₁) = Set.Icc Dmin Dmax) :
    (∃ (y R : ℕ → ℝ), Tendsto R atTop atTop ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k => ((Set.range lam₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) /
        (2 * s * R k)) atTop (𝓝 Dmin)) ∧
    (∃ (y R : ℕ → ℝ), Tendsto R atTop atTop ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k => ((Set.range lam₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) /
        (2 * s * R k)) atTop (𝓝 Dmax)) := by
  set Λ₁ : Set ℝ := Set.range lam₁
  -- Split Ioo (y - R) (y + R) into left + mid + right + ≤ 2 boundary points
  have hSplit_card : ∀ (y R s : ℝ), 0 < R → s ∈ Ioo (0 : ℝ) 1 →
      ((Λ₁ ∩ Ioo (y - R) (y - s * R)).ncard : ℝ) +
      ((Λ₁ ∩ Ioo (y - s * R) (y + s * R)).ncard : ℝ) +
      ((Λ₁ ∩ Ioo (y + s * R) (y + R)).ncard : ℝ) ≤
      ((Λ₁ ∩ Ioo (y - R) (y + R)).ncard : ℝ) ∧
      ((Λ₁ ∩ Ioo (y - R) (y + R)).ncard : ℝ) ≤
      ((Λ₁ ∩ Ioo (y - R) (y - s * R)).ncard : ℝ) +
      ((Λ₁ ∩ Ioo (y - s * R) (y + s * R)).ncard : ℝ) +
      ((Λ₁ ∩ Ioo (y + s * R) (y + R)).ncard : ℝ) + 2 := by
    intro y R s hR hs
    have hL : y - R < y - s * R := by nlinarith [hs.2]
    have hM : y - s * R < y + s * R := by nlinarith [hs.1]
    have hH : y + s * R < y + R := by nlinarith [hs.2]
    set A := Λ₁ ∩ Ioo (y - R) (y - s * R)
    set B := Λ₁ ∩ Ioo (y - s * R) (y + s * R)
    set C := Λ₁ ∩ Ioo (y + s * R) (y + R)
    set T := Λ₁ ∩ Ioo (y - R) (y + R)
    have hAf : A.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap hL.le).1
    have hBf : B.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap hM.le).1
    have hCf : C.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap hH.le).1
    have hTf : T.Finite := (lam1_Ioo_Ico_Icc_diff hg_min hGap (by linarith)).1
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun z h1 h2 => by linarith [h1.2.2, h2.2.1]
    have hABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun z h1 h2 => by
      rcases h1 with h1 | h1 <;> linarith [h1.2.2, h2.2.1]
    have hSub1 : (A ∪ B) ∪ C ⊆ T := by
      rintro z ((⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩) | ⟨hz, h1, h2⟩) <;> exact ⟨hz, by linarith, by linarith⟩
    have hSub2 : T ⊆ ((A ∪ B) ∪ C) ∪ ({y - s * R} ∪ {y + s * R}) := by
      intro z ⟨hz, h1, h2⟩
      rcases lt_trichotomy z (y - s * R) with hlt1 | rfl | hgt1
      · exact Or.inl (Or.inl (Or.inl ⟨hz, h1, hlt1⟩))
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy z (y + s * R) with hlt2 | rfl | hgt2
        · exact Or.inl (Or.inl (Or.inr ⟨hz, hgt1, hlt2⟩))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inr ⟨hz, hgt2, h2⟩)
    have hUcard : ((A ∪ B) ∪ C).ncard = A.ncard + B.ncard + C.ncard := by
      rw [Set.ncard_union_eq hABC (hAf.union hBf) hCf, Set.ncard_union_eq hAB hAf hBf]
    have h1 : A.ncard + B.ncard + C.ncard ≤ T.ncard := by
      rw [← hUcard]; exact Set.ncard_le_ncard hSub1 hTf
    have h2 : T.ncard ≤ A.ncard + B.ncard + C.ncard + 2 := by
      calc T.ncard
          ≤ (((A ∪ B) ∪ C) ∪ ({y - s * R} ∪ {y + s * R})).ncard :=
            Set.ncard_le_ncard hSub2 (((hAf.union hBf).union hCf).union
              ((finite_singleton _).union (finite_singleton _)))
        _ ≤ ((A ∪ B) ∪ C).ncard + ({y - s * R} ∪ {y + s * R} : Set ℝ).ncard := Set.ncard_union_le _ _
        _ ≤ ((A ∪ B) ∪ C).ncard + (({y - s * R} : Set ℝ).ncard + ({y + s * R} : Set ℝ).ncard) :=
            Nat.add_le_add_left (Set.ncard_union_le _ _) _
        _ = A.ncard + B.ncard + C.ncard + 2 := by rw [hUcard]; simp
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Helper: given L ∈ beurlingSpectrum1D Λ₁, extract (y, R) with Ioo (y - R) (y + R) / (2R) → L
  have hExtract : ∀ L ∈ beurlingSpectrum1D Λ₁, ∃ (y R : ℕ → ℝ), Tendsto R atTop atTop ∧
      Tendsto (fun k => ((Λ₁ ∩ Ioo (y k - R k) (y k + R k)).ncard : ℝ) / (2 * R k)) atTop (𝓝 L) := by
    rintro L ⟨a, T, hTtop, hLim⟩
    refine ⟨fun k => a k + T k / 2, fun k => T k / 2, ?_, ?_⟩
    · simpa [div_eq_inv_mul] using hTtop.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    · have hdiff : Tendsto (fun k =>
          ((Λ₁ ∩ Ioo (a k + T k / 2 - T k / 2) (a k + T k / 2 + T k / 2)).ncard : ℝ) / (2 * (T k / 2)) -
          ((Λ₁ ∩ Ico (a k) (a k + T k)).ncard : ℝ) / T k) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hTtop : Tendsto (fun k => (2 : ℝ) / T k) atTop (𝓝 0))
        filter_upwards [hTtop.eventually (eventually_gt_atTop 0)] with k hk
        have hlo : a k + T k / 2 - T k / 2 = a k := by ring
        have hhi : a k + T k / 2 + T k / 2 = a k + T k := by ring
        have h2R : 2 * (T k / 2) = T k := by ring
        rw [hlo, hhi, h2R, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hk]
        have hd := lam1_Ioo_Ico_Icc_diff hg_min hGap (a := a k) (b := a k + T k) (by linarith)
        have h1 : ((Λ₁ ∩ Ioo (a k) (a k + T k)).ncard : ℝ) ≤ ((Λ₁ ∩ Ico (a k) (a k + T k)).ncard : ℝ) := by
          exact_mod_cast hd.2.2.2.1
        have h2 : ((Λ₁ ∩ Ico (a k) (a k + T k)).ncard : ℝ) ≤ ((Λ₁ ∩ Ioo (a k) (a k + T k)).ncard : ℝ) + 2 := by
          exact_mod_cast (hd.2.2.2.2.1.trans hd.2.2.2.2.2.2)
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hk.le
      simpa using hdiff.add hLim
  constructor
  · -- Dmin endpoint
    obtain ⟨y, R, hRtop, hLim⟩ := hExtract Dmin (by rw [hBeur]; exact ⟨le_rfl, hDle⟩)
    refine ⟨y, R, hRtop, fun s hs => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε * s / 4
    have hδ : 0 < δ := by positivity [hs.1]
    obtain ⟨R₀, _, hBds⟩ := beurling1D_eventually_Ioo_bounds hg_min hGap hBeur hδ
    have hev1 : ∀ᶠ k in atTop, R₀ / min s ((1 - s) / 2) + 4 / (ε * s) < R k :=
      hRtop.eventually (eventually_gt_atTop _)
    have hev2 : ∀ᶠ k in atTop, ((Λ₁ ∩ Ioo (y k - R k) (y k + R k)).ncard : ℝ) / (2 * R k) < Dmin + δ :=
      hLim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (hev1.and hev2).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hRk, hTot_lt⟩ := hN k hk
    have hmin_pos : 0 < min s ((1 - s) / 2) := lt_min hs.1 (by linarith [hs.2])
    have hR_pos : 0 < R k := by
      have : 0 < R₀ / min s ((1 - s) / 2) + 4 / (ε * s) := by positivity [hs.1]
      linarith
    have hR_ge_s : R₀ ≤ s * R k := by
      have h1 : R₀ / min s ((1 - s) / 2) ≤ R k := by
        have h4pos : 0 < 4 / (ε * s) := div_pos (by norm_num) (mul_pos hε hs.1)
        linarith
      have h2 := (div_le_iff₀ hmin_pos).mp h1
      have h3 : min s ((1 - s) / 2) ≤ s := min_le_left _ _
      nlinarith
    have hR_ge_out : R₀ ≤ ((1 - s) / 2) * R k := by
      have h1 : R₀ / min s ((1 - s) / 2) ≤ R k := by
        have h4pos : 0 < 4 / (ε * s) := div_pos (by norm_num) (mul_pos hε hs.1)
        linarith
      have h2 := (div_le_iff₀ hmin_pos).mp h1
      have h3 : min s ((1 - s) / 2) ≤ (1 - s) / 2 := min_le_right _ _
      nlinarith
    have hMid_lo := (hBds (y k) (s * R k) hR_ge_s).1
    have hLeft_lo := (hBds (y k - ((1 + s) / 2) * R k) (((1 - s) / 2) * R k) hR_ge_out).1
    have hRight_lo := (hBds (y k + ((1 + s) / 2) * R k) (((1 - s) / 2) * R k) hR_ge_out).1
    have hLeft_eq : Ioo (y k - ((1 + s) / 2) * R k - ((1 - s) / 2) * R k)
        (y k - ((1 + s) / 2) * R k + ((1 - s) / 2) * R k) = Ioo (y k - R k) (y k - s * R k) := by
      congr 1 <;> ring
    have hRight_eq : Ioo (y k + ((1 + s) / 2) * R k - ((1 - s) / 2) * R k)
        (y k + ((1 + s) / 2) * R k + ((1 - s) / 2) * R k) = Ioo (y k + s * R k) (y k + R k) := by
      congr 1 <;> ring
    rw [hLeft_eq] at hLeft_lo; rw [hRight_eq] at hRight_lo
    have hSp := (hSplit_card (y k) (R k) s hR_pos hs).1
    have hTot_ub : ((Λ₁ ∩ Ioo (y k - R k) (y k + R k)).ncard : ℝ) < (Dmin + δ) * (2 * R k) :=
      (div_lt_iff₀ (by positivity)).mp hTot_lt
    have h2sR : 0 < 2 * s * R k := by positivity [hs.1]
    have hMid_hi : ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) <
        (Dmin + δ * (2 / s - 1)) * (2 * s * R k) := by
      have hcalc : (Dmin + δ) * (2 * R k) - 2 * ((Dmin - δ) * (2 * (((1 - s) / 2) * R k))) =
          (Dmin + δ * (2 / s - 1)) * (2 * s * R k) := by
        field_simp [hs.1.ne']; ring
      linarith
    rw [Real.dist_eq, abs_lt]
    have hlo_div : Dmin - δ ≤ ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) / (2 * s * R k) :=
      (le_div_iff₀ h2sR).mpr (by linarith)
    have hhi_div : ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) / (2 * s * R k) <
        Dmin + δ * (2 / s - 1) := (div_lt_iff₀ h2sR).mpr hMid_hi
    have hδ1 : δ < ε := by dsimp [δ]; nlinarith [hs.2]
    have hδ2 : δ * (2 / s - 1) < ε := by
      dsimp [δ]
      have : ε * s / 4 * (2 / s - 1) = ε / 2 - ε * s / 4 := by field_simp [hs.1.ne']; ring
      linarith [mul_pos hε hs.1]
    exact ⟨by linarith, by linarith⟩
  · -- Dmax endpoint
    obtain ⟨y, R, hRtop, hLim⟩ := hExtract Dmax (by rw [hBeur]; exact ⟨hDle, le_rfl⟩)
    refine ⟨y, R, hRtop, fun s hs => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε * s / 4
    have hδ : 0 < δ := by positivity [hs.1]
    obtain ⟨R₀, _, hBds⟩ := beurling1D_eventually_Ioo_bounds hg_min hGap hBeur hδ
    have hev1 : ∀ᶠ k in atTop, R₀ / min s ((1 - s) / 2) + 4 / (ε * s) < R k :=
      hRtop.eventually (eventually_gt_atTop _)
    have hev2 : ∀ᶠ k in atTop, Dmax - δ < ((Λ₁ ∩ Ioo (y k - R k) (y k + R k)).ncard : ℝ) / (2 * R k) :=
      hLim.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := (hev1.and hev2).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hRk, hTot_gt⟩ := hN k hk
    have hmin_pos : 0 < min s ((1 - s) / 2) := lt_min hs.1 (by linarith [hs.2])
    have hR_pos : 0 < R k := by
      have : 0 < R₀ / min s ((1 - s) / 2) + 4 / (ε * s) := by positivity [hs.1]
      linarith
    have hR_ge_s : R₀ ≤ s * R k := by
      have h1 : R₀ / min s ((1 - s) / 2) ≤ R k := by
        have h4pos : 0 < 4 / (ε * s) := div_pos (by norm_num) (mul_pos hε hs.1)
        linarith
      have h2 := (div_le_iff₀ hmin_pos).mp h1
      have h3 : min s ((1 - s) / 2) ≤ s := min_le_left _ _
      nlinarith
    have hR_ge_out : R₀ ≤ ((1 - s) / 2) * R k := by
      have h1 : R₀ / min s ((1 - s) / 2) ≤ R k := by
        have h4pos : 0 < 4 / (ε * s) := div_pos (by norm_num) (mul_pos hε hs.1)
        linarith
      have h2 := (div_le_iff₀ hmin_pos).mp h1
      have h3 : min s ((1 - s) / 2) ≤ (1 - s) / 2 := min_le_right _ _
      nlinarith
    have hMid_hi := (hBds (y k) (s * R k) hR_ge_s).2
    have hLeft_hi := (hBds (y k - ((1 + s) / 2) * R k) (((1 - s) / 2) * R k) hR_ge_out).2
    have hRight_hi := (hBds (y k + ((1 + s) / 2) * R k) (((1 - s) / 2) * R k) hR_ge_out).2
    have hLeft_eq : Ioo (y k - ((1 + s) / 2) * R k - ((1 - s) / 2) * R k)
        (y k - ((1 + s) / 2) * R k + ((1 - s) / 2) * R k) = Ioo (y k - R k) (y k - s * R k) := by
      congr 1 <;> ring
    have hRight_eq : Ioo (y k + ((1 + s) / 2) * R k - ((1 - s) / 2) * R k)
        (y k + ((1 + s) / 2) * R k + ((1 - s) / 2) * R k) = Ioo (y k + s * R k) (y k + R k) := by
      congr 1 <;> ring
    rw [hLeft_eq] at hLeft_hi; rw [hRight_eq] at hRight_hi
    have hSp := (hSplit_card (y k) (R k) s hR_pos hs).2
    have hTot_lb : (Dmax - δ) * (2 * R k) < ((Λ₁ ∩ Ioo (y k - R k) (y k + R k)).ncard : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp hTot_gt
    have h2sR : 0 < 2 * s * R k := by positivity [hs.1]
    have hMid_lo : (Dmax - δ * (2 / s - 1)) * (2 * s * R k) - 2 <
        ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) := by
      have hcalc : (Dmax - δ) * (2 * R k) - 2 * ((Dmax + δ) * (2 * (((1 - s) / 2) * R k))) =
          (Dmax - δ * (2 / s - 1)) * (2 * s * R k) := by
        field_simp [hs.1.ne']; ring
      linarith
    rw [Real.dist_eq, abs_lt]
    have hhi_div : ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) / (2 * s * R k) ≤ Dmax + δ :=
      (div_le_iff₀ h2sR).mpr (by linarith)
    have hlo_div : Dmax - δ * (2 / s - 1) - 2 / (2 * s * R k) <
        ((Λ₁ ∩ Ioo (y k - s * R k) (y k + s * R k)).ncard : ℝ) / (2 * s * R k) := by
      rw [lt_div_iff₀ h2sR]
      have hrew : (Dmax - δ * (2 / s - 1) - 2 / (2 * s * R k)) * (2 * s * R k) =
          (Dmax - δ * (2 / s - 1)) * (2 * s * R k) - 2 := by
        field_simp [h2sR.ne', hs.1.ne']
      linarith
    have h2div : 2 / (2 * s * R k) < ε / 4 := by
      have hRk' : 4 / (ε * s) < R k := by
        have : 0 ≤ R₀ / min s ((1 - s) / 2) := by positivity
        linarith
      have h1 : 4 < R k * (ε * s) := (div_lt_iff₀ (mul_pos hε hs.1)).mp hRk'
      rw [div_lt_iff₀ h2sR]
      nlinarith
    have hδ1 : δ < ε := by dsimp [δ]; nlinarith [hs.2]
    have hδ2 : δ * (2 / s - 1) < ε / 2 := by
      dsimp [δ]
      have : ε * s / 4 * (2 / s - 1) = ε / 2 - ε * s / 4 := by field_simp [hs.1.ne']; ring
      linarith [mul_pos hε hs.1]
    exact ⟨by linarith, by linarith⟩

private lemma prodPoint_ball_spectra_subset {m : ℕ} (hm : 1 ≤ m) {lam₁ : ℤ → ℝ}
    {g_min Dmin dmin dmax Dmax : ℝ} (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (hBeur : beurlingSpectrum1D (Set.range lam₁) = Set.Icc Dmin Dmax)
    (hSym : symSpectrum1D (Set.range lam₁) = Set.Icc dmin dmax) :
    beurlingSpectrumRd (m + 1) .ball (Set.range (prodPoint (m + 1) lam₁)) ⊆ Set.Icc Dmin Dmax ∧
    symSpectrumRd (m + 1) .ball (Set.range (prodPoint (m + 1) lam₁)) ⊆ Set.Icc dmin dmax := by
  obtain ⟨C_err, hC_err, hLC⟩ := prodPoint_ball_density_layerCake hm hg_min hGap
  set ωm : ℝ := windowConst m .ball
  set ωd : ℝ := windowConst (m + 1) .ball
  have hωm_pos : 0 < ωm := windowConst_pos hm .ball
  have hωd_pos : 0 < ωd := windowConst_pos (by omega) .ball
  set C_cap : ℝ := (ωm / ωd) * (2 / g_min + 1)
  set C_w : ℝ := 2 * ωm / ωd
  have hC_cap_pos : 0 < C_cap := by positivity
  have hC_w_pos : 0 < C_w := by positivity
  have hsw_le : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ sliceWeight m u ∧ sliceWeight m u ≤ C_w := fun u hu => by
    have hr := sliceRadius_mem_Ioo hm hu
    dsimp [sliceWeight, C_w]
    exact ⟨mul_nonneg (by positivity) hr.1.le, mul_le_of_le_one_right (by positivity) hr.2.le⟩
  have hsw_int : IntegrableOn (sliceWeight m) (Ioo (0 : ℝ) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hmeas : Measurable (sliceWeight m) :=
      measurable_const.mul ((measurable_const.sub (measurable_id.pow_const _)).sqrt)
    refine Integrable.of_bound hmeas.aestronglyMeasurable C_w ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hsw_le u hu).1]
    exact (hsw_le u hu).2
  -- Generic probability-average sandwich lemma for any sequence (x, R) whose 1D counts satisfy bounds on [lo, hi]
  have hAvg_bounds : ∀ (x : ℕ → Euc (m + 1)) (R : ℕ → ℝ) (L lo hi : ℝ),
      Tendsto R atTop atTop →
      Tendsto (fun k =>
        ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball (x k) (R k)).ncard : ℝ) /
          (volume (windowSet (m + 1) .ball (x k) (R k))).toReal) atTop (𝓝 L) →
      (∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ k : ℕ, ∀ r : ℝ, R₀ ≤ r →
        (lo - ε) * (2 * r) ≤ ((Set.range lam₁ ∩ Ioo (x k 0 - r) (x k 0 + r)).ncard : ℝ) ∧
        ((Set.range lam₁ ∩ Ioo (x k 0 - r) (x k 0 + r)).ncard : ℝ) ≤ (hi + ε) * (2 * r)) →
      lo ≤ L ∧ L ≤ hi := by
    intro x R L lo hi hRtop hLim hBds
    have hLo : lo ≤ L := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η : ℝ := min (1 / 2) (ε / (2 * (C_w * (|lo| + ε / 2) + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨R₀, hR₀, hB⟩ := hBds (ε / 2) (half_pos hε)
      have hrη_pos : 0 < sliceRadius m (1 - η) :=
        (sliceRadius_mem_Ioo hm ⟨by linarith, by linarith⟩).1
      have hLim_ge : ∀ᶠ k in atTop,
          lo - ε / 2 - C_w * (|lo| + ε / 2) * η - C_err / R k ≤
            ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball (x k) (R k)).ncard : ℝ) /
              (volume (windowSet (m + 1) .ball (x k) (R k))).toReal := by
        filter_upwards [hRtop.eventually (eventually_ge_atTop (max 1 (R₀ / sliceRadius m (1 - η))))] with k hk
        have hRk1 : 1 ≤ R k := le_trans (le_max_left _ _) hk
        have hErr := (abs_le.mp (hLC (x k) (R k) hRk1)).1
        let g : ℝ → ℝ := fun u =>
          (ωm / ωd) * (((Set.range lam₁ ∩ Ioo (x k 0 - sliceRadius m u * R k) (x k 0 + sliceRadius m u * R k)).ncard : ℝ) / R k)
        have hg_mb := layerCake_integrand_meas_and_bound hm hg_min hGap (x k 0) hRk1
        have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          refine Integrable.of_bound hg_mb.1 C_cap ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_mb.2 u hu).1]
          exact (hg_mb.2 u hu).2
        have hIoo_split : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 - η) ∪ Ico (1 - η) 1 := by
          ext u; simp only [mem_Ioo, mem_union, mem_Ico]
          constructor
          · intro ⟨h1, h2⟩
            rcases lt_or_ge u (1 - η) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        have hDisj : Disjoint (Ioo (0 : ℝ) (1 - η)) (Ico (1 - η) 1) :=
          Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
        have hSplit_g : (∫ u in Ioo (0 : ℝ) 1, g u) =
            (∫ u in Ioo (0 : ℝ) (1 - η), g u) + (∫ u in Ico (1 - η) 1, g u) := by
          rw [hIoo_split, setIntegral_union hDisj measurableSet_Ico
            (hg_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
            (hg_int.mono_set (Ico_subset_Ioo_left (by linarith)))]
        have hTail_g_nn : 0 ≤ ∫ u in Ico (1 - η) 1, g u :=
          setIntegral_nonneg measurableSet_Ico fun u hu => (hg_mb.2 u ⟨by linarith [hu.1], hu.2⟩).1
        have hMain_ge : (∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u * (lo - ε / 2)) ≤
            ∫ u in Ioo (0 : ℝ) (1 - η), g u := by
          refine setIntegral_mono_on (hsw_int.mono_set (Ioo_subset_Ioo_right (by linarith)) |>.mul_const _)
            (hg_int.mono_set (Ioo_subset_Ioo_right (by linarith))) measurableSet_Ioo fun u hu => ?_
          have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
          have hr_ge : sliceRadius m (1 - η) ≤ sliceRadius m u := by
            dsimp [sliceRadius]
            refine Real.sqrt_le_sqrt ?_
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hpow := Real.rpow_le_rpow hu.1.le hu.2.le (div_pos two_pos hm_pos).le
            linarith
          have hrR : R₀ ≤ sliceRadius m u * R k := by
            have h1 := (div_le_iff₀ hrη_pos).mp (le_trans (le_max_right _ _) hk)
            nlinarith [show 0 < R k by linarith]
          have hlo_u := (hB k (sliceRadius m u * R k) hrR).1
          have hRk_pos : 0 < R k := by linarith
          dsimp [g, sliceWeight]
          have h1 : (2 * ωm / ωd) * sliceRadius m u * (lo - ε / 2) =
              (ωm / ωd) * (((lo - ε / 2) * (2 * (sliceRadius m u * R k))) / R k) := by
            field_simp [hωd_pos.ne', hRk_pos.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo_u hRk_pos.le) (by positivity)
        have hSplit_w : (∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u) =
            1 - ∫ u in Ico (1 - η) 1, sliceWeight m u := by
          have h1 : (∫ u in Ioo (0 : ℝ) 1, sliceWeight m u) =
              (∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u) + ∫ u in Ico (1 - η) 1, sliceWeight m u := by
            rw [hIoo_split, setIntegral_union hDisj measurableSet_Ico
              (hsw_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
              (hsw_int.mono_set (Ico_subset_Ioo_left (by linarith)))]
          rw [integral_sliceWeight_eq_one hm] at h1
          linarith
        have hTail_w_le : (∫ u in Ico (1 - η) 1, sliceWeight m u) ≤ C_w * η := by
          have hle : (∫ u in Ico (1 - η) 1, sliceWeight m u) ≤ ∫ _u in Ico (1 - η) 1, C_w :=
            setIntegral_mono_on (hsw_int.mono_set (Ico_subset_Ioo_left (by linarith)))
              (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico fun u hu => (hsw_le u ⟨by linarith [hu.1], hu.2⟩).2
          rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle
          linarith
        have hTail_w_nn : 0 ≤ ∫ u in Ico (1 - η) 1, sliceWeight m u :=
          setIntegral_nonneg measurableSet_Ico fun u hu => (hsw_le u ⟨by linarith [hu.1], hu.2⟩).1
        rw [integral_mul_const, hSplit_w] at hMain_ge
        have hlo_est : lo - ε / 2 - C_w * (|lo| + ε / 2) * η ≤
            (1 - ∫ u in Ico (1 - η) 1, sliceWeight m u) * (lo - ε / 2) := by
          have habs : |lo - ε / 2| ≤ |lo| + ε / 2 := by
            have := abs_sub lo (ε / 2); rwa [abs_of_pos (half_pos hε)] at this
          have h1 : (∫ u in Ico (1 - η) 1, sliceWeight m u) * (lo - ε / 2) ≤
              C_w * (|lo| + ε / 2) * η := by
            have hle1 : (lo - ε / 2) ≤ |lo| + ε / 2 := (le_abs_self _).trans habs
            calc (∫ u in Ico (1 - η) 1, sliceWeight m u) * (lo - ε / 2)
                ≤ (∫ u in Ico (1 - η) 1, sliceWeight m u) * (|lo| + ε / 2) :=
                  mul_le_mul_of_nonneg_left hle1 hTail_w_nn
              _ ≤ (C_w * η) * (|lo| + ε / 2) :=
                  mul_le_mul_of_nonneg_right hTail_w_le (by positivity)
              _ = C_w * (|lo| + ε / 2) * η := by ring
          linarith
        linarith
      have hRHS_lim : Tendsto (fun k => lo - ε / 2 - C_w * (|lo| + ε / 2) * η - C_err / R k) atTop
          (𝓝 (lo - ε / 2 - C_w * (|lo| + ε / 2) * η)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hRtop)
      have hL_ge := le_of_tendsto_of_tendsto hRHS_lim hLim hLim_ge
      have hη_bd : C_w * (|lo| + ε / 2) * η ≤ ε / 2 := by
        have hη1 : η ≤ ε / (2 * (C_w * (|lo| + ε / 2) + 1)) := min_le_right _ _
        have h1 : C_w * (|lo| + ε / 2) * η ≤
            (C_w * (|lo| + ε / 2) + 1) * (ε / (2 * (C_w * (|lo| + ε / 2) + 1))) :=
          mul_le_mul (by linarith) hη1 hη_pos.le (by positivity)
        have h2 : (C_w * (|lo| + ε / 2) + 1) * (ε / (2 * (C_w * (|lo| + ε / 2) + 1))) = ε / 2 := by
          field_simp [(show C_w * (|lo| + ε / 2) + 1 ≠ 0 by positivity)]
        linarith
      linarith
    -- Upper bound L ≤ hi (same structure)
    have hHi : L ≤ hi := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η : ℝ := min (1 / 2) (ε / (2 * (C_cap + C_w * (|hi| + ε / 2) + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨R₀, hR₀, hB⟩ := hBds (ε / 2) (half_pos hε)
      have hrη_pos : 0 < sliceRadius m (1 - η) :=
        (sliceRadius_mem_Ioo hm ⟨by linarith, by linarith⟩).1
      have hLim_le : ∀ᶠ k in atTop,
          ((Set.range (prodPoint (m + 1) lam₁) ∩ windowSet (m + 1) .ball (x k) (R k)).ncard : ℝ) /
            (volume (windowSet (m + 1) .ball (x k) (R k))).toReal ≤
            hi + ε / 2 + (C_cap + C_w * (|hi| + ε / 2)) * η + C_err / R k := by
        filter_upwards [hRtop.eventually (eventually_ge_atTop (max 1 (R₀ / sliceRadius m (1 - η))))] with k hk
        have hRk1 : 1 ≤ R k := le_trans (le_max_left _ _) hk
        have hErr := (abs_le.mp (hLC (x k) (R k) hRk1)).2
        let g : ℝ → ℝ := fun u =>
          (ωm / ωd) * (((Set.range lam₁ ∩ Ioo (x k 0 - sliceRadius m u * R k) (x k 0 + sliceRadius m u * R k)).ncard : ℝ) / R k)
        have hg_mb := layerCake_integrand_meas_and_bound hm hg_min hGap (x k 0) hRk1
        have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          refine Integrable.of_bound hg_mb.1 C_cap ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_mb.2 u hu).1]
          exact (hg_mb.2 u hu).2
        have hIoo_split : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 - η) ∪ Ico (1 - η) 1 := by
          ext u; simp only [mem_Ioo, mem_union, mem_Ico]
          constructor
          · intro ⟨h1, h2⟩
            rcases lt_or_ge u (1 - η) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        have hDisj : Disjoint (Ioo (0 : ℝ) (1 - η)) (Ico (1 - η) 1) :=
          Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
        have hSplit_g : (∫ u in Ioo (0 : ℝ) 1, g u) =
            (∫ u in Ioo (0 : ℝ) (1 - η), g u) + (∫ u in Ico (1 - η) 1, g u) := by
          rw [hIoo_split, setIntegral_union hDisj measurableSet_Ico
            (hg_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
            (hg_int.mono_set (Ico_subset_Ioo_left (by linarith)))]
        have hTail_g_le : (∫ u in Ico (1 - η) 1, g u) ≤ C_cap * η := by
          have hle : (∫ u in Ico (1 - η) 1, g u) ≤ ∫ _u in Ico (1 - η) 1, C_cap :=
            setIntegral_mono_on (hg_int.mono_set (Ico_subset_Ioo_left (by linarith)))
              (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico fun u hu => (hg_mb.2 u ⟨by linarith [hu.1], hu.2⟩).2
          rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle
          linarith
        have hMain_le : (∫ u in Ioo (0 : ℝ) (1 - η), g u) ≤
            ∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u * (hi + ε / 2) := by
          refine setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
            (hsw_int.mono_set (Ioo_subset_Ioo_right (by linarith)) |>.mul_const _) measurableSet_Ioo fun u hu => ?_
          have hr_ge : sliceRadius m (1 - η) ≤ sliceRadius m u := by
            dsimp [sliceRadius]
            refine Real.sqrt_le_sqrt ?_
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hpow := Real.rpow_le_rpow hu.1.le hu.2.le (div_pos two_pos hm_pos).le
            linarith
          have hrR : R₀ ≤ sliceRadius m u * R k := by
            have h1 := (div_le_iff₀ hrη_pos).mp (le_trans (le_max_right _ _) hk)
            nlinarith [show 0 < R k by linarith]
          have hhi_u := (hB k (sliceRadius m u * R k) hrR).2
          have hRk_pos : 0 < R k := by linarith
          dsimp [g, sliceWeight]
          have h1 : (2 * ωm / ωd) * sliceRadius m u * (hi + ε / 2) =
              (ωm / ωd) * (((hi + ε / 2) * (2 * (sliceRadius m u * R k))) / R k) := by
            field_simp [hωd_pos.ne', hRk_pos.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhi_u hRk_pos.le) (by positivity)
        have hSplit_w : (∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u) =
            1 - ∫ u in Ico (1 - η) 1, sliceWeight m u := by
          have h1 : (∫ u in Ioo (0 : ℝ) 1, sliceWeight m u) =
              (∫ u in Ioo (0 : ℝ) (1 - η), sliceWeight m u) + ∫ u in Ico (1 - η) 1, sliceWeight m u := by
            rw [hIoo_split, setIntegral_union hDisj measurableSet_Ico
              (hsw_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
              (hsw_int.mono_set (Ico_subset_Ioo_left (by linarith)))]
          rw [integral_sliceWeight_eq_one hm] at h1
          linarith
        have hTail_w_le : (∫ u in Ico (1 - η) 1, sliceWeight m u) ≤ C_w * η := by
          have hle : (∫ u in Ico (1 - η) 1, sliceWeight m u) ≤ ∫ _u in Ico (1 - η) 1, C_w :=
            setIntegral_mono_on (hsw_int.mono_set (Ico_subset_Ioo_left (by linarith)))
              (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico fun u hu => (hsw_le u ⟨by linarith [hu.1], hu.2⟩).2
          rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle
          linarith
        have hTail_w_nn : 0 ≤ ∫ u in Ico (1 - η) 1, sliceWeight m u :=
          setIntegral_nonneg measurableSet_Ico fun u hu => (hsw_le u ⟨by linarith [hu.1], hu.2⟩).1
        rw [integral_mul_const, hSplit_w] at hMain_le
        have hhi_est : (1 - ∫ u in Ico (1 - η) 1, sliceWeight m u) * (hi + ε / 2) ≤
            hi + ε / 2 + C_w * (|hi| + ε / 2) * η := by
          have h1 : -(hi + ε / 2) ≤ |hi| + ε / 2 := by linarith [neg_le_abs hi]
          have h2 : (∫ u in Ico (1 - η) 1, sliceWeight m u) * (-(hi + ε / 2)) ≤
              C_w * (|hi| + ε / 2) * η :=
            calc (∫ u in Ico (1 - η) 1, sliceWeight m u) * (-(hi + ε / 2))
                ≤ (∫ u in Ico (1 - η) 1, sliceWeight m u) * (|hi| + ε / 2) :=
                  mul_le_mul_of_nonneg_left h1 hTail_w_nn
              _ ≤ (C_w * η) * (|hi| + ε / 2) :=
                  mul_le_mul_of_nonneg_right hTail_w_le (by positivity)
              _ = C_w * (|hi| + ε / 2) * η := by ring
          linarith
        linarith
      have hRHS_lim : Tendsto (fun k => hi + ε / 2 + (C_cap + C_w * (|hi| + ε / 2)) * η + C_err / R k) atTop
          (𝓝 (hi + ε / 2 + (C_cap + C_w * (|hi| + ε / 2)) * η)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hRtop)
      have hL_le := le_of_tendsto_of_tendsto hLim hRHS_lim hLim_le
      have hη_bd : (C_cap + C_w * (|hi| + ε / 2)) * η ≤ ε / 2 := by
        have hη1 : η ≤ ε / (2 * (C_cap + C_w * (|hi| + ε / 2) + 1)) := min_le_right _ _
        have h1 : (C_cap + C_w * (|hi| + ε / 2)) * η ≤
            (C_cap + C_w * (|hi| + ε / 2) + 1) * (ε / (2 * (C_cap + C_w * (|hi| + ε / 2) + 1))) :=
          mul_le_mul (by linarith) hη1 hη_pos.le (by positivity)
        have h2 : (C_cap + C_w * (|hi| + ε / 2) + 1) * (ε / (2 * (C_cap + C_w * (|hi| + ε / 2) + 1))) = ε / 2 := by
          field_simp [(show C_cap + C_w * (|hi| + ε / 2) + 1 ≠ 0 by positivity)]
        linarith
      linarith
    exact ⟨hLo, hHi⟩
  constructor
  · rintro L ⟨x, R, hRtop, hLim⟩
    refine hAvg_bounds x R L Dmin Dmax hRtop hLim fun ε hε => ?_
    obtain ⟨R₀, hR₀, hB⟩ := beurling1D_eventually_Ioo_bounds hg_min hGap hBeur hε
    exact ⟨R₀, hR₀, fun k r hr => hB (x k 0) r hr⟩
  · rintro L ⟨R, hRtop, hLim⟩
    refine hAvg_bounds (fun _ => 0) R L dmin dmax hRtop hLim fun ε hε => ?_
    obtain ⟨R₀, hR₀, hB⟩ := sym1D_eventually_Ioo_bounds hg_min hGap hSym hε
    refine ⟨R₀, hR₀, fun _ r hr => ?_⟩
    simpa using hB r hr

private lemma discrete_ivt {a : ℕ → ℝ} {N : ℕ} {L η : ℝ} (hη : 0 ≤ η)
    (h0 : a 0 ≤ L) (hN : L ≤ a N) (hstep : ∀ i < N, |a (i + 1) - a i| ≤ η) :
    ∃ i ≤ N, |a i - L| ≤ η := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun i => a i ≤ L)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), h0⟩
  set i₀ : ℕ := S.max' ⟨0, h0S⟩
  have hi₀_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
  have hi₀_leN : i₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem.1)
  have hi₀_leL : a i₀ ≤ L := hi₀_mem.2
  rcases eq_or_lt_of_le hi₀_leN with heq | hlt
  · exact ⟨i₀, hi₀_leN, by rw [show a i₀ = L by rw [heq] at hi₀_leL ⊢; linarith, sub_self, abs_zero]; exact hη⟩
  · have hsucc_gt : L < a (i₀ + 1) := by
      by_contra hle; push Not at hle
      have hmem : i₀ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := S.le_max' (i₀ + 1) hmem
      omega
    have hst := (abs_le.mp (hstep i₀ hlt)).2
    exact ⟨i₀, hi₀_leN, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma ball_density_step_bound {d : ℕ} (hd : 1 ≤ d) {Λ : Set (Euc d)}
    (hUD : UniformlyDiscreteRd d Λ) :
    ∃ C_step : ℝ, 0 ≤ C_step ∧ ∀ (x₁ x₂ : Euc d) (R₁ R₂ : ℝ),
      max 4 (2 * (Classical.choose hUD) + 4) ≤ R₁ →
      max 4 (2 * (Classical.choose hUD) + 4) ≤ R₂ →
      dist x₁ x₂ ≤ 1 → |R₁ - R₂| ≤ 1 →
      |((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ) / (volume (windowSet d .ball x₁ R₁)).toReal -
       ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) / (volume (windowSet d .ball x₂ R₂)).toReal| ≤
        C_step / min R₁ R₂ := by
  set s₀ : ℝ := Classical.choose hUD
  have hs₀ : 0 < s₀ := (Classical.choose_spec hUD).1
  have hSep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → s₀ ≤ dist x y := (Classical.choose_spec hUD).2
  set ω : ℝ := windowConst d .ball
  have hω : 0 < ω := windowConst_pos hd .ball
  set Cball : ℝ := 1 / (s₀ / 2) ^ d
  have hCball : 0 < Cball := by positivity
  set C_step : ℝ := (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1) +
      2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) * 2
  refine ⟨C_step, by positivity, fun x₁ x₂ R₁ R₂ hR₁ hR₂ hdx hdR => ?_⟩
  have hR₁_pos : 0 < R₁ := by linarith [le_max_left 4 (2 * s₀ + 4)]
  have hR₂_pos : 0 < R₂ := by linarith [le_max_left 4 (2 * s₀ + 4)]
  have hmin_pos : 0 < min R₁ R₂ := lt_min hR₁_pos hR₂_pos
  have hR₁_ge_s : s₀ / 2 + 2 ≤ R₁ := by linarith [le_max_right 4 (2 * s₀ + 4)]
  have hpack₁ := ball_packing_window_and_shell hd hs₀ hSep .ball x₁
  have hpack₂ := ball_packing_window_and_shell hd hs₀ hSep .ball x₂
  -- 1. Inclusion B(x₁, R₁ - 2) ⊆ B(x₂, R₂) ⊆ B(x₁, R₁ + 2)
  have hSub_lo : windowSet d .ball x₁ (R₁ - 2) ⊆ windowSet d .ball x₂ R₂ := fun y hy => by
    change y ∈ Metric.ball x₁ (R₁ - 2) at hy
    change y ∈ Metric.ball x₂ R₂
    rw [Metric.mem_ball] at hy ⊢
    have := (abs_le.mp hdR).2
    have htri := dist_triangle y x₁ x₂
    linarith
  have hSub_hi : windowSet d .ball x₂ R₂ ⊆ windowSet d .ball x₁ (R₁ + 2) := fun y hy => by
    change y ∈ Metric.ball x₂ R₂ at hy
    change y ∈ Metric.ball x₁ (R₁ + 2)
    rw [Metric.mem_ball] at hy ⊢
    have := (abs_le.mp hdR).1
    have htri := dist_triangle y x₂ x₁
    rw [dist_comm x₂ x₁] at htri
    linarith
  have hCard_diff : |((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ) - ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ)| ≤
      Cball * ((R₁ + 2 + s₀ / 2) ^ d - (R₁ - 2 - s₀ / 2) ^ d) := by
    have h1 : (Λ ∩ windowSet d .ball x₁ (R₁ - 2)).ncard ≤ (Λ ∩ windowSet d .ball x₂ R₂).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ hSub_lo) (hpack₂.1 R₂)
    have h2 : (Λ ∩ windowSet d .ball x₂ R₂).ncard ≤ (Λ ∩ windowSet d .ball x₁ (R₁ + 2)).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ hSub_hi) (hpack₁.1 (R₁ + 2))
    have h3 : (Λ ∩ windowSet d .ball x₁ (R₁ - 2)).ncard ≤ (Λ ∩ windowSet d .ball x₁ R₁).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ (windowSet_mono .ball x₁ (by linarith))) (hpack₁.1 R₁)
    have h4 : (Λ ∩ windowSet d .ball x₁ R₁).ncard ≤ (Λ ∩ windowSet d .ball x₁ (R₁ + 2)).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right _ (windowSet_mono .ball x₁ (by linarith))) (hpack₁.1 (R₁ + 2))
    have hU : (Λ ∩ windowSet d .ball x₁ (R₁ - 2)) ∪
        (Λ ∩ (windowSet d .ball x₁ (R₁ + 2) \ windowSet d .ball x₁ (R₁ - 2))) =
        Λ ∩ windowSet d .ball x₁ (R₁ + 2) := by
      ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb, _⟩)
        · exact ⟨ha, windowSet_mono .ball x₁ (by linarith) hb⟩
        · exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩
        by_cases hc : y ∈ windowSet d .ball x₁ (R₁ - 2)
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inr ⟨ha, hb, hc⟩
    have hD : Disjoint (Λ ∩ windowSet d .ball x₁ (R₁ - 2))
        (Λ ∩ (windowSet d .ball x₁ (R₁ + 2) \ windowSet d .ball x₁ (R₁ - 2))) :=
      Set.disjoint_left.mpr fun y ha hb => hb.2.2 ha.2
    have hAdd := Set.ncard_union_eq hD (hpack₁.1 (R₁ - 2))
      ((hpack₁.1 (R₁ + 2)).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    rw [hU] at hAdd
    have hsh := hpack₁.2 (R₁ - 2) (R₁ + 2) (by linarith) (by linarith)
    have hCeq : windowConst d .ball / (windowConst d .ball * (s₀ / 2) ^ d) = Cball := by
      dsimp [Cball]; rw [div_mul_eq_div_div, div_self (windowConst_pos hd .ball).ne']
    rw [hCeq] at hsh
    have habs : |((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ) - ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ)| ≤
        ((Λ ∩ (windowSet d .ball x₁ (R₁ + 2) \ windowSet d .ball x₁ (R₁ - 2))).ncard : ℝ) := by
      have h1R : ((Λ ∩ windowSet d .ball x₁ (R₁ - 2)).ncard : ℝ) ≤ ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) := by exact_mod_cast h1
      have h2R : ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) ≤ ((Λ ∩ windowSet d .ball x₁ (R₁ + 2)).ncard : ℝ) := by exact_mod_cast h2
      have h3R : ((Λ ∩ windowSet d .ball x₁ (R₁ - 2)).ncard : ℝ) ≤ ((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ) := by exact_mod_cast h3
      have h4R : ((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ) ≤ ((Λ ∩ windowSet d .ball x₁ (R₁ + 2)).ncard : ℝ) := by exact_mod_cast h4
      have hAddR : ((Λ ∩ windowSet d .ball x₁ (R₁ + 2)).ncard : ℝ) =
          ((Λ ∩ windowSet d .ball x₁ (R₁ - 2)).ncard : ℝ) +
          ((Λ ∩ (windowSet d .ball x₁ (R₁ + 2) \ windowSet d .ball x₁ (R₁ - 2))).ncard : ℝ) := by exact_mod_cast hAdd
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hrew1 : R₁ + 2 + s₀ / 2 = R₁ + 2 + s₀ / 2 := rfl
    have hrew2 : R₁ - 2 - s₀ / 2 = R₁ - 2 - s₀ / 2 := rfl
    exact habs.trans hsh
  -- 2. Bound #(Λ ∩ B(x₂, R₂)) ≤ 2 * Cball * (2 * R₂)^d
  have hCard2_ub : ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) ≤ 2 * Cball * (2 * R₂) ^ d := by
    have hU : Λ ∩ windowSet d .ball x₂ R₂ ⊆
        (Λ ∩ windowSet d .ball x₂ (s₀ / 2)) ∪
        (Λ ∩ (windowSet d .ball x₂ R₂ \ windowSet d .ball x₂ (s₀ / 2))) := by
      intro y ⟨ha, hb⟩
      by_cases hc : y ∈ windowSet d .ball x₂ (s₀ / 2)
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inr ⟨ha, hb, hc⟩
    have h0 := hpack₂.2 (s₀ / 2) R₂ le_rfl (by linarith [le_max_right 4 (2 * s₀ + 4)])
    have hCeq : windowConst d .ball / (windowConst d .ball * (s₀ / 2) ^ d) = Cball := by
      dsimp [Cball]; rw [div_mul_eq_div_div, div_self (windowConst_pos hd .ball).ne']
    rw [hCeq, sub_self, zero_pow (by omega), sub_zero] at h0
    have hsmall : (Λ ∩ windowSet d .ball x₂ (s₀ / 2)).ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (hpack₂.1 (s₀ / 2))).mpr fun {p q} hp hq => ?_
      by_contra hne
      have hsep := hSep p hp.1 q hq.1 hne
      have h1 : dist p x₂ < s₀ / 2 := Metric.mem_ball.mp hp.2
      have h2 : dist q x₂ < s₀ / 2 := Metric.mem_ball.mp hq.2
      have htri := dist_triangle p x₂ q
      rw [dist_comm x₂ q] at htri
      linarith
    have hnc : (Λ ∩ windowSet d .ball x₂ R₂).ncard ≤
        (Λ ∩ windowSet d .ball x₂ (s₀ / 2)).ncard +
        (Λ ∩ (windowSet d .ball x₂ R₂ \ windowSet d .ball x₂ (s₀ / 2))).ncard :=
      (Set.ncard_le_ncard hU ((hpack₂.1 _).union ((hpack₂.1 _).subset fun y hy => ⟨hy.1, hy.2.1⟩))).trans
        (Set.ncard_union_le _ _)
    have hncR : ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) ≤
        1 + Cball * (R₂ + s₀ / 2) ^ d := by
      have h1 : ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ) ≤
          ((Λ ∩ windowSet d .ball x₂ (s₀ / 2)).ncard : ℝ) +
          ((Λ ∩ (windowSet d .ball x₂ R₂ \ windowSet d .ball x₂ (s₀ / 2))).ncard : ℝ) := by exact_mod_cast hnc
      have h2 : ((Λ ∩ windowSet d .ball x₂ (s₀ / 2)).ncard : ℝ) ≤ 1 := by exact_mod_cast hsmall
      linarith
    have h1_le : (1 : ℝ) ≤ Cball * (R₂ + s₀ / 2) ^ d := by
      dsimp [Cball]
      rw [one_div_mul_eq_div, one_le_div (pow_pos (half_pos hs₀) d)]
      exact pow_le_pow_left₀ (half_pos hs₀).le (by linarith) d
    have hpow : (R₂ + s₀ / 2) ^ d ≤ (2 * R₂) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith [le_max_right 4 (2 * s₀ + 4)]) d
    nlinarith
  -- 3. Combine count difference + volume difference
  rw [volume_windowSet_toReal hd .ball x₁ hR₁_pos.le, volume_windowSet_toReal hd .ball x₂ hR₂_pos.le]
  set N₁ : ℝ := ((Λ ∩ windowSet d .ball x₁ R₁).ncard : ℝ)
  set N₂ : ℝ := ((Λ ∩ windowSet d .ball x₂ R₂).ncard : ℝ)
  have hsplit : N₁ / (ω * R₁ ^ d) - N₂ / (ω * R₂ ^ d) =
      (N₁ - N₂) / (ω * R₁ ^ d) + N₂ * (R₂ ^ d - R₁ ^ d) / (ω * R₁ ^ d * R₂ ^ d) := by
    field_simp [hω.ne', (pow_pos hR₁_pos d).ne', (pow_pos hR₂_pos d).ne']; ring
  rw [hsplit]
  have hT1 : |(N₁ - N₂) / (ω * R₁ ^ d)| ≤
      (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / R₁ := by
    rw [abs_div, abs_of_pos (mul_pos hω (pow_pos hR₁_pos d))]
    have hdiff_pow : (R₁ + 2 + s₀ / 2) ^ d - (R₁ - 2 - s₀ / 2) ^ d ≤
        (4 + s₀) * (d : ℝ) * (2 * R₁) ^ (d - 1) := by
      have hgeom := geom_sum₂_mul (R₁ + 2 + s₀ / 2) (R₁ - 2 - s₀ / 2) d
      have hsub : (R₁ + 2 + s₀ / 2) - (R₁ - 2 - s₀ / 2) = 4 + s₀ := by ring
      rw [hsub] at hgeom
      rw [← hgeom]
      have hhi : R₁ + 2 + s₀ / 2 ≤ 2 * R₁ := by linarith [le_max_right 4 (2 * s₀ + 4)]
      have hlo_nn : 0 ≤ R₁ - 2 - s₀ / 2 := by linarith
      have hsum : (∑ i ∈ Finset.range d, (R₁ + 2 + s₀ / 2) ^ i * (R₁ - 2 - s₀ / 2) ^ (d - 1 - i)) ≤
          (d : ℝ) * (2 * R₁) ^ (d - 1) := by
        calc _ ≤ ∑ _i ∈ Finset.range d, (2 * R₁) ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hid : i < d := Finset.mem_range.mp hi
              have ha : (R₁ + 2 + s₀ / 2) ^ i ≤ (2 * R₁) ^ i := pow_le_pow_left₀ (by linarith) hhi i
              have hb : (R₁ - 2 - s₀ / 2) ^ (d - 1 - i) ≤ (2 * R₁) ^ (d - 1 - i) :=
                pow_le_pow_left₀ hlo_nn (by linarith) _
              calc (R₁ + 2 + s₀ / 2) ^ i * (R₁ - 2 - s₀ / 2) ^ (d - 1 - i)
                  ≤ (2 * R₁) ^ i * (2 * R₁) ^ (d - 1 - i) := mul_le_mul ha hb (by positivity) (by positivity)
                _ = (2 * R₁) ^ (i + (d - 1 - i)) := (pow_add _ _ _).symm
                _ = (2 * R₁) ^ (d - 1) := by congr 1; omega
          _ = (d : ℝ) * (2 * R₁) ^ (d - 1) := by simp
      nlinarith
    have hpow_d : R₁ ^ d = R₁ ^ (d - 1) * R₁ := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    calc |N₁ - N₂| / (ω * R₁ ^ d)
        ≤ (Cball * ((4 + s₀) * (d : ℝ) * (2 * R₁) ^ (d - 1))) / (ω * R₁ ^ d) :=
          div_le_div_of_nonneg_right (hCard_diff.trans (mul_le_mul_of_nonneg_left hdiff_pow hCball.le))
            (by positivity)
      _ = (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / R₁ := by
          rw [mul_pow, hpow_d]; field_simp [hω.ne', (pow_pos hR₁_pos (d - 1)).ne', hR₁_pos.ne']
  have hT2 : |N₂ * (R₂ ^ d - R₁ ^ d) / (ω * R₁ ^ d * R₂ ^ d)| ≤
      (Cball / ω) * (2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / min R₁ R₂ := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (mul_pos (mul_pos hω (pow_pos hR₁_pos d)) (pow_pos hR₂_pos d))]
    have hpow_diff : |R₂ ^ d - R₁ ^ d| ≤ (d : ℝ) * (2 * R₁) ^ (d - 1) := by
      have hgeom := geom_sum₂_mul R₂ R₁ d
      rw [← hgeom, abs_mul]
      have hdR' : |R₂ - R₁| ≤ 1 := by rwa [abs_sub_comm]
      have hR2_le : R₂ ≤ 2 * R₁ := by linarith [(abs_le.mp hdR).1, le_max_left 4 (2 * s₀ + 4)]
      have hsum : |∑ i ∈ Finset.range d, R₂ ^ i * R₁ ^ (d - 1 - i)| ≤ (d : ℝ) * (2 * R₁) ^ (d - 1) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
        calc _ ≤ ∑ _i ∈ Finset.range d, (2 * R₁) ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hid : i < d := Finset.mem_range.mp hi
              have ha : R₂ ^ i ≤ (2 * R₁) ^ i := pow_le_pow_left₀ hR₂_pos.le hR2_le i
              have hb : R₁ ^ (d - 1 - i) ≤ (2 * R₁) ^ (d - 1 - i) :=
                pow_le_pow_left₀ hR₁_pos.le (by linarith) _
              calc R₂ ^ i * R₁ ^ (d - 1 - i)
                  ≤ (2 * R₁) ^ i * (2 * R₁) ^ (d - 1 - i) := mul_le_mul ha hb (by positivity) (by positivity)
                _ = (2 * R₁) ^ (i + (d - 1 - i)) := (pow_add _ _ _).symm
                _ = (2 * R₁) ^ (d - 1) := by congr 1; omega
          _ = (d : ℝ) * (2 * R₁) ^ (d - 1) := by simp
      calc |∑ i ∈ Finset.range d, R₂ ^ i * R₁ ^ (d - 1 - i)| * |R₂ - R₁|
          ≤ ((d : ℝ) * (2 * R₁) ^ (d - 1)) * 1 := mul_le_mul hsum hdR' (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * (2 * R₁) ^ (d - 1) := mul_one _
    have hpow_d : R₁ ^ d = R₁ ^ (d - 1) * R₁ := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    calc N₂ * |R₂ ^ d - R₁ ^ d| / (ω * R₁ ^ d * R₂ ^ d)
        ≤ (2 * Cball * (2 * R₂) ^ d * ((d : ℝ) * (2 * R₁) ^ (d - 1))) / (ω * R₁ ^ d * R₂ ^ d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hCard2_ub hpow_diff (abs_nonneg _) (by positivity)) (by positivity)
      _ = (Cball / ω) * (2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / R₁ := by
          rw [mul_pow, mul_pow, hpow_d]
          field_simp [hω.ne', (pow_pos hR₁_pos (d - 1)).ne', hR₁_pos.ne', (pow_pos hR₂_pos d).ne']
      _ ≤ (Cball / ω) * (2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / min R₁ R₂ :=
          div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left R₁ R₂)
  have hT1' : |(N₁ - N₂) / (ω * R₁ ^ d)| ≤
      (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / min R₁ R₂ :=
    hT1.trans (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left R₁ R₂))
  calc |(N₁ - N₂) / (ω * R₁ ^ d) + N₂ * (R₂ ^ d - R₁ ^ d) / (ω * R₁ ^ d * R₂ ^ d)|
      ≤ |(N₁ - N₂) / (ω * R₁ ^ d)| + |N₂ * (R₂ ^ d - R₁ ^ d) / (ω * R₁ ^ d * R₂ ^ d)| := abs_add_le _ _
    _ ≤ (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / min R₁ R₂ +
        (Cball / ω) * (2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) / min R₁ R₂ := add_le_add hT1' hT2
    _ ≤ C_step / min R₁ R₂ := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hmin_pos.le
        dsimp [C_step]
        have hpos1 : 0 ≤ (Cball / ω) * ((4 + s₀) * (d : ℝ) * (2 : ℝ) ^ (d - 1) +
            2 * (2 : ℝ) ^ d * (d : ℝ) * (2 : ℝ) ^ (d - 1)) := by positivity
        linarith

private lemma ball_spectra_convex {d : ℕ} (hd : 1 ≤ d) {Λ : Set (Euc d)}
    (hUD : UniformlyDiscreteRd d Λ) :
    (∀ {L₁ L₂ L : ℝ}, L₁ ∈ beurlingSpectrumRd d .ball Λ → L₂ ∈ beurlingSpectrumRd d .ball Λ →
      L₁ ≤ L → L ≤ L₂ → L ∈ beurlingSpectrumRd d .ball Λ) ∧
    (∀ {L₁ L₂ L : ℝ}, L₁ ∈ symSpectrumRd d .ball Λ → L₂ ∈ symSpectrumRd d .ball Λ →
      L₁ ≤ L → L ≤ L₂ → L ∈ symSpectrumRd d .ball Λ) := by
  obtain ⟨C_step, hC_step, hStep⟩ := ball_density_step_bound hd hUD
  set R_floor : ℝ := max 4 (2 * (Classical.choose hUD) + 4)
  let ρ : Euc d → ℝ → ℝ := fun x R =>
    ((Λ ∩ windowSet d .ball x R).ncard : ℝ) / (volume (windowSet d .ball x R)).toReal
  -- Core path helper: given (x₁, R₁) and (x₂, R₂) with R_min ≤ R₁, R₂ and ρ(x₁, R₁) ≤ L ≤ ρ(x₂, R₂),
  -- find (x*, R*) with R_min ≤ R* and |ρ(x*, R*) - L| ≤ C_step / R_min (keeping x* = 0 when x₁ = x₂ = 0).
  have hPath : ∀ (x₁ x₂ : Euc d) (R₁ R₂ R_min L : ℝ),
      R_floor ≤ R_min → R_min ≤ R₁ → R_min ≤ R₂ →
      ρ x₁ R₁ ≤ L → L ≤ ρ x₂ R₂ →
      ∃ (x : Euc d) (R : ℝ), R_min ≤ R ∧ |ρ x R - L| ≤ C_step / R_min ∧
        (x₁ = 0 → x₂ = 0 → x = 0) := by
    intro x₁ x₂ R₁ R₂ R_min L hRf hR₁ hR₂ hL₁ hL₂
    set R_big : ℝ := max R₁ R₂
    set n₁ : ℕ := Nat.ceil (R_big - R₁)
    set n₂ : ℕ := Nat.ceil (dist x₁ x₂)
    set n₃ : ℕ := Nat.ceil (R_big - R₂)
    let p : ℕ → Euc d × ℝ := fun i =>
      if i ≤ n₁ then
        (x₁, if n₁ = 0 then R₁ else R₁ + ((i : ℝ) / (n₁ : ℝ)) * (R_big - R₁))
      else if i ≤ n₁ + n₂ then
        let t : ℝ := ((i - n₁ : ℕ) : ℝ) / (n₂ : ℝ)
        (x₁ + t • (x₂ - x₁), R_big)
      else
        let t : ℝ := min 1 (((i - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ))
        (x₂, if n₃ = 0 then R₂ else R_big - t * (R_big - R₂))
    have hp0 : p 0 = (x₁, R₁) := by
      dsimp [p]; split_ifs <;> first | rfl | simp
    have hpN : p (n₁ + n₂ + n₃) = (x₂, R₂) := by
      dsimp [p]
      by_cases hn3 : n₃ = 0
      · have hRbig2 : R_big = R₂ := by
          have h1 : R_big - R₂ ≤ (n₃ : ℝ) := Nat.le_ceil (R_big - R₂)
          rw [hn3, Nat.cast_zero] at h1
          exact le_antisymm (by linarith) (le_max_right R₁ R₂)
        by_cases hn2 : n₂ = 0
        · have hx12 : x₁ = x₂ := by
            have h1 : dist x₁ x₂ ≤ (n₂ : ℝ) := Nat.le_ceil (dist x₁ x₂)
            rw [hn2, Nat.cast_zero] at h1
            exact dist_le_zero.mp h1
          simp only [hn2, hn3, add_zero, le_refl, ↓reduceIte]
          split_ifs with hn1
          · have hRbig1 : R_big = R₁ := by
              have h1 : R_big - R₁ ≤ (n₁ : ℝ) := Nat.le_ceil (R_big - R₁)
              rw [hn1, Nat.cast_zero] at h1
              exact le_antisymm (by linarith) (le_max_left R₁ R₂)
            exact Prod.ext hx12 (by linarith)
          · have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1
            rw [div_self hn1_ne, one_mul]; exact Prod.ext hx12 (by linarith)
        · have hgt1' : ¬ (n₁ + n₂ ≤ n₁) := by omega
          simp only [hn3, add_zero, hgt1', le_refl, ↓reduceIte]
          have hsub : n₁ + n₂ - n₁ = n₂ := by omega
          have hn2_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn2
          rw [hsub, div_self hn2_ne, one_smul, add_sub_cancel, hRbig2]
      · have hgt1 : ¬ (n₁ + n₂ + n₃ ≤ n₁) := by omega
        have hgt2 : ¬ (n₁ + n₂ + n₃ ≤ n₁ + n₂) := by omega
        simp only [hgt1, hgt2, hn3, ↓reduceIte]
        have hsub : n₁ + n₂ + n₃ - (n₁ + n₂) = n₃ := by omega
        have hn3_ne : (n₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn3
        rw [hsub, div_self hn3_ne, min_self, one_mul, sub_sub_cancel]
    have hp_Rge : ∀ i ≤ n₁ + n₂ + n₃, R_min ≤ (p i).2 := by
      intro i hi
      dsimp [p]
      split_ifs with h1 h2 h3 h4
      · exact hR₁
      · have : 0 ≤ ((i : ℝ) / (n₁ : ℝ)) * (R_big - R₁) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr (le_max_left _ _))
        linarith
      · exact le_trans hR₁ (le_max_left _ _)
      · exact hR₂
      · have ht1 : min 1 (((i - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ)) ≤ 1 := min_le_left _ _
        have hRb : 0 ≤ R_big - R₂ := sub_nonneg.mpr (le_max_right _ _)
        nlinarith
    have hp_zero : x₁ = 0 → x₂ = 0 → ∀ i, (p i).1 = 0 := by
      intro hx1 hx2 i
      subst hx1; subst hx2
      dsimp [p]
      split_ifs <;> simp
    have hp_step : ∀ i < n₁ + n₂ + n₃,
        dist (p i).1 (p (i + 1)).1 ≤ 1 ∧ |(p i).2 - (p (i + 1)).2| ≤ 1 := by
      intro i hi
      by_cases h1 : i + 1 ≤ n₁
      · have h1' : i ≤ n₁ := by omega
        have hn1 : n₁ ≠ 0 := by omega
        have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn1)
        have hceil : R_big - R₁ ≤ (n₁ : ℝ) := Nat.le_ceil _
        dsimp [p]; simp only [h1, h1', hn1, ↓reduceIte, dist_self, zero_le_one, true_and]
        have hdiff : (R₁ + (i : ℝ) / (n₁ : ℝ) * (R_big - R₁)) -
            (R₁ + ((i + 1 : ℕ) : ℝ) / (n₁ : ℝ) * (R_big - R₁)) = -((R_big - R₁) / (n₁ : ℝ)) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hn1_pos.le)]
        exact (div_le_one hn1_pos).mpr hceil
      · by_cases h2 : i + 1 ≤ n₁ + n₂
        · have hn2 : n₂ ≠ 0 := by omega
          have hn2_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn2)
          have hceil : dist x₁ x₂ ≤ (n₂ : ℝ) := Nat.le_ceil _
          have hpi_eq : p i = (x₁ + (((i - n₁ : ℕ) : ℝ) / (n₂ : ℝ)) • (x₂ - x₁), R_big) := by
            by_cases h1' : i ≤ n₁
            · have hi_eq : i = n₁ := by omega
              subst hi_eq
              dsimp [p]; simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_div, zero_smul, add_zero]
              split_ifs with hn1
              · have hRb : R_big = R₁ := by
                  have h1 : R_big - R₁ ≤ (n₁ : ℝ) := Nat.le_ceil (R_big - R₁)
                  rw [hn1, Nat.cast_zero] at h1
                  exact le_antisymm (by linarith) (le_max_left _ _)
                rw [hRb]
              · rw [div_self (Nat.cast_ne_zero.mpr hn1), one_mul, add_sub_cancel]
            · dsimp [p]; simp only [h1', show i ≤ n₁ + n₂ by omega, ↓reduceIte]
          have hpi1_eq : p (i + 1) = (x₁ + (((i + 1 - n₁ : ℕ) : ℝ) / (n₂ : ℝ)) • (x₂ - x₁), R_big) := by
            dsimp [p]; simp only [h1, h2, ↓reduceIte]
          rw [hpi_eq, hpi1_eq]
          refine ⟨?_, by simp⟩
          rw [dist_eq_norm]
          have hsub_nat : ((i + 1 - n₁ : ℕ) : ℝ) - ((i - n₁ : ℕ) : ℝ) = 1 := by
            have : i + 1 - n₁ = (i - n₁) + 1 := by omega
            rw [this]; push_cast; ring
          have hvec : (x₁ + (((i - n₁ : ℕ) : ℝ) / (n₂ : ℝ)) • (x₂ - x₁)) -
              (x₁ + (((i + 1 - n₁ : ℕ) : ℝ) / (n₂ : ℝ)) • (x₂ - x₁)) =
              (-(1 / (n₂ : ℝ))) • (x₂ - x₁) := by
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1; field_simp [hn2_pos.ne']; linarith
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hn2_pos),
            ← dist_eq_norm, dist_comm, one_div_mul_eq_div]
          exact (div_le_one hn2_pos).mpr hceil
        · have hn3 : n₃ ≠ 0 := by omega
          have hn3_pos : (0 : ℝ) < (n₃ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn3)
          have hceil : R_big - R₂ ≤ (n₃ : ℝ) := Nat.le_ceil _
          have hpi_eq : p i = (x₂, R_big - (((i - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ)) * (R_big - R₂)) := by
            by_cases h2' : i ≤ n₁ + n₂
            · have hi_eq : i = n₁ + n₂ := by omega
              subst hi_eq
              simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, sub_zero]
              by_cases hn2 : n₂ = 0
              · have hx12 : x₁ = x₂ := dist_le_zero.mp (by
                  have h1 : dist x₁ x₂ ≤ (n₂ : ℝ) := Nat.le_ceil (dist x₁ x₂)
                  rwa [hn2, Nat.cast_zero] at h1)
                dsimp [p]; simp only [hn2, add_zero, le_refl, ↓reduceIte]
                split_ifs with hn1
                · have hRb : R_big = R₁ := le_antisymm (by
                    have h1 : R_big - R₁ ≤ (n₁ : ℝ) := Nat.le_ceil (R_big - R₁)
                    rw [hn1, Nat.cast_zero] at h1; linarith) (le_max_left _ _)
                  exact Prod.ext hx12 hRb.symm
                · rw [div_self (Nat.cast_ne_zero.mpr hn1), one_mul, add_sub_cancel]; exact Prod.ext hx12 rfl
              · have hgt1 : ¬ (n₁ + n₂ ≤ n₁) := by omega
                dsimp [p]; simp only [hgt1, le_refl, ↓reduceIte]
                have hsub : n₁ + n₂ - n₁ = n₂ := by omega
                rw [hsub, div_self (Nat.cast_ne_zero.mpr hn2), one_smul, add_sub_cancel]
            · dsimp [p]
              have h1' : ¬ (i ≤ n₁) := by omega
              simp only [h1', h2', hn3, ↓reduceIte]
              have hle1 : (((i - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ)) ≤ 1 := by
                rw [div_le_one hn3_pos]; exact_mod_cast (show i - (n₁ + n₂) ≤ n₃ by omega)
              rw [min_eq_right hle1]
          have hpi1_eq : p (i + 1) = (x₂, R_big - (((i + 1 - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ)) * (R_big - R₂)) := by
            dsimp [p]; simp only [h1, h2, hn3, ↓reduceIte]
            have hle1 : (((i + 1 - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ)) ≤ 1 := by
              rw [div_le_one hn3_pos]; exact_mod_cast (show i + 1 - (n₁ + n₂) ≤ n₃ by omega)
            rw [min_eq_right hle1]
          rw [hpi_eq, hpi1_eq]
          refine ⟨by simp, ?_⟩
          have hsub_nat : ((i + 1 - (n₁ + n₂) : ℕ) : ℝ) - ((i - (n₁ + n₂) : ℕ) : ℝ) = 1 := by
            have : i + 1 - (n₁ + n₂) = (i - (n₁ + n₂)) + 1 := by omega
            rw [this]; push_cast; ring
          have hdiff : (R_big - ((i - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ) * (R_big - R₂)) -
              (R_big - ((i + 1 - (n₁ + n₂) : ℕ) : ℝ) / (n₃ : ℝ) * (R_big - R₂)) =
              (R_big - R₂) / (n₃ : ℝ) := by
            field_simp [hn3_pos.ne']; nlinarith
          rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hn3_pos.le)]
          exact (div_le_one hn3_pos).mpr hceil
    have hstep_ρ : ∀ i < n₁ + n₂ + n₃, |ρ (p (i + 1)).1 (p (i + 1)).2 - ρ (p i).1 (p i).2| ≤ C_step / R_min := by
      intro i hi
      have h1 := hp_Rge i (by omega)
      have h2 := hp_Rge (i + 1) (by omega)
      have hst := hp_step i hi
      have hbd := hStep (p i).1 (p (i + 1)).1 (p i).2 (p (i + 1)).2
        (hRf.trans h1) (hRf.trans h2) hst.1 hst.2
      rw [abs_sub_comm]
      have hmin_ge : R_min ≤ min (p i).2 (p (i + 1)).2 := le_min h1 h2
      have hRmin_pos : 0 < R_min := by linarith [le_max_left 4 (2 * (Classical.choose hUD) + 4)]
      exact hbd.trans (div_le_div_of_nonneg_left hC_step hRmin_pos hmin_ge)
    have hRmin_pos : 0 < R_min := by linarith [le_max_left 4 (2 * (Classical.choose hUD) + 4)]
    obtain ⟨i, hiN, hi_bd⟩ := discrete_ivt (a := fun i => ρ (p i).1 (p i).2) (N := n₁ + n₂ + n₃)
      (L := L) (η := C_step / R_min)
      (div_nonneg hC_step hRmin_pos.le) (by rw [hp0]; exact hL₁) (by rw [hpN]; exact hL₂) hstep_ρ
    exact ⟨(p i).1, (p i).2, hp_Rge i hiN, hi_bd, fun hx1 hx2 => hp_zero hx1 hx2 i⟩
  constructor
  · intro L₁ L₂ L hL₁ hL₂ hle1 hle2
    rcases eq_or_lt_of_le hle1 with rfl | hlt1; · exact hL₁
    rcases eq_or_lt_of_le hle2 with rfl | hlt2; · exact hL₂
    obtain ⟨x₁, R₁, hR₁top, hLim₁⟩ := hL₁
    obtain ⟨x₂, R₂, hR₂top, hLim₂⟩ := hL₂
    have hex : ∀ k : ℕ, ∃ (x : Euc d) (R : ℝ), max R_floor ((k : ℝ) + 1) ≤ R ∧
        |ρ x R - L| ≤ C_step / max R_floor ((k : ℝ) + 1) := by
      intro k
      set R_min : ℝ := max R_floor ((k : ℝ) + 1)
      have hev1 := (hR₁top.eventually (eventually_ge_atTop R_min)).and (hLim₁.eventually (Iio_mem_nhds hlt1))
      have hev2 := (hR₂top.eventually (eventually_ge_atTop R_min)).and (hLim₂.eventually (Ioi_mem_nhds hlt2))
      obtain ⟨m₁, hm₁R, hm₁L⟩ := hev1.exists
      obtain ⟨m₂, hm₂R, hm₂L⟩ := hev2.exists
      obtain ⟨x, R, hR, hbd, _⟩ := hPath (x₁ m₁) (x₂ m₂) (R₁ m₁) (R₂ m₂) R_min L
        (le_max_left _ _) hm₁R hm₂R hm₁L.le hm₂L.le
      exact ⟨x, R, hR, hbd⟩
    choose x R hR_ge hbd using hex
    refine ⟨x, R, ?_, ?_⟩
    · refine tendsto_atTop_mono (fun k => le_trans (le_max_right R_floor ((k : ℝ) + 1)) (hR_ge k)) ?_
      exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs, ρ] using hbd k) ?_
      have hden_top : Tendsto (fun k : ℕ => max R_floor ((k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_mono (fun k => le_max_right R_floor ((k : ℝ) + 1))
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hden_top
  · intro L₁ L₂ L hL₁ hL₂ hle1 hle2
    rcases eq_or_lt_of_le hle1 with rfl | hlt1; · exact hL₁
    rcases eq_or_lt_of_le hle2 with rfl | hlt2; · exact hL₂
    obtain ⟨R₁, hR₁top, hLim₁⟩ := hL₁
    obtain ⟨R₂, hR₂top, hLim₂⟩ := hL₂
    have hex : ∀ k : ℕ, ∃ R : ℝ, max R_floor ((k : ℝ) + 1) ≤ R ∧
        |ρ 0 R - L| ≤ C_step / max R_floor ((k : ℝ) + 1) := by
      intro k
      set R_min : ℝ := max R_floor ((k : ℝ) + 1)
      have hev1 := (hR₁top.eventually (eventually_ge_atTop R_min)).and (hLim₁.eventually (Iio_mem_nhds hlt1))
      have hev2 := (hR₂top.eventually (eventually_ge_atTop R_min)).and (hLim₂.eventually (Ioi_mem_nhds hlt2))
      obtain ⟨m₁, hm₁R, hm₁L⟩ := hev1.exists
      obtain ⟨m₂, hm₂R, hm₂L⟩ := hev2.exists
      obtain ⟨x, R, hR, hbd, hx0⟩ := hPath 0 0 (R₁ m₁) (R₂ m₂) R_min L
        (le_max_left _ _) hm₁R hm₂R hm₁L.le hm₂L.le
      rw [hx0 rfl rfl] at hbd
      exact ⟨R, hR, hbd⟩
    choose R hR_ge hbd using hex
    refine ⟨R, ?_, ?_⟩
    · refine tendsto_atTop_mono (fun k => le_trans (le_max_right R_floor ((k : ℝ) + 1)) (hR_ge k)) ?_
      exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs, ρ] using hbd k) ?_
      have hden_top : Tendsto (fun k : ℕ => max R_floor ((k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_mono (fun k => le_max_right R_floor ((k : ℝ) + 1))
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hden_top

/-- **Symmetric-ball plateau witness helper (`symWitness_of_plateau_seq`):**
For any 1D sequence `lam₁(n) = φ(n) + α(n)` with bounded perturbation `|lam₁ n - φ n| ≤ δ`,
odd bi-Lipschitz `φ` (`umin (y - x) ≤ φ y - φ x ≤ umax (y - x)`, `φ 0 = 0`), and asymptotically
wide plateaus `[a k, b k]` (`a k / b k → 0`) on which `φ(t) - φ(a k) = (t - a k) / L`,
the radii `R k = φ (b k)` satisfy `#(Λ₁ ∩ [-s R k, s R k]) / (2 s R k) → L` for every `s ∈ (0, 1]`. -/
theorem symWitness_of_plateau_seq {lam₁ : ℤ → ℝ} {φ : ℝ → ℝ} {g_min umin umax δ L : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ n : ℤ, g_min ≤ lam₁ (n + 1) - lam₁ n)
    (humin : 0 < umin) (hδ : 0 ≤ δ) (hL : 0 < L)
    (hOdd : ∀ t : ℝ, φ (-t) = -φ t) (hZero : φ 0 = 0)
    (hLip : ∀ x y : ℝ, x ≤ y → umin * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ umax * (y - x))
    (hPert : ∀ n : ℤ, |lam₁ n - φ (n : ℝ)| ≤ δ)
    (a b : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ b k)
    (hb_top : Tendsto b atTop atTop)
    (hRatio : Tendsto (fun k => a k / b k) atTop (𝓝 0))
    (hSlope : ∀ k, ∀ t ∈ Icc (a k) (b k), φ t - φ (a k) = (t - a k) / L) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun k => ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) /
          (2 * s * R k)) atTop (𝓝 L) := by
  have hlam_inj := (strictMono_of_pos_gaps hg_min hGap).1.injective
  have humax_pos : 0 < umax := by
    have h1 := hLip 0 1 zero_le_one; linarith
  have hφ_strict : StrictMono φ := fun x y hxy => by
    have h1 := (hLip x y hxy.le).1; nlinarith
  have hφ_lb : ∀ t : ℝ, 0 ≤ t → umin * t ≤ φ t := fun t ht => by
    have h1 := (hLip 0 t ht).1; rw [hZero, sub_zero, sub_zero] at h1; exact h1
  have hφ_ub : ∀ t : ℝ, 0 ≤ t → φ t ≤ umax * t := fun t ht => by
    have h1 := (hLip 0 t ht).2; rw [hZero, sub_zero, sub_zero] at h1; exact h1
  let R : ℕ → ℝ := fun k => φ (b k)
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono (fun k => hφ_lb (b k) (le_trans (ha_nn k) (hab k))) ?_
    exact hb_top.const_mul_atTop humin
  refine ⟨R, hRtop, fun s hs => ?_⟩
  let t : ℕ → ℝ := fun k => a k + L * (s * R k - φ (a k))
  have hta_lim : Tendsto (fun k => a k / (s * R k)) atTop (𝓝 0) := by
    have hupper_lim : Tendsto (fun k => (1 / (s * umin)) * (a k / b k)) atTop (𝓝 0) := by
      simpa using hRatio.const_mul (1 / (s * umin))
    refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ hupper_lim
    · have hb_nn : 0 ≤ b k := le_trans (ha_nn k) (hab k)
      exact div_nonneg (ha_nn k) (mul_nonneg hs.1.le (le_trans (mul_nonneg humin.le hb_nn) (hφ_lb (b k) hb_nn)))
    · filter_upwards [hb_top.eventually (eventually_gt_atTop 0)] with k hk
      have h1 : s * umin * b k ≤ s * R k := by
        have := hφ_lb (b k) hk.le; nlinarith [hs.1]
      calc a k / (s * R k)
          ≤ a k / (s * umin * b k) := div_le_div_of_nonneg_left (ha_nn k) (by positivity [hs.1]) h1
        _ = 1 / (s * umin) * (a k / b k) := by field_simp [hs.1.ne', humin.ne', hk.ne']
  have hφa_lim : Tendsto (fun k => φ (a k) / (s * R k)) atTop (𝓝 0) := by
    have hupper_lim : Tendsto (fun k => umax * (a k / (s * R k))) atTop (𝓝 0) := by
      simpa using hta_lim.const_mul umax
    refine squeeze_zero' ?_ ?_ hupper_lim
    · filter_upwards [hb_top.eventually (eventually_gt_atTop 0)] with k hk
      exact div_nonneg (le_trans (mul_nonneg humin.le (ha_nn k)) (hφ_lb (a k) (ha_nn k)))
        (mul_pos hs.1 (lt_of_lt_of_le (mul_pos humin hk) (hφ_lb (b k) hk.le))).le
    · filter_upwards [hb_top.eventually (eventually_gt_atTop 0)] with k hk
      have hpos : 0 < s * R k := mul_pos hs.1 (lt_of_lt_of_le (mul_pos humin hk) (hφ_lb (b k) hk.le))
      calc φ (a k) / (s * R k)
          ≤ (umax * a k) / (s * R k) := div_le_div_of_nonneg_right (hφ_ub (a k) (ha_nn k)) hpos.le
        _ = umax * (a k / (s * R k)) := by ring
  have ht_lim : Tendsto (fun k => t k / (s * R k)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun k => a k / (s * R k) + L * (1 - φ (a k) / (s * R k))) atTop (𝓝 (0 + L * (1 - 0))) :=
      hta_lim.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hφa_lim))
    rw [sub_zero, mul_one, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with k hk
    dsimp [t]; field_simp [hs.1.ne', hk.ne']
  -- Sandwich #(Λ₁ ∩ [-s R k, s R k]) / (2 s R k) around t k / (s R k) with O(1 / R k) error!
  have hDiff_zero : Tendsto (fun k =>
      ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) / (2 * s * R k) -
      t k / (s * R k)) atTop (𝓝 0) := by
    have hErr_lim : Tendsto (fun k => (2 * (δ / umin) + 1) / (2 * s * R k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hRtop.const_mul_atTop (by positivity [hs.1]))
    refine squeeze_zero_norm' ?_ hErr_lim
    have hev_φa := hφa_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hRtop.eventually (eventually_gt_atTop (2 * δ / s + 1)),
      hb_top.eventually (eventually_gt_atTop 0), hev_φa] with k hRk hbk hφa
    have hRk_pos : 0 < R k := by
      have : 0 ≤ 2 * δ / s := by positivity [hs.1]
      linarith
    have hsR_pos : 0 < s * R k := mul_pos hs.1 hRk_pos
    have hφa_lt : φ (a k) < s * R k := by
      have h1 := (div_lt_iff₀ hsR_pos).mp hφa; linarith
    have ht_mem : t k ∈ Icc (a k) (b k) := by
      have h1 : a k ≤ t k := by dsimp [t]; nlinarith
      have h2 : t k ≤ b k := by
        have hsb := hSlope k (b k) ⟨hab k, le_rfl⟩
        have hRb : b k - a k = L * (R k - φ (a k)) := by
          dsimp [R]; rw [hsb]; field_simp [hL.ne']
        dsimp [t]
        have hsr : s * R k ≤ R k := mul_le_of_le_one_left hRk_pos.le hs.2
        nlinarith [hL]
      exact ⟨h1, h2⟩
    have hφt : φ (t k) = s * R k := by
      have h1 := hSlope k (t k) ht_mem
      dsimp [t] at h1 ⊢
      have : a k + L * (s * R k - φ (a k)) - a k = L * (s * R k - φ (a k)) := by ring
      rw [this, mul_div_cancel_left₀ _ hL.ne'] at h1
      linarith
    have ht_nn : 0 ≤ t k := le_trans (ha_nn k) ht_mem.1
    set S_lam : Set ℤ := {n : ℤ | lam₁ n ∈ Icc (-(s * R k)) (s * R k)}
    set S_lo : Set ℤ := {n : ℤ | -(t k - δ / umin) ≤ (n : ℝ) ∧ (n : ℝ) ≤ t k - δ / umin}
    set S_hi : Set ℤ := {n : ℤ | -(t k + δ / umin) ≤ (n : ℝ) ∧ (n : ℝ) ≤ t k + δ / umin}
    have hImg : Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k) = lam₁ '' S_lam := by
      ext y; exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, by subst hn; exact hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, by subst hy; exact hn⟩⟩
    have hSub1 : S_lo ⊆ S_lam := by
      intro n hn
      have hpn := abs_le.mp (hPert n)
      have hφ_hi : φ (n : ℝ) ≤ s * R k - δ := by
        have h1 := hφ_strict.monotone hn.2
        have h2 := (hLip (t k - δ / umin) (t k) (by linarith [div_nonneg hδ humin.le])).1
        rw [hφt, sub_sub_cancel, mul_div_cancel₀ _ humin.ne'] at h2
        linarith
      have hφ_lo : -(s * R k) + δ ≤ φ (n : ℝ) := by
        have h1 := hφ_strict.monotone hn.1
        rw [hOdd] at h1
        have h2 := (hLip (t k - δ / umin) (t k) (by linarith [div_nonneg hδ humin.le])).1
        rw [hφt, sub_sub_cancel, mul_div_cancel₀ _ humin.ne'] at h2
        linarith
      exact ⟨by linarith, by linarith⟩
    have hSub2 : S_lam ⊆ S_hi := by
      intro n hn
      have hpn := abs_le.mp (hPert n)
      have hφ_ub_n : φ (n : ℝ) ≤ φ (t k + δ / umin) := by
        have h2 := (hLip (t k) (t k + δ / umin) (by linarith [div_nonneg hδ humin.le])).1
        rw [hφt, add_sub_cancel_left, mul_div_cancel₀ _ humin.ne'] at h2
        linarith [hn.2]
      have hφ_lb_n : φ (-(t k + δ / umin)) ≤ φ (n : ℝ) := by
        rw [hOdd]
        have h2 := (hLip (t k) (t k + δ / umin) (by linarith [div_nonneg hδ humin.le])).1
        rw [hφt, add_sub_cancel_left, mul_div_cancel₀ _ humin.ne'] at h2
        linarith [hn.1]
      exact ⟨hφ_strict.le_iff_le.mp hφ_lb_n, hφ_strict.le_iff_le.mp hφ_ub_n⟩
    have hHi_bd := int_Icc_card_bounds (a := -(t k + δ / umin)) (b := t k + δ / umin) (by linarith [div_nonneg hδ humin.le])
    have hS_lam_fin : S_lam.Finite := hHi_bd.1.subset hSub2
    have hCard_ub : (S_lam.ncard : ℝ) ≤ 2 * t k + 2 * (δ / umin) + 1 := by
      have h1 : (S_lam.ncard : ℝ) ≤ (S_hi.ncard : ℝ) := Nat.cast_le.mpr (Set.ncard_le_ncard hSub2 hHi_bd.1)
      linarith [hHi_bd.2.2]
    have hCard_lb : 2 * t k - 2 * (δ / umin) - 1 ≤ (S_lam.ncard : ℝ) := by
      rcases le_or_gt (t k - δ / umin) 0 with hle | hgt
      · have : (0 : ℝ) ≤ (S_lam.ncard : ℝ) := Nat.cast_nonneg _
        linarith
      · have hLo_bd := int_Icc_card_bounds (a := -(t k - δ / umin)) (b := t k - δ / umin) (by linarith)
        have h1 : (S_lo.ncard : ℝ) ≤ (S_lam.ncard : ℝ) := Nat.cast_le.mpr (Set.ncard_le_ncard hSub1 hS_lam_fin)
        linarith [hLo_bd.2.1]
    rw [hImg, Set.ncard_image_of_injective _ hlam_inj, Real.norm_eq_abs]
    have hrew : (S_lam.ncard : ℝ) / (2 * s * R k) - t k / (s * R k) =
        ((S_lam.ncard : ℝ) - 2 * t k) / (2 * s * R k) := by
      field_simp [hsR_pos.ne']
    have h2sR : 0 < 2 * s * R k := by nlinarith [hsR_pos]
    rw [hrew, abs_div, abs_of_pos h2sR]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2sR.le
  simpa using hDiff_zero.add ht_lim

/-- **Main Higher-Dimensional Product Spectrum Theorem (`prodPoint_spectra_cube_and_ball`):**
For `d ≥ 2` and `Λ_prod = range (prodPoint d lam₁)` with `g_min ≤ lam₁ (k + 1) - lam₁ k ≤ g_max`
(`0 < g_min`), `beurlingSpectrum1D Λ₁ = [Dmin, Dmax]`, `symSpectrum1D Λ₁ = [dmin, dmax]`, and the
symmetric plateau witness `hSymWitness` at `{dmin, dmax}` (provided by `symWitness_of_plateau_seq`),
BOTH cube and Euclidean-ball Beurling spectra equal `[Dmin, Dmax]` and BOTH cube and Euclidean-ball
symmetric spectra equal `[dmin, dmax]`. -/
theorem prodPoint_spectra_cube_and_ball {d : ℕ} (hd : 2 ≤ d) {lam₁ : ℤ → ℝ}
    {g_min g_max Dmin dmin dmax Dmax : ℝ}
    (hg_min : 0 < g_min)
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k ∧ lam₁ (k + 1) - lam₁ k ≤ g_max)
    (hDmin_le_Dmax : Dmin ≤ Dmax) (_hdmin_le_dmax : dmin ≤ dmax)
    (hBeur1D : beurlingSpectrum1D (Set.range lam₁) = Set.Icc Dmin Dmax)
    (hSym1D : symSpectrum1D (Set.range lam₁) = Set.Icc dmin dmax)
    (hSymWitness : ∀ L ∈ ({dmin, dmax} : Set ℝ), ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun k => ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) /
          (2 * s * R k)) atTop (𝓝 L)) :
    let Λprod := Set.range (prodPoint d lam₁)
    (∀ K : WindowShape, beurlingSpectrumRd d K Λprod = Set.Icc Dmin Dmax) ∧
    (∀ K : WindowShape, symSpectrumRd d K Λprod = Set.Icc dmin dmax) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm : 1 ≤ m := by omega
  intro Λprod
  have hGap₁ : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k := fun k => (hGap k).1
  have hCube := prodPoint_cube_spectra (m := m) hg_min hGap₁
  have hBallSub := prodPoint_ball_spectra_subset hm hg_min hGap₁ hBeur1D hSym1D
  have hUD := prodPoint_uniformlyDiscreteRd (d := m + 1) (by omega) hg_min hGap₁
  have hConv := ball_spectra_convex (d := m + 1) (by omega) hUD
  -- Beurling ball endpoints Dmin, Dmax
  obtain ⟨⟨yMin, RMin, hRMin_top, hMin_sq⟩, ⟨yMax, RMax, hRMax_top, hMax_sq⟩⟩ :=
    beurling1D_subinterval_squeeze_endpoints hg_min hGap₁ hDmin_le_Dmax hBeur1D
  have hDmin_ball : Dmin ∈ beurlingSpectrumRd (m + 1) .ball Λprod := by
    let xMin : ℕ → Euc (m + 1) := fun k => (eucSplitEquiv m).symm (yMin k, 0)
    have hxMin0 : ∀ k, xMin k 0 = yMin k := fun k => by simp [xMin, eucSplitEquiv_symm_apply]
    refine ⟨xMin, RMin, hRMin_top, ball_density_tendsto_of_1D_squeeze hm hg_min hGap₁ xMin RMin hRMin_top Dmin ?_⟩
    intro s hs; simp_rw [hxMin0]; exact hMin_sq s hs
  have hDmax_ball : Dmax ∈ beurlingSpectrumRd (m + 1) .ball Λprod := by
    let xMax : ℕ → Euc (m + 1) := fun k => (eucSplitEquiv m).symm (yMax k, 0)
    have hxMax0 : ∀ k, xMax k 0 = yMax k := fun k => by simp [xMax, eucSplitEquiv_symm_apply]
    refine ⟨xMax, RMax, hRMax_top, ball_density_tendsto_of_1D_squeeze hm hg_min hGap₁ xMax RMax hRMax_top Dmax ?_⟩
    intro s hs; simp_rw [hxMax0]; exact hMax_sq s hs
  -- Symmetric ball endpoints dmin, dmax from hSymWitness
  have hSym_end : ∀ L ∈ ({dmin, dmax} : Set ℝ), L ∈ symSpectrumRd (m + 1) .ball Λprod := by
    intro L hL
    obtain ⟨R, hRtop, hW⟩ := hSymWitness L hL
    refine ⟨R, hRtop, ball_density_tendsto_of_1D_squeeze hm hg_min hGap₁ (fun _ => 0) R hRtop L ?_⟩
    intro s hs
    have hW_s := hW s ⟨hs.1, hs.2.le⟩
    have hdiff : Tendsto (fun k =>
        ((Set.range lam₁ ∩ Ioo ((0 : Euc (m + 1)) 0 - s * R k) ((0 : Euc (m + 1)) 0 + s * R k)).ncard : ℝ) / (2 * s * R k) -
        ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) / (2 * s * R k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds.div_atTop (hRtop.const_mul_atTop (mul_pos two_pos hs.1)) :
          Tendsto (fun k => (2 : ℝ) / (2 * s * R k)) atTop (𝓝 0))
      filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with k hk
      have h0 : (0 : Euc (m + 1)) 0 = 0 := rfl
      have h2sR : 0 < 2 * s * R k := mul_pos (mul_pos two_pos hs.1) hk
      rw [h0, zero_sub, zero_add, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos h2sR]
      have hd := lam1_Ioo_Ico_Icc_diff hg_min hGap₁ (a := -(s * R k)) (b := s * R k) (by nlinarith [hs.1])
      have h1 : ((Set.range lam₁ ∩ Ioo (-(s * R k)) (s * R k)).ncard : ℝ) ≤
          ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) := by
        exact_mod_cast (hd.2.2.2.1.trans hd.2.2.2.2.1)
      have h2 : ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) ≤
          ((Set.range lam₁ ∩ Ioo (-(s * R k)) (s * R k)).ncard : ℝ) + 2 := by
        exact_mod_cast hd.2.2.2.2.2.2
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2sR.le
    simpa using hdiff.add hW_s
  have hdmin_ball : dmin ∈ symSpectrumRd (m + 1) .ball Λprod := hSym_end dmin (Or.inl rfl)
  have hdmax_ball : dmax ∈ symSpectrumRd (m + 1) .ball Λprod := hSym_end dmax (Or.inr rfl)
  constructor
  · intro K
    cases K with
    | cube => rw [hCube.1, hBeur1D]
    | ball =>
      refine Subset.antisymm hBallSub.1 fun L hL => ?_
      exact hConv.1 hDmin_ball hDmax_ball hL.1 hL.2
  · intro K
    cases K with
    | cube => rw [hCube.2, hSym1D]
    | ball =>
      refine Subset.antisymm hBallSub.2 fun L hL => ?_
      exact hConv.2 hdmin_ball hdmax_ball hL.1 hL.2

/-! ### Section 5: Non-Existence of Nonzero-Level `L¹(ℝ^d)` Tilings -/

private lemma BoundedDensityRd.countable {d : ℕ} {Λ : Set (Euc d)}
    (hBD : BoundedDensityRd d Λ) : Λ.Countable := by
  obtain ⟨M, hM⟩ := hBD
  have hsub : Λ ⊆ ⋃ k : Fin d → ℤ, Λ ∩ unitCube d (WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    intro x hx
    refine mem_iUnion.mpr ⟨fun i => Int.floor (x i), hx, fun i => ?_⟩
    exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
  exact (Set.countable_iUnion fun k => (hM _).1.countable).mono hsub

private lemma BoundedDensityRd.finite_and_ncard_box_le {d : ℕ} {Λ : Set (Euc d)} {M : ℕ}
    (hM : ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M)
    (a b : Fin d → ℝ) (hab : ∀ i : Fin d, a i ≤ b i) :
    let B : Set (Euc d) := {y | ∀ i : Fin d, a i ≤ y i ∧ y i ≤ b i}
    (Λ ∩ B).Finite ∧
    ((Λ ∩ B).ncard : ℝ) ≤ (M : ℝ) * ∏ i : Fin d, (b i - a i + 2) := by
  intro B
  let N : Fin d → ℕ := fun i => Nat.ceil (b i - a i) + 1
  let idx : Finset (Fin d → ℕ) := Fintype.piFinset (fun i : Fin d => Finset.range (N i))
  have hsub : Λ ∩ B ⊆ ⋃ k ∈ idx,
      (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (k i : ℝ)))) := by
    intro y ⟨hyΛ, hyB⟩
    refine mem_iUnion₂.mpr ⟨fun i => Nat.floor (y i - a i), ?_, hyΛ, fun i => ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have h1 : (Nat.floor (y i - a i) : ℝ) ≤ y i - a i := Nat.floor_le (sub_nonneg.mpr (hyB i).1)
      have h2 : y i - a i ≤ b i - a i := by linarith [(hyB i).2]
      have h3 : (Nat.floor (y i - a i) : ℝ) < (Nat.ceil (b i - a i) : ℝ) + 1 :=
        lt_of_le_of_lt (h1.trans h2) (lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one)
      exact_mod_cast h3
    · have h1 : (Nat.floor (y i - a i) : ℝ) ≤ y i - a i := Nat.floor_le (sub_nonneg.mpr (hyB i).1)
      have h2 : y i - a i < (Nat.floor (y i - a i) : ℝ) + 1 := Nat.lt_floor_add_one (y i - a i)
      exact ⟨by linarith, by linarith⟩
  have hfinU : (⋃ k ∈ idx, (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (k i : ℝ))))).Finite :=
    idx.finite_toSet.biUnion fun k _ => (hM _).1
  refine ⟨hfinU.subset hsub, ?_⟩
  have hnat : (Λ ∩ B).ncard ≤ M * idx.card := by
    calc (Λ ∩ B).ncard
        ≤ (⋃ k ∈ idx, (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (k i : ℝ))))).ncard :=
          Set.ncard_le_ncard hsub hfinU
      _ ≤ ∑ k ∈ idx, (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (k i : ℝ)))).ncard := by
          clear hsub hfinU
          induction idx using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            rw [Finset.sum_insert hk]
            have heq : (⋃ j ∈ insert k s, (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (j i : ℝ))))) =
                (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (k i : ℝ)))) ∪
                (⋃ j ∈ s, (Λ ∩ unitCube d (WithLp.toLp 2 (fun i => a i + (j i : ℝ))))) := by
              ext z; simp
            rw [heq]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ _k ∈ idx, M := Finset.sum_le_sum fun k _ => (hM _).2
      _ = M * idx.card := by simp [mul_comm]
  have hidx_card : idx.card = ∏ i : Fin d, N i := by
    simp [idx]
  have hnatR : ((Λ ∩ B).ncard : ℝ) ≤ (M : ℝ) * ∏ i : Fin d, (N i : ℝ) := by
    have : (Λ ∩ B).ncard ≤ M * ∏ i : Fin d, N i := hidx_card ▸ hnat
    exact_mod_cast this
  refine hnatR.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  have hfac : ∀ i : Fin d, (N i : ℝ) ≤ b i - a i + 2 := fun i => by
    dsimp [N]; push_cast
    have := Nat.ceil_lt_add_one (sub_nonneg.mpr (hab i))
    linarith
  clear hnat hidx_card hnatR hsub hfinU
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfac i) ih
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (by linarith [hab i])

private lemma BoundedDensityRd.finite_and_ncard_cube_le {d : ℕ} {Λ : Set (Euc d)} {M : ℕ}
    (hM : ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M)
    (x : Euc d) {R : ℝ} (hR : 0 ≤ R) :
    (Λ ∩ windowSet d .cube x R).Finite ∧
    ((Λ ∩ windowSet d .cube x R).ncard : ℝ) ≤ (M : ℝ) * (2 * R + 2) ^ d := by
  have hbox := BoundedDensityRd.finite_and_ncard_box_le hM (fun i => x i - R) (fun i => x i + R)
    (fun i => by linarith)
  have hEq : windowSet d .cube x R = {y : Euc d | ∀ i : Fin d, x i - R ≤ y i ∧ y i ≤ x i + R} := by
    ext y; simp only [windowSet, mem_ofPred_eq, abs_le]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [hEq]
  refine ⟨hbox.1, hbox.2.trans_eq ?_⟩
  have hterm : ∀ i : Fin d, x i + R - (x i - R) + 2 = 2 * R + 2 := fun i => by ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma BoundedDensityRd.ncard_cube_shell_le {d : ℕ} (_hd : 1 ≤ d) {Λ : Set (Euc d)} {M : ℕ}
    (hM : ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M)
    (x : Euc d) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) :
    ((Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁)).ncard : ℝ) ≤
      2 * (d : ℝ) * (M : ℝ) * (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := by
  let slabPos : Fin d → Set (Euc d) := fun i₀ =>
    {y | ∀ i : Fin d, (if i = i₀ then x i + R₁ else x i - R₂) ≤ y i ∧ y i ≤ x i + R₂}
  let slabNeg : Fin d → Set (Euc d) := fun i₀ =>
    {y | ∀ i : Fin d, x i - R₂ ≤ y i ∧ y i ≤ (if i = i₀ then x i - R₁ else x i + R₂)}
  have hsub : Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁) ⊆
      ⋃ i₀ : Fin d, ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀)) := by
    intro y ⟨hyΛ, hy2, hy1⟩
    have hex : ∃ i₀ : Fin d, R₁ < |y i₀ - x i₀| := by
      by_contra h; push Not at h; exact hy1 h
    obtain ⟨i₀, hi₀⟩ := hex
    refine mem_iUnion.mpr ⟨i₀, ?_⟩
    rcases le_or_gt 0 (y i₀ - x i₀) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hi₀
      refine Or.inl ⟨hyΛ, fun i => ?_⟩
      have hi2 := abs_le.mp (hy2 i)
      split_ifs with heq
      · subst heq; exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hneg] at hi₀
      refine Or.inr ⟨hyΛ, fun i => ?_⟩
      have hi2 := abs_le.mp (hy2 i)
      split_ifs with heq
      · subst heq; exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  have hPos_bd : ∀ i₀ : Fin d, (Λ ∩ slabPos i₀).Finite ∧
      ((Λ ∩ slabPos i₀).ncard : ℝ) ≤ (M : ℝ) * (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := fun i₀ => by
    have hbox := BoundedDensityRd.finite_and_ncard_box_le hM
      (fun i => if i = i₀ then x i + R₁ else x i - R₂) (fun i => x i + R₂)
      (fun i => by split_ifs <;> linarith)
    refine ⟨hbox.1, hbox.2.trans_eq ?_⟩
    have hprod : (∏ i : Fin d, (x i + R₂ - (if i = i₀ then x i + R₁ else x i - R₂) + 2)) =
        (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : x i₀ + R₂ - (if i₀ = i₀ then x i₀ + R₁ else x i₀ - R₂) + 2 = R₂ - R₁ + 2 := by simp
      have hrest : ∀ i ∈ Finset.univ.erase i₀,
          x i + R₂ - (if i = i₀ then x i + R₁ else x i - R₂) + 2 = 2 * R₂ + 2 := fun i hi => by
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]; ring
      rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  have hNeg_bd : ∀ i₀ : Fin d, (Λ ∩ slabNeg i₀).Finite ∧
      ((Λ ∩ slabNeg i₀).ncard : ℝ) ≤ (M : ℝ) * (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := fun i₀ => by
    have hbox := BoundedDensityRd.finite_and_ncard_box_le hM
      (fun i => x i - R₂) (fun i => if i = i₀ then x i - R₁ else x i + R₂)
      (fun i => by split_ifs <;> linarith)
    refine ⟨hbox.1, hbox.2.trans_eq ?_⟩
    have hprod : (∏ i : Fin d, ((if i = i₀ then x i - R₁ else x i + R₂) - (x i - R₂) + 2)) =
        (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : (if i₀ = i₀ then x i₀ - R₁ else x i₀ + R₂) - (x i₀ - R₂) + 2 = R₂ - R₁ + 2 := by simp
      have hrest : ∀ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then x i - R₁ else x i + R₂) - (x i - R₂) + 2 = 2 * R₂ + 2 := fun i hi => by
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]; ring
      rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  have hfinU : (⋃ i₀ : Fin d, ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀))).Finite :=
    Set.finite_iUnion fun i₀ => (hPos_bd i₀).1.union (hNeg_bd i₀).1
  have hnat : (Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁)).ncard ≤
      ∑ i₀ : Fin d, ((Λ ∩ slabPos i₀).ncard + (Λ ∩ slabNeg i₀).ncard) := by
    calc (Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁)).ncard
        ≤ (⋃ i₀ : Fin d, ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀))).ncard :=
          Set.ncard_le_ncard hsub hfinU
      _ ≤ ∑ i₀ : Fin d, ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀)).ncard := by
          have heq : (⋃ i₀ : Fin d, ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀))) =
              ⋃ i₀ ∈ (Finset.univ : Finset (Fin d)), ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀)) := by
            ext z; simp
          rw [heq]
          clear heq hsub hfinU
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | @insert i₀ s hi₀ ih =>
            rw [Finset.sum_insert hi₀]
            have h1 : (⋃ j ∈ insert i₀ s, ((Λ ∩ slabPos j) ∪ (Λ ∩ slabNeg j))) =
                ((Λ ∩ slabPos i₀) ∪ (Λ ∩ slabNeg i₀)) ∪
                (⋃ j ∈ s, ((Λ ∩ slabPos j) ∪ (Λ ∩ slabNeg j))) := by ext z; simp
            rw [h1]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ i₀ : Fin d, ((Λ ∩ slabPos i₀).ncard + (Λ ∩ slabNeg i₀).ncard) :=
          Finset.sum_le_sum fun i₀ _ => Set.ncard_union_le _ _
  have hnatR : ((Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁)).ncard : ℝ) ≤
      ∑ i₀ : Fin d, (((Λ ∩ slabPos i₀).ncard : ℝ) + ((Λ ∩ slabNeg i₀).ncard : ℝ)) := by
    exact_mod_cast hnat
  calc ((Λ ∩ (windowSet d .cube x R₂ \ windowSet d .cube x R₁)).ncard : ℝ)
      ≤ ∑ i₀ : Fin d, (((Λ ∩ slabPos i₀).ncard : ℝ) + ((Λ ∩ slabNeg i₀).ncard : ℝ)) := hnatR
    _ ≤ ∑ _i₀ : Fin d, (2 * (M : ℝ) * (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1)) := by
        refine Finset.sum_le_sum fun i₀ _ => ?_
        linarith [(hPos_bd i₀).2, (hNeg_bd i₀).2]
    _ = 2 * (d : ℝ) * (M : ℝ) * (R₂ - R₁ + 2) * (2 * R₂ + 2) ^ (d - 1) := by simp; ring

private lemma exists_tail_integral_lt_Rd {d : ℕ} {g : Euc d → ℂ} (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ (∫ u in (windowSet d .cube 0 L)ᶜ, ‖g u‖) < ε := by
  have hlim : Tendsto (fun n : ℕ => ∫ u in (windowSet d .cube 0 (n : ℝ))ᶜ, ‖g u‖) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, (∫ u in (windowSet d .cube 0 (n : ℝ))ᶜ, ‖g u‖) =
        ∫ u : Euc d, ((windowSet d .cube 0 (n : ℝ))ᶜ).indicator (fun t => ‖g t‖) u := fun n =>
      (integral_indicator (measurableSet_windowSet d .cube 0 (n : ℝ)).compl).symm
    simp_rw [hrew]
    have hzero : (0 : ℝ) = ∫ _ : Euc d, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖g u‖) ?_ hg.norm ?_ ?_
    · intro n; exact hg.norm.aestronglyMeasurable.indicator (measurableSet_windowSet d .cube 0 (n : ℝ)).compl
    · intro n
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) u)]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) u
    · refine Eventually.of_forall fun u => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖u‖ + 1)] with n hn
      have hu : u ∈ windowSet d .cube 0 (n : ℝ) := fun i => by
        have h1 : |u i - (0 : Euc d) i| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have h2 : ‖u‖ ≤ (Nat.ceil ‖u‖ : ℝ) := Nat.le_ceil ‖u‖
        have h3 : (Nat.ceil ‖u‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hn)
        linarith
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu)]
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨(max N 1 : ℕ), by exact_mod_cast le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

private lemma tsum_lintegral_cube_sub_le {d : ℕ} {Λ : Set (Euc d)} {M : ℕ}
    (hM : ∀ x : Euc d, (Λ ∩ unitCube d x).Finite ∧ (Λ ∩ unitCube d x).ncard ≤ M)
    {h : Euc d → ENNReal} (hh : AEMeasurable h volume)
    (x : Euc d) {R : ℝ} (hR : 0 ≤ R) :
    (∑' y : Λ, ∫⁻ t in windowSet d .cube x R, h (t - (y : Euc d))) ≤
      ENNReal.ofReal ((M : ℝ) * (2 * R + 2) ^ d) * ∫⁻ u : Euc d, h u := by
  have : Countable Λ := (BoundedDensityRd.countable ⟨M, hM⟩).to_subtype
  have hshift : ∀ y : Λ, (∫⁻ t in windowSet d .cube x R, h (t - (y : Euc d))) =
      ∫⁻ u : Euc d, (windowSet d .cube (x - (y : Euc d)) R).indicator h u := fun y => by
    rw [← lintegral_indicator (measurableSet_windowSet d .cube x R)]
    have hcomp := lintegral_sub_right_eq_self (μ := volume)
      (fun u => (windowSet d .cube (x - (y : Euc d)) R).indicator h u) (y : Euc d)
    rw [← hcomp]
    congr 1; ext t
    have hiff : t ∈ windowSet d .cube x R ↔ t - (y : Euc d) ∈ windowSet d .cube (x - (y : Euc d)) R := by
      simp only [windowSet, mem_ofPred_eq, PiLp.sub_apply, sub_sub_sub_cancel_right]
    by_cases ht : t ∈ windowSet d .cube x R
    · simp [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mp ht)]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mpr ht)]
  simp_rw [hshift]
  rw [← lintegral_tsum (fun y : Λ => hh.indicator (measurableSet_windowSet d .cube (x - (y : Euc d)) R))]
  rw [← lintegral_const_mul'' _ hh]
  refine lintegral_mono fun u => ?_
  set S : Set Λ := {z : Λ | (z : Euc d) ∈ windowSet d .cube (x - u) R}
  have hsupp : ∀ y : Λ, (windowSet d .cube (x - (y : Euc d)) R).indicator h u =
      S.indicator (fun _ => h u) y := fun y => by
    have hiff : u ∈ windowSet d .cube (x - (y : Euc d)) R ↔ y ∈ S := by
      simp only [S, windowSet, mem_ofPred_eq, PiLp.sub_apply]
      refine forall_congr' fun i => ?_
      have heq : u i - (x i - (y : Euc d) i) = (y : Euc d) i - (x i - u i) := by ring
      rw [heq]
    by_cases hy : u ∈ windowSet d .cube (x - (y : Euc d)) R
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]
    · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
  simp_rw [hsupp]
  have hSfin_R := (BoundedDensityRd.finite_and_ncard_cube_le hM (x - u) hR).1
  have hSfin : S.Finite := (hSfin_R.preimage Subtype.val_injective.injOn).subset fun z hz => ⟨z.2, hz⟩
  rw [tsum_eq_sum (s := hSfin.toFinset) (fun y hy => by
    rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)]
  have hsum_const : ∑ y ∈ hSfin.toFinset, S.indicator (fun _ => h u) y =
      (hSfin.toFinset.card : ENNReal) * h u := by
    rw [Finset.sum_congr rfl (fun y hy => Set.indicator_of_mem (hSfin.mem_toFinset.mp hy) _),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  gcongr
  have hcard_le : (hSfin.toFinset.card : ℝ) ≤ (M : ℝ) * (2 * R + 2) ^ d := by
    have h1 : hSfin.toFinset.card ≤ (Λ ∩ windowSet d .cube (x - u) R).ncard := by
      have himg : Subtype.val '' S ⊆ Λ ∩ windowSet d .cube (x - u) R := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      rw [← Set.ncard_eq_toFinset_card S hSfin, ← Set.ncard_image_of_injective S Subtype.val_injective]
      exact Set.ncard_le_ncard himg hSfin_R
    exact (Nat.cast_le.mpr h1).trans (BoundedDensityRd.finite_and_ncard_cube_le hM (x - u) hR).2
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard_le

/-- **Universal higher-dimensional tiling obstruction:**
For any bounded-density set `Λ ⊂ ℝ^d` (`d ≥ 1`) whose cube Beurling spectrum contains two distinct
values `D₁ ≠ D₂`, NO `g ∈ L¹(ℝ^d)` can tile `ℝ^d` with `Λ` at any nonzero level `w ≠ 0`. -/
theorem no_nonzero_tiling_of_beurlingSpectrumRd_nontrivial {d : ℕ} (hd : 1 ≤ d)
    {Λ : Set (Euc d)} (hBD : BoundedDensityRd d Λ)
    {D₁ D₂ : ℝ} (hD₁ : D₁ ∈ beurlingSpectrumRd d .cube Λ)
    (hD₂ : D₂ ∈ beurlingSpectrumRd d .cube Λ) (hneq : D₁ ≠ D₂) :
    ∀ (g : Euc d → ℂ) (w : ℂ), Integrable g → w ≠ 0 → ¬ TilesAtLevelRd d g Λ w := by
  classical
  intro g w hg hw hTile
  obtain ⟨M, hM⟩ := hBD
  have : Countable Λ := (BoundedDensityRd.countable ⟨M, hM⟩).to_subtype
  -- Core: for ANY D ∈ beurlingSpectrumRd d .cube Λ, w = (D : ℂ) * ∫ g
  have hEq_of_mem : ∀ D ∈ beurlingSpectrumRd d .cube Λ, w = (D : ℂ) * ∫ u : Euc d, g u := by
    intro D ⟨x, R, hRtop, hDlim⟩
    suffices hnorm : ‖w - (D : ℂ) * ∫ u : Euc d, g u‖ = 0 by
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set η : ℝ := ε / (2 * (2 ^ (d + 1) * ((M : ℝ) + 1)))
    have hη : 0 < η := by positivity
    obtain ⟨L, hL, hTail⟩ := exists_tail_integral_lt_Rd hg hη
    have hTail_nn : 0 ≤ ∫ u in (windowSet d .cube 0 L)ᶜ, ‖g u‖ :=
      integral_nonneg fun _ => norm_nonneg _
    -- Eventually along (x m, R m) we have discrepancy ≤ ε/2 + small
    have hdisc : ∀ᶠ m in atTop,
        ‖w - (((Λ ∩ windowSet d .cube (x m) (R m)).ncard : ℝ) / (2 * R m) ^ d : ℂ) *
            (∫ u : Euc d, g u)‖ ≤
          2 * (M : ℝ) * (1 + 1 / R m) ^ d * η +
          4 * (d : ℝ) * (M : ℝ) * (L + 2) * (1 + (L + 1) / R m) ^ (d - 1) *
            (∫ u : Euc d, ‖g u‖) / (2 * R m) := by
      filter_upwards [hRtop.eventually (eventually_gt_atTop (2 * L + 2))] with m hm
      have hRm_pos : 0 < R m := by linarith
      set Q : Set (Euc d) := windowSet d .cube (x m) (R m)
      have hmeas_y : ∀ y : Λ, AEStronglyMeasurable (fun t : Euc d => g (t - (y : Euc d)))
          (volume.restrict Q) := fun y => (hg.comp_sub_right (y : Euc d)).aestronglyMeasurable.restrict
      have htonelli : (∑' y : Λ, ∫⁻ t in Q, ‖g (t - (y : Euc d))‖ₑ) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne)
          (tsum_lintegral_cube_sub_le hM hg.aestronglyMeasurable.enorm (x m) hRm_pos.le)
      have hFubini : (∫ t in Q, ∑' y : Λ, g (t - (y : Euc d))) =
          ∑' y : Λ, ∫ t in Q, g (t - (y : Euc d)) := integral_tsum hmeas_y htonelli
      have hLHS : (∫ t in Q, ∑' y : Λ, g (t - (y : Euc d))) = (((2 * R m) ^ d : ℝ) : ℂ) * w := by
        have hae : (fun t : Euc d => ∑' y : Λ, g (t - (y : Euc d))) =ᵐ[volume.restrict Q] fun _ => w := by
          filter_upwards [ae_restrict_of_ae hTile] with t ht; exact ht.2
        rw [integral_congr_ae hae, setIntegral_const, Measure.real_def,
          volume_windowSet_cube d (x m) hRm_pos.le, ENNReal.toReal_ofReal (by positivity),
          Complex.real_smul]
      have hshift_int : ∀ y : Λ, (∫ t in Q, g (t - (y : Euc d))) =
          ∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u := fun y => by
        have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun u => (windowSet d .cube (x m - (y : Euc d)) (R m)).indicator g u) (y : Euc d)
        rw [← integral_indicator (measurableSet_windowSet d .cube (x m) (R m)),
          ← integral_indicator (measurableSet_windowSet d .cube (x m - (y : Euc d)) (R m)), ← h1]
        congr 1; ext t
        have hiff : t ∈ Q ↔ t - (y : Euc d) ∈ windowSet d .cube (x m - (y : Euc d)) (R m) := by
          simp only [Q, windowSet, mem_ofPred_eq, PiLp.sub_apply, sub_sub_sub_cancel_right]
        by_cases ht : t ∈ Q
        · simp [Q, Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mp ht)]
        · simp [Q, Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mpr ht)]
      have hsum_norm : Summable (fun y : Λ => ‖∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u‖) := by
        have hlt_top : (∑' y : Λ, ENNReal.ofReal ‖∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u‖) ≠ ⊤ := by
          refine ne_top_of_le_ne_top htonelli (ENNReal.tsum_le_tsum fun y => ?_)
          rw [← hshift_int y]
          calc ENNReal.ofReal ‖∫ t in Q, g (t - (y : Euc d))‖
              ≤ ENNReal.ofReal (∫ t in Q, ‖g (t - (y : Euc d))‖) :=
                ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
            _ = ∫⁻ t in Q, ‖g (t - (y : Euc d))‖ₑ :=
                ofReal_integral_norm_eq_lintegral_enorm ((hg.comp_sub_right (y : Euc d)).integrableOn)
        exact ENNReal.summable_toReal hlt_top |>.congr fun y => ENNReal.toReal_ofReal (norm_nonneg _)
      set InQ : Set Λ := {y : Λ | (y : Euc d) ∈ Q}
      have hInQ_fin : InQ.Finite :=
        ((BoundedDensityRd.finite_and_ncard_cube_le hM (x m) hRm_pos.le).1.preimage
          Subtype.val_injective.injOn).subset fun y hy => ⟨y.2, hy⟩
      have hInQ_card : hInQ_fin.toFinset.card = (Λ ∩ Q).ncard := by
        rw [← Set.ncard_eq_toFinset_card InQ hInQ_fin, ← Set.ncard_image_of_injective InQ Subtype.val_injective]
        congr 1; ext z
        exact ⟨fun ⟨y, hy, hz⟩ => hz ▸ ⟨y.2, hy⟩, fun ⟨hz1, hz2⟩ => ⟨⟨z, hz1⟩, hz2, rfl⟩⟩
      have hsplit_eq : (((2 * R m) ^ d : ℝ) : ℂ) * w - ((Λ ∩ Q).ncard : ℂ) * (∫ u : Euc d, g u) =
          (∑ y ∈ hInQ_fin.toFinset, ((∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u)) +
          (∑' y : Λ, InQᶜ.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y) := by
        have htot : (((2 * R m) ^ d : ℝ) : ℂ) * w =
            ∑' y : Λ, ∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u := by
          rw [← hLHS, hFubini]; exact tsum_congr hshift_int
        rw [htot]
        have hsp : (∑' y : Λ, ∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) =
            (∑' y : Λ, InQ.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y) +
            (∑' y : Λ, InQᶜ.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y) := by
          rw [← (hsum_norm.of_norm.indicator InQ).tsum_add (hsum_norm.of_norm.indicator InQᶜ)]
          refine tsum_congr fun y => ?_
          by_cases hy : y ∈ InQ
          · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
          · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
        rw [hsp]
        have hIn_sum : (∑' y : Λ, InQ.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y) =
            ∑ y ∈ hInQ_fin.toFinset, ∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u := by
          rw [tsum_eq_sum (s := hInQ_fin.toFinset)]
          · exact Finset.sum_congr rfl fun y hy => Set.indicator_of_mem (hInQ_fin.mem_toFinset.mp hy) _
          · intro y hy; rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy
        rw [hIn_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hInQ_card]
        ring
      -- Bound interior term
      have hTerm1 : ‖∑ y ∈ hInQ_fin.toFinset,
            ((∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u)‖ ≤
          (M : ℝ) * (2 * R m + 2) ^ d * η +
          2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * R m + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) := by
        have hpt : ∀ y ∈ hInQ_fin.toFinset,
            ‖(∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u‖ ≤
              η + (if (y : Euc d) ∉ windowSet d .cube (x m) (R m - L) then ∫ u : Euc d, ‖g u‖ else 0) := by
          intro y _
          have hdiff : (∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u =
              - ∫ u in (windowSet d .cube (x m - (y : Euc d)) (R m))ᶜ, g u := by
            have hadd := integral_add_compl (s := windowSet d .cube (x m - (y : Euc d)) (R m))
              (measurableSet_windowSet d .cube _ _) hg
            linear_combination hadd
          rw [hdiff, norm_neg]
          have hle_c : ‖∫ u in (windowSet d .cube (x m - (y : Euc d)) (R m))ᶜ, g u‖ ≤
              ∫ u in (windowSet d .cube (x m - (y : Euc d)) (R m))ᶜ, ‖g u‖ :=
            norm_integral_le_integral_norm _
          by_cases hmid : (y : Euc d) ∈ windowSet d .cube (x m) (R m - L)
          · simp only [hmid, not_true_eq_false, ↓reduceIte, add_zero]
            have hsub : (windowSet d .cube (x m - (y : Euc d)) (R m))ᶜ ⊆ (windowSet d .cube 0 L)ᶜ := by
              rw [compl_subset_compl]
              intro u hu i
              have h1 : |u i| ≤ L := by simpa using hu i
              have h2 : |(y : Euc d) i - x m i| ≤ R m - L := hmid i
              have heq : u i - (x m - (y : Euc d)) i = u i + ((y : Euc d) i - x m i) := by simp; ring
              rw [heq]
              exact (abs_add_le _ _).trans (by linarith)
            exact hle_c.trans ((setIntegral_mono_set hg.norm.integrableOn
              (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans hTail.le)
          · simp only [hmid, not_false_eq_true, ↓reduceIte]
            have hle := hle_c.trans (setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _))
            linarith
        have hsum_le : ‖∑ y ∈ hInQ_fin.toFinset,
              ((∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u)‖ ≤
            (hInQ_fin.toFinset.card : ℝ) * η +
            ((hInQ_fin.toFinset.filter (fun y : Λ => (y : Euc d) ∉ windowSet d .cube (x m) (R m - L))).card : ℝ) *
              (∫ u : Euc d, ‖g u‖) := by
          calc _ ≤ ∑ y ∈ hInQ_fin.toFinset,
                  ‖(∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u‖ :=
                norm_sum_le _ _
            _ ≤ ∑ y ∈ hInQ_fin.toFinset,
                  (η + if (y : Euc d) ∉ windowSet d .cube (x m) (R m - L) then ∫ u : Euc d, ‖g u‖ else 0) :=
                Finset.sum_le_sum hpt
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
                  Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hc1 : (hInQ_fin.toFinset.card : ℝ) ≤ (M : ℝ) * (2 * R m + 2) ^ d := by
          rw [hInQ_card]; exact (BoundedDensityRd.finite_and_ncard_cube_le hM (x m) hRm_pos.le).2
        have hc2 : ((hInQ_fin.toFinset.filter (fun y : Λ => (y : Euc d) ∉ windowSet d .cube (x m) (R m - L))).card : ℝ) ≤
            2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * R m + 2) ^ (d - 1) := by
          set F := hInQ_fin.toFinset.filter (fun y : Λ => (y : Euc d) ∉ windowSet d .cube (x m) (R m - L))
          have himg : Subtype.val '' (F : Set Λ) ⊆
              Λ ∩ (windowSet d .cube (x m) (R m) \ windowSet d .cube (x m) (R m - L)) := by
            rintro _ ⟨y, hyF, rfl⟩
            exact ⟨y.2, hInQ_fin.mem_toFinset.mp (Finset.mem_filter.mp hyF).1, (Finset.mem_filter.mp hyF).2⟩
          have hfinS : (Λ ∩ (windowSet d .cube (x m) (R m) \ windowSet d .cube (x m) (R m - L))).Finite :=
            (BoundedDensityRd.finite_and_ncard_cube_le hM (x m) hRm_pos.le).1.subset
              fun z hz => ⟨hz.1, hz.2.1⟩
          have hnat : F.card ≤ (Λ ∩ (windowSet d .cube (x m) (R m) \ windowSet d .cube (x m) (R m - L))).ncard := by
            rw [← Set.ncard_coe_finset F, ← Set.ncard_image_of_injective (F : Set Λ) Subtype.val_injective]
            exact Set.ncard_le_ncard himg hfinS
          have hsh := BoundedDensityRd.ncard_cube_shell_le hd hM (x m) (R₁ := R m - L) (R₂ := R m)
            (by linarith) (by linarith)
          have heq : R m - (R m - L) + 2 = L + 2 := by ring
          rw [heq] at hsh
          exact (Nat.cast_le.mpr hnat).trans hsh
        have hint_nn : 0 ≤ ∫ u : Euc d, ‖g u‖ := integral_nonneg fun _ => norm_nonneg _
        nlinarith
      -- Bound exterior term: split InQᶜ into Collar = {y ∉ Q | y ∈ Q(x m, R m + L)} and Far
      set Collar : Set Λ := {y : Λ | (y : Euc d) ∈ windowSet d .cube (x m) (R m + L) \ Q}
      set Far : Set Λ := {y : Λ | (y : Euc d) ∉ windowSet d .cube (x m) (R m + L)}
      have hCollar_fin : Collar.Finite := by
        have hfinS : (Λ ∩ (windowSet d .cube (x m) (R m + L) \ Q)).Finite :=
          (BoundedDensityRd.finite_and_ncard_cube_le hM (x m) (by linarith)).1.subset
            fun z hz => ⟨hz.1, hz.2.1⟩
        exact (hfinS.preimage Subtype.val_injective.injOn).subset fun y hy => ⟨y.2, hy⟩
      have hCollar_card : (hCollar_fin.toFinset.card : ℝ) ≤
          2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) := by
        have himg : Subtype.val '' Collar ⊆ Λ ∩ (windowSet d .cube (x m) (R m + L) \ Q) := by
          rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
        have hfinS : (Λ ∩ (windowSet d .cube (x m) (R m + L) \ Q)).Finite :=
          (BoundedDensityRd.finite_and_ncard_cube_le hM (x m) (by linarith)).1.subset
            fun z hz => ⟨hz.1, hz.2.1⟩
        have hnat : hCollar_fin.toFinset.card ≤ (Λ ∩ (windowSet d .cube (x m) (R m + L) \ Q)).ncard := by
          rw [← Set.ncard_eq_toFinset_card Collar hCollar_fin, ← Set.ncard_image_of_injective Collar Subtype.val_injective]
          exact Set.ncard_le_ncard himg hfinS
        have hsh := BoundedDensityRd.ncard_cube_shell_le hd hM (x m) (R₁ := R m) (R₂ := R m + L)
          hRm_pos.le (by linarith)
        have heq : R m + L - R m + 2 = L + 2 := by ring
        rw [heq] at hsh
        exact (Nat.cast_le.mpr hnat).trans hsh
      have hFar_bound : (∑' y : Λ, Far.indicator
            (fun z : Λ => ‖∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u‖) y) ≤
          (M : ℝ) * (2 * R m + 2) ^ d * η := by
        let gTail : Euc d → ENNReal := ((windowSet d .cube 0 L)ᶜ).indicator (fun u => ‖g u‖ₑ)
        have hgTail_meas : AEMeasurable gTail volume :=
          hg.aestronglyMeasurable.enorm.indicator (measurableSet_windowSet d .cube 0 L).compl
        have hton := tsum_lintegral_cube_sub_le hM hgTail_meas (x m) hRm_pos.le
        have hlint_tail : (∫⁻ u : Euc d, gTail u) = ENNReal.ofReal (∫ u in (windowSet d .cube 0 L)ᶜ, ‖g u‖) := by
          dsimp [gTail]
          rw [lintegral_indicator (measurableSet_windowSet d .cube 0 L).compl,
            ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
        have hterm_le : ∀ y : Λ,
            ENNReal.ofReal (Far.indicator
              (fun z : Λ => ‖∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u‖) y) ≤
            ∫⁻ t in Q, gTail (t - (y : Euc d)) := fun y => by
          by_cases hy : y ∈ Far
          · rw [Set.indicator_of_mem hy]
            have hsub : windowSet d .cube (x m - (y : Euc d)) (R m) ⊆ (windowSet d .cube 0 L)ᶜ := by
              intro u hu huL
              apply hy
              intro i
              have h1 : |u i - (x m - (y : Euc d)) i| ≤ R m := hu i
              have h2 : |u i| ≤ L := by simpa using huL i
              have heq : (y : Euc d) i - x m i = (u i - (x m - (y : Euc d)) i) - u i := by simp
              rw [heq]
              exact (abs_sub _ _).trans (by linarith)
            calc ENNReal.ofReal ‖∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u‖
                ≤ ENNReal.ofReal (∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), ‖g u‖) :=
                  ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
              _ = ∫⁻ u in windowSet d .cube (x m - (y : Euc d)) (R m), ‖g u‖ₑ :=
                  ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn
              _ = ∫⁻ u in windowSet d .cube (x m - (y : Euc d)) (R m), gTail u := by
                  refine setLIntegral_congr_fun (measurableSet_windowSet d .cube _ _) fun u hu => ?_
                  dsimp [gTail]
                  exact (Set.indicator_of_mem (hsub hu) (fun u => ‖g u‖ₑ)).symm
              _ = ∫⁻ t in Q, gTail (t - (y : Euc d)) := by
                  rw [← lintegral_indicator (measurableSet_windowSet d .cube (x m - (y : Euc d)) (R m)),
                    ← lintegral_indicator (measurableSet_windowSet d .cube (x m) (R m))]
                  have hcomp := lintegral_sub_right_eq_self (μ := volume)
                    (fun u => (windowSet d .cube (x m - (y : Euc d)) (R m)).indicator gTail u) (y : Euc d)
                  rw [← hcomp]
                  congr 1; ext t
                  have hiff : t ∈ Q ↔ t - (y : Euc d) ∈ windowSet d .cube (x m - (y : Euc d)) (R m) := by
                    simp only [Q, windowSet, mem_ofPred_eq, PiLp.sub_apply, sub_sub_sub_cancel_right]
                  by_cases ht : t ∈ Q
                  · simp [Q, Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mp ht)]
                  · simp [Q, Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mpr ht)]
          · rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]; exact bot_le
        have htsum_en : (∑' y : Λ, ENNReal.ofReal (Far.indicator
              (fun z : Λ => ‖∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u‖) y)) ≤
            ENNReal.ofReal ((M : ℝ) * (2 * R m + 2) ^ d * η) := by
          calc _ ≤ ∑' y : Λ, ∫⁻ t in Q, gTail (t - (y : Euc d)) := ENNReal.tsum_le_tsum hterm_le
            _ ≤ ENNReal.ofReal ((M : ℝ) * (2 * R m + 2) ^ d) * ∫⁻ u : Euc d, gTail u := hton
            _ = ENNReal.ofReal ((M : ℝ) * (2 * R m + 2) ^ d) *
                  ENNReal.ofReal (∫ u in (windowSet d .cube 0 L)ᶜ, ‖g u‖) := by rw [hlint_tail]
            _ = ENNReal.ofReal (((M : ℝ) * (2 * R m + 2) ^ d) * (∫ u in (windowSet d .cube 0 L)ᶜ, ‖g u‖)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ ENNReal.ofReal ((M : ℝ) * (2 * R m + 2) ^ d * η) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hTail.le (by positivity))
        have hsum_far : Summable (fun y : Λ => Far.indicator
              (fun z : Λ => ‖∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u‖) y) :=
          hsum_norm.indicator Far
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => Set.indicator_nonneg (fun _ _ => norm_nonneg _) y)
          hsum_far] at htsum_en
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htsum_en
      have hTerm2 : ‖∑' y : Λ, InQᶜ.indicator
            (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y‖ ≤
          2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) +
          (M : ℝ) * (2 * R m + 2) ^ d * η := by
        have hsplit_out : ∀ y : Λ,
            InQᶜ.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y =
            Collar.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y +
            Far.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y := fun y => by
          by_cases h1 : (y : Euc d) ∈ Q
          · have hin : y ∈ InQ := h1
            have hc : y ∉ Collar := fun h => h.2 h1
            have hf : y ∉ Far := fun h => h (windowSet_mono .cube (x m) (by linarith) h1)
            simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin),
              Set.indicator_of_notMem hc, Set.indicator_of_notMem hf]
          · have hin : y ∉ InQ := h1
            by_cases h2 : (y : Euc d) ∈ windowSet d .cube (x m) (R m + L)
            · have hc : y ∈ Collar := ⟨h2, h1⟩
              have hf : y ∉ Far := fun h => h h2
              simp [Set.indicator_of_mem (Set.mem_compl hin),
                Set.indicator_of_mem hc, Set.indicator_of_notMem hf]
            · have hc : y ∉ Collar := fun h => h2 h.1
              have hf : y ∈ Far := h2
              simp [Set.indicator_of_mem (Set.mem_compl hin),
                Set.indicator_of_notMem hc, Set.indicator_of_mem hf]
        simp_rw [hsplit_out]
        rw [(hsum_norm.of_norm.indicator Collar).tsum_add (hsum_norm.of_norm.indicator Far)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [tsum_eq_sum (s := hCollar_fin.toFinset) (fun y hy => by
            rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)]
          calc ‖∑ y ∈ hCollar_fin.toFinset,
                  Collar.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y‖
              ≤ ∑ y ∈ hCollar_fin.toFinset,
                  ‖Collar.indicator (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _y ∈ hCollar_fin.toFinset, (∫ u : Euc d, ‖g u‖) := by
                refine Finset.sum_le_sum fun y hy => ?_
                rw [Set.indicator_of_mem (hCollar_fin.mem_toFinset.mp hy)]
                exact (norm_integral_le_integral_norm _).trans
                  (setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _))
            _ = (hCollar_fin.toFinset.card : ℝ) * (∫ u : Euc d, ‖g u‖) := by simp
            _ ≤ 2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) :=
                mul_le_mul_of_nonneg_right hCollar_card (integral_nonneg fun _ => norm_nonneg _)
        · calc ‖∑' y : Λ, Far.indicator
                  (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y‖
              ≤ ∑' y : Λ, ‖Far.indicator
                  (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y‖ :=
                norm_tsum_le_tsum_norm (by
                  refine (hsum_norm.indicator Far).congr fun y => ?_
                  by_cases hy : y ∈ Far <;> simp [hy])
            _ = ∑' y : Λ, Far.indicator
                  (fun z : Λ => ‖∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u‖) y := by
                refine tsum_congr fun y => ?_
                by_cases hy : y ∈ Far <;> simp [hy]
            _ ≤ (M : ℝ) * (2 * R m + 2) ^ d * η := hFar_bound
      -- Combine Term1 + Term2 and divide by (2 * R m)^d
      have hVol_pos : 0 < (2 * R m) ^ d := by positivity
      have hEq_div : w - (((Λ ∩ Q).ncard : ℝ) / (2 * R m) ^ d : ℂ) * (∫ u : Euc d, g u) =
          ((((2 * R m) ^ d : ℝ) : ℂ) * w - ((Λ ∩ Q).ncard : ℂ) * (∫ u : Euc d, g u)) /
            (((2 * R m) ^ d : ℝ) : ℂ) := by
        have hne : (((2 * R m) ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVol_pos.ne'
        push_cast at hne ⊢
        field_simp [hne]
      rw [hEq_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVol_pos, hsplit_eq]
      have hTot_num : ‖(∑ y ∈ hInQ_fin.toFinset,
              ((∫ u in windowSet d .cube (x m - (y : Euc d)) (R m), g u) - ∫ u : Euc d, g u)) +
            (∑' y : Λ, InQᶜ.indicator
              (fun z : Λ => ∫ u in windowSet d .cube (x m - (z : Euc d)) (R m), g u) y)‖ ≤
          2 * (M : ℝ) * (2 * R m + 2) ^ d * η +
          4 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) := by
        have hpow_le : (2 * R m + 2) ^ (d - 1) ≤ (2 * (R m + L) + 2) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (d - 1)
        have hint_nn : 0 ≤ ∫ u : Euc d, ‖g u‖ := integral_nonneg fun _ => norm_nonneg _
        have h1 := (norm_add_le _ _).trans (add_le_add hTerm1 hTerm2)
        have h2 : 2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * R m + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) ≤
            2 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖) := by
          gcongr
        linarith
      calc _ ≤ (2 * (M : ℝ) * (2 * R m + 2) ^ d * η +
              4 * (d : ℝ) * (M : ℝ) * (L + 2) * (2 * (R m + L) + 2) ^ (d - 1) * (∫ u : Euc d, ‖g u‖)) /
              (2 * R m) ^ d := div_le_div_of_nonneg_right hTot_num hVol_pos.le
        _ = 2 * (M : ℝ) * (1 + 1 / R m) ^ d * η +
            4 * (d : ℝ) * (M : ℝ) * (L + 2) * (1 + (L + 1) / R m) ^ (d - 1) *
              (∫ u : Euc d, ‖g u‖) / (2 * R m) := by
            have hd_eq : (2 * R m) ^ d = (2 * R m) ^ (d - 1) * (2 * R m) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
            have h1 : (2 * R m + 2) / (2 * R m) = 1 + 1 / R m := by field_simp [hRm_pos.ne']
            have h2 : (2 * (R m + L) + 2) / (2 * R m) = 1 + (L + 1) / R m := by field_simp [hRm_pos.ne']; ring
            rw [add_div]
            congr 1
            · rw [← h1, div_pow]; field_simp [hVol_pos.ne']
            · rw [hd_eq, ← h2, div_pow]; field_simp [(pow_pos (by positivity : 0 < 2 * R m) (d - 1)).ne']
    -- Take limit m → ∞
    have hLHS_lim : Tendsto (fun m =>
        ‖w - (((Λ ∩ windowSet d .cube (x m) (R m)).ncard : ℝ) / (2 * R m) ^ d : ℂ) *
          (∫ u : Euc d, g u)‖)
        atTop (𝓝 ‖w - (D : ℂ) * ∫ u : Euc d, g u‖) := by
      have hDlim' : Tendsto (fun m =>
          ((Λ ∩ windowSet d .cube (x m) (R m)).ncard : ℝ) / (2 * R m) ^ d) atTop (𝓝 D) := by
        refine hDlim.congr' ?_
        filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with m hm
        rw [volume_windowSet_cube d (x m) hm.le, ENNReal.toReal_ofReal (by positivity)]
      have hLim := ((tendsto_const_nhds (x := w)).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hDlim').mul
          (tendsto_const_nhds (x := ∫ u : Euc d, g u)))).norm
      refine hLim.congr fun m => ?_
      simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have hRHS_lim : Tendsto (fun m =>
        2 * (M : ℝ) * (1 + 1 / R m) ^ d * η +
        4 * (d : ℝ) * (M : ℝ) * (L + 2) * (1 + (L + 1) / R m) ^ (d - 1) *
          (∫ u : Euc d, ‖g u‖) / (2 * R m))
        atTop (𝓝 (2 * (M : ℝ) * η)) := by
      have hinv1 : Tendsto (fun m => 1 / R m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hRtop
      have hinv2 : Tendsto (fun m => (L + 1) / R m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hRtop
      have h1 : Tendsto (fun m => 2 * (M : ℝ) * (1 + 1 / R m) ^ d * η) atTop (𝓝 (2 * (M : ℝ) * η)) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv1).pow d
        simpa using ((tendsto_const_nhds.mul this).mul tendsto_const_nhds)
      have h2 : Tendsto (fun m =>
          4 * (d : ℝ) * (M : ℝ) * (L + 2) * (1 + (L + 1) / R m) ^ (d - 1) *
            (∫ u : Euc d, ‖g u‖) / (2 * R m)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun m =>
            4 * (d : ℝ) * (M : ℝ) * (L + 2) * (1 + (L + 1) / R m) ^ (d - 1) *
              (∫ u : Euc d, ‖g u‖)) atTop
            (𝓝 (4 * (d : ℝ) * (M : ℝ) * (L + 2) * 1 ^ (d - 1) * (∫ u : Euc d, ‖g u‖))) := by
          simpa using (((tendsto_const_nhds.mul (((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).pow (d - 1)))).mul
            tendsto_const_nhds)
        have hden : Tendsto (fun m => 2 * R m) atTop atTop :=
          hRtop.const_mul_atTop (by norm_num)
        exact hnum.div_atTop hden
      simpa using h1.add h2
    have hle := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hdisc
    have h2Mη : 2 * (M : ℝ) * η ≤ ε := by
      dsimp [η]
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (d + 1) * ((M : ℝ) + 1) := by nlinarith
      have hden_pos : 0 < 2 * (2 ^ (d + 1) * ((M : ℝ) + 1)) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith
    exact hle.trans h2Mη
  have h1 := hEq_of_mem D₁ hD₁
  have h2 := hEq_of_mem D₂ hD₂
  have hint_ne : (∫ u : Euc d, g u) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact hw h1
  have hCeq : (D₁ : ℂ) = (D₂ : ℂ) := mul_right_cancel₀ hint_ne (h1.symm.trans h2)
  exact hneq (Complex.ofReal_injective hCeq)

/-- **Product-lattice specialization (`prodPoint_no_nonzero_tiling`):**
if `Dmin < Dmax` both lie in `beurlingSpectrumRd d .cube Λ_prod`, then no `g ∈ L¹(ℝ^d)` tiles `ℝ^d`
with `Λ_prod` at any nonzero level `w ≠ 0`. -/
theorem prodPoint_no_nonzero_tiling {d : ℕ} (hd : 1 ≤ d) {lam₁ : ℤ → ℝ} {g_min : ℝ}
    (hg_min : 0 < g_min) (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    {Dmin Dmax : ℝ} (hDlt : Dmin < Dmax)
    (hDmin : Dmin ∈ beurlingSpectrumRd d .cube (Set.range (prodPoint d lam₁)))
    (hDmax : Dmax ∈ beurlingSpectrumRd d .cube (Set.range (prodPoint d lam₁))) :
    ∀ (g : Euc d → ℂ) (w : ℂ), Integrable g → w ≠ 0 →
      ¬ TilesAtLevelRd d g (Set.range (prodPoint d lam₁)) w :=
  no_nonzero_tiling_of_beurlingSpectrumRd_nontrivial hd
    (prodPoint_boundedDensityRd hd hg_min hGap) hDmin hDmax hDlt.ne

end KLLevelZero.Lane1
end
