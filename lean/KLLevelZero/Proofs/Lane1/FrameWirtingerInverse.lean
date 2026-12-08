/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import KLLevelZero.Defs.SpectralObjects
public import KLLevelZero.Proofs.Lane1.FrameBounds

/-!
# Wirtinger–Bernstein Frame Bound and Uniform Right Inverse (Lemma 2.3 Parts 2 & 3)

100%-unconditional proofs of:
- 1D Wirtinger inequality (`wirtinger_1d`, `wirtinger_1d_right`) via anti-periodic 4-piece
  reflection and `AddCircle` Parseval (`hasSum_sq_fourierCoeffOn`);
- Lemma 2.3(2) (`lem_2_3_part2`): explicit `C₀`-independent Wirtinger–Bernstein frame bound;
- Lemma 2.3(3) (`lem_2_3_part3`): real Hilbert subspace `HermL2`, Hilbert adjoint `Aadj`,
  Neumann-series inversion of `S = A† A`, and uniform right inverse `R`;
- Combined `lem_2_3_frame_proof` matching `KLLevelZero.lem_2_3_frame`.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set
open scoped FourierTransform ComplexConjugate SchwartzMap

/-! ### Part 1: 1D Wirtinger Inequality via Anti-Periodic Reflection and `AddCircle` Parseval -/

/-- **1D Wirtinger inequality (left endpoint zero):** for `ℓ > 0` and `u ∈ C¹([0, ℓ]; ℂ)` with
`u 0 = 0`, `∫ x in 0..ℓ, ‖u x‖² ≤ (2ℓ / π)² ∫ x in 0..ℓ, ‖u' x‖²`. -/
lemma wirtinger_1d {ℓ : ℝ} (hℓ : 0 < ℓ) {u u' : ℝ → ℂ}
    (hDeriv : ∀ x ∈ Icc (0 : ℝ) ℓ, HasDerivAt u (u' x) x)
    (hCont' : ContinuousOn u' (Icc (0 : ℝ) ℓ))
    (hu0 : u 0 = 0) :
    (∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2) ≤ (2 * ℓ / Real.pi) ^ 2 * (∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2) := by
  have hCont : ContinuousOn u (Icc (0 : ℝ) ℓ) := fun x hx =>
    (hDeriv x hx).continuousAt.continuousWithinAt
  have h4ℓ : (0 : ℝ) < 4 * ℓ := by linarith
  -- Anti-periodic even-then-odd 4-piece reflection on [0, 4ℓ]
  let v : ℝ → ℂ := fun x =>
    if x ≤ ℓ then u x
    else if x ≤ 2 * ℓ then u (2 * ℓ - x)
    else if x ≤ 3 * ℓ then -u (x - 2 * ℓ)
    else -u (4 * ℓ - x)
  let w : ℝ → ℂ := fun x =>
    if x ≤ ℓ then u' x
    else if x ≤ 2 * ℓ then -u' (2 * ℓ - x)
    else if x ≤ 3 * ℓ then -u' (x - 2 * ℓ)
    else u' (4 * ℓ - x)
  -- Bounds on u and u' on [0, ℓ]
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont'
  set Bv := max Mu 0
  set Bw := max Mw 0
  have hvBnd : ∀ x ∈ Ioc (0 : ℝ) (4 * ℓ), ‖v x‖ ≤ Bv := by
    intro x hx
    dsimp only [v]
    split_ifs with h1 h2 h3
    · exact le_trans (hMu x ⟨hx.1.le, h1⟩) (le_max_left _ _)
    · exact le_trans (hMu (2 * ℓ - x) ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · rw [norm_neg]; exact le_trans (hMu (x - 2 * ℓ) ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · rw [norm_neg]; exact le_trans (hMu (4 * ℓ - x) ⟨by linarith [hx.2], by linarith⟩) (le_max_left _ _)
  have hwBnd : ∀ x ∈ Ioc (0 : ℝ) (4 * ℓ), ‖w x‖ ≤ Bw := by
    intro x hx
    dsimp only [w]
    split_ifs with h1 h2 h3
    · exact le_trans (hMw x ⟨hx.1.le, h1⟩) (le_max_left _ _)
    · rw [norm_neg]; exact le_trans (hMw (2 * ℓ - x) ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · rw [norm_neg]; exact le_trans (hMw (x - 2 * ℓ) ⟨by linarith, by linarith⟩) (le_max_left _ _)
    · exact le_trans (hMw (4 * ℓ - x) ⟨by linarith [hx.2], by linarith⟩) (le_max_left _ _)
  -- Helper: AEStronglyMeasurable on Ioc (0) (4 * ℓ) by decomposing into the 4 pieces
  have hPieceMeas : ∀ (f : ℝ → ℂ),
      ContinuousOn f (Icc (0 : ℝ) ℓ) →
      ∀ (s₁ s₂ s₃ s₄ : ℂ),
        AEStronglyMeasurable
          (fun x => if x ≤ ℓ then s₁ * f x
            else if x ≤ 2 * ℓ then s₂ * f (2 * ℓ - x)
            else if x ≤ 3 * ℓ then s₃ * f (x - 2 * ℓ)
            else s₄ * f (4 * ℓ - x))
          (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) := by
    intro f hf s₁ s₂ s₃ s₄
    have hUnion : Ioc (0 : ℝ) (4 * ℓ) =
        (Ioc 0 ℓ ∪ Ioc ℓ (2 * ℓ)) ∪ (Ioc (2 * ℓ) (3 * ℓ) ∪ Ioc (3 * ℓ) (4 * ℓ)) := by
      ext x; simp only [mem_Ioc, mem_union]; constructor
      · intro ⟨h0, h4⟩
        by_cases h1 : x ≤ ℓ
        · exact Or.inl (Or.inl ⟨h0, h1⟩)
        · by_cases h2 : x ≤ 2 * ℓ
          · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
          · by_cases h3 : x ≤ 3 * ℓ
            · exact Or.inr (Or.inl ⟨lt_of_not_ge h2, h3⟩)
            · exact Or.inr (Or.inr ⟨lt_of_not_ge h3, h4⟩)
      · rintro ((⟨h0, h1⟩ | ⟨h1, h2⟩) | (⟨h2, h3⟩ | ⟨h3, h4⟩)) <;> constructor <;> linarith
    rw [hUnion, aestronglyMeasurable_union_iff, aestronglyMeasurable_union_iff,
      aestronglyMeasurable_union_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · refine (((continuousOn_const (c := s₁)).mul (hf.mono Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioc).congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun x hx => ?_))
      dsimp only; simp [hx.2]
    · have hC : ContinuousOn (fun x => s₂ * f (2 * ℓ - x)) (Ioc ℓ (2 * ℓ)) :=
        continuousOn_const.mul (hf.comp (continuousOn_const.sub continuousOn_id)
          fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      refine (hC.aestronglyMeasurable measurableSet_Ioc).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_))
      have h1 : ¬ x ≤ ℓ := not_le.mpr hx.1
      simp [h1, hx.2]
    · have hC : ContinuousOn (fun x => s₃ * f (x - 2 * ℓ)) (Ioc (2 * ℓ) (3 * ℓ)) :=
        continuousOn_const.mul (hf.comp (continuousOn_id.sub continuousOn_const)
          fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      refine (hC.aestronglyMeasurable measurableSet_Ioc).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_))
      have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
      have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr hx.1
      simp [h1, h2, hx.2]
    · have hC : ContinuousOn (fun x => s₄ * f (4 * ℓ - x)) (Ioc (3 * ℓ) (4 * ℓ)) :=
        continuousOn_const.mul (hf.comp (continuousOn_const.sub continuousOn_id)
          fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      refine (hC.aestronglyMeasurable measurableSet_Ioc).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_))
      have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
      have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr (by linarith [hx.1])
      have h3 : ¬ x ≤ 3 * ℓ := not_le.mpr hx.1
      simp [h1, h2, h3]
  have hvMeas : AEStronglyMeasurable v (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) := by
    have hEq : v = fun x => if x ≤ ℓ then (1 : ℂ) * u x
        else if x ≤ 2 * ℓ then (1 : ℂ) * u (2 * ℓ - x)
        else if x ≤ 3 * ℓ then (-1 : ℂ) * u (x - 2 * ℓ)
        else (-1 : ℂ) * u (4 * ℓ - x) := by ext x; dsimp only [v]; split_ifs <;> ring
    rw [hEq]; exact hPieceMeas u hCont 1 1 (-1) (-1)
  have hwMeas : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) := by
    have hEq : w = fun x => if x ≤ ℓ then (1 : ℂ) * u' x
        else if x ≤ 2 * ℓ then (-1 : ℂ) * u' (2 * ℓ - x)
        else if x ≤ 3 * ℓ then (-1 : ℂ) * u' (x - 2 * ℓ)
        else (1 : ℂ) * u' (4 * ℓ - x) := by ext x; dsimp only [w]; split_ifs <;> ring
    rw [hEq]; exact hPieceMeas u' hCont' 1 (-1) (-1) 1
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hvMem : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) :=
    MemLp.of_bound hvMeas Bv ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hvBnd))
  have hwMem : MemLp w 2 (volume.restrict (Ioc (0 : ℝ) (4 * ℓ))) :=
    MemLp.of_bound hwMeas Bw ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hwBnd))
  have hSub4 : ∀ {a₁ b₁ : ℝ}, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 4 * ℓ → uIcc a₁ b₁ ⊆ uIcc (0 : ℝ) (4 * ℓ) :=
    fun ha₁ hab hb₁ => by
      rw [uIcc_of_le hab, uIcc_of_le h4ℓ.le]; exact Icc_subset_Icc ha₁ hb₁
  -- Split any intervalIntegral on 0..(4*ℓ) into the 4 pieces
  have hSplit4 : ∀ {g : ℝ → ℂ},
      IntervalIntegrable g volume 0 ℓ →
      IntervalIntegrable g volume ℓ (2 * ℓ) →
      IntervalIntegrable g volume (2 * ℓ) (3 * ℓ) →
      IntervalIntegrable g volume (3 * ℓ) (4 * ℓ) →
      (∫ x in (0 : ℝ)..(4 * ℓ), g x) =
        (∫ x in (0 : ℝ)..ℓ, g x) + (∫ x in ℓ..(2 * ℓ), g x) +
        (∫ x in (2 * ℓ)..(3 * ℓ), g x) + (∫ x in (3 * ℓ)..(4 * ℓ), g x) := by
    intro g h1 h2 h3 h4
    have h12 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have h1234 := intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4
    rw [← h1234, ← h123, ← h12]
  have hSplit4Real : ∀ {g : ℝ → ℝ},
      IntervalIntegrable g volume 0 ℓ →
      IntervalIntegrable g volume ℓ (2 * ℓ) →
      IntervalIntegrable g volume (2 * ℓ) (3 * ℓ) →
      IntervalIntegrable g volume (3 * ℓ) (4 * ℓ) →
      (∫ x in (0 : ℝ)..(4 * ℓ), g x) =
        (∫ x in (0 : ℝ)..ℓ, g x) + (∫ x in ℓ..(2 * ℓ), g x) +
        (∫ x in (2 * ℓ)..(3 * ℓ), g x) + (∫ x in (3 * ℓ)..(4 * ℓ), g x) := by
    intro g h1 h2 h3 h4
    have h12 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have h1234 := intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4
    rw [← h1234, ← h123, ← h12]
  -- L² norms on [0, 4ℓ] equal 4 times L² norms on [0, ℓ]
  have hvNormSq : (∫ x in (0 : ℝ)..(4 * ℓ), ‖v x‖ ^ 2) = 4 * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
    have hvSqInt : IntervalIntegrable (fun x => ‖v x‖ ^ 2) volume 0 (4 * ℓ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4ℓ.le]
      exact (hvMem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Filter.Eventually.of_forall fun x => by simp)
    rw [hSplit4Real
      (hvSqInt.mono_set (hSub4 le_rfl hℓ.le (by linarith)))
      (hvSqInt.mono_set (hSub4 hℓ.le (by linarith) (by linarith)))
      (hvSqInt.mono_set (hSub4 (by linarith) (by linarith) (by linarith)))
      (hvSqInt.mono_set (hSub4 (by linarith) (by linarith) le_rfl))]
    have hI1 : (∫ x in (0 : ℝ)..ℓ, ‖v x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
        rw [uIoc_of_le hℓ.le] at hx; dsimp only [v]; rw [ite_eq_left_iff.mpr fun h => (h hx.2).elim])
    have hI2 : (∫ x in ℓ..(2 * ℓ), ‖v x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
      have hc : (∫ x in ℓ..(2 * ℓ), ‖v x‖ ^ 2) = ∫ x in ℓ..(2 * ℓ), ‖u (2 * ℓ - x)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
          have h1 : ¬ x ≤ ℓ := not_le.mpr hx.1
          simp [h1, hx.2])
      rw [hc, intervalIntegral.integral_comp_sub_left (fun t => ‖u t‖ ^ 2) (2 * ℓ)]
      congr 1 <;> ring
    have hI3 : (∫ x in (2 * ℓ)..(3 * ℓ), ‖v x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
      have hc : (∫ x in (2 * ℓ)..(3 * ℓ), ‖v x‖ ^ 2) = ∫ x in (2 * ℓ)..(3 * ℓ), ‖u (x - 2 * ℓ)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr hx.1
          simp [h1, h2, hx.2])
      rw [hc, intervalIntegral.integral_comp_sub_right (fun t => ‖u t‖ ^ 2) (2 * ℓ)]
      congr 1 <;> ring
    have hI4 : (∫ x in (3 * ℓ)..(4 * ℓ), ‖v x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
      have hc : (∫ x in (3 * ℓ)..(4 * ℓ), ‖v x‖ ^ 2) = ∫ x in (3 * ℓ)..(4 * ℓ), ‖u (4 * ℓ - x)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr (by linarith [hx.1])
          have h3 : ¬ x ≤ 3 * ℓ := not_le.mpr hx.1
          simp [h1, h2, h3])
      rw [hc, intervalIntegral.integral_comp_sub_left (fun t => ‖u t‖ ^ 2) (4 * ℓ)]
      congr 1 <;> ring
    rw [hI1, hI2, hI3, hI4]; ring
  have hwNormSq : (∫ x in (0 : ℝ)..(4 * ℓ), ‖w x‖ ^ 2) = 4 * ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
    have hwSqInt : IntervalIntegrable (fun x => ‖w x‖ ^ 2) volume 0 (4 * ℓ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4ℓ.le]
      exact (hwMem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Filter.Eventually.of_forall fun x => by simp)
    rw [hSplit4Real
      (hwSqInt.mono_set (hSub4 le_rfl hℓ.le (by linarith)))
      (hwSqInt.mono_set (hSub4 hℓ.le (by linarith) (by linarith)))
      (hwSqInt.mono_set (hSub4 (by linarith) (by linarith) (by linarith)))
      (hwSqInt.mono_set (hSub4 (by linarith) (by linarith) le_rfl))]
    have hI1 : (∫ x in (0 : ℝ)..ℓ, ‖w x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
        rw [uIoc_of_le hℓ.le] at hx; dsimp only [w]; rw [ite_eq_left_iff.mpr fun h => (h hx.2).elim])
    have hI2 : (∫ x in ℓ..(2 * ℓ), ‖w x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
      have hc : (∫ x in ℓ..(2 * ℓ), ‖w x‖ ^ 2) = ∫ x in ℓ..(2 * ℓ), ‖u' (2 * ℓ - x)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr hx.1
          simp [h1, hx.2])
      rw [hc, intervalIntegral.integral_comp_sub_left (fun t => ‖u' t‖ ^ 2) (2 * ℓ)]
      congr 1 <;> ring
    have hI3 : (∫ x in (2 * ℓ)..(3 * ℓ), ‖w x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
      have hc : (∫ x in (2 * ℓ)..(3 * ℓ), ‖w x‖ ^ 2) = ∫ x in (2 * ℓ)..(3 * ℓ), ‖u' (x - 2 * ℓ)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr hx.1
          simp [h1, h2, hx.2])
      rw [hc, intervalIntegral.integral_comp_sub_right (fun t => ‖u' t‖ ^ 2) (2 * ℓ)]
      congr 1 <;> ring
    have hI4 : (∫ x in (3 * ℓ)..(4 * ℓ), ‖w x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
      have hc : (∫ x in (3 * ℓ)..(4 * ℓ), ‖w x‖ ^ 2) = ∫ x in (3 * ℓ)..(4 * ℓ), ‖u' (4 * ℓ - x)‖ ^ 2 :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr (by linarith [hx.1])
          have h3 : ¬ x ≤ 3 * ℓ := not_le.mpr hx.1
          simp [h1, h2, h3])
      rw [hc, intervalIntegral.integral_comp_sub_left (fun t => ‖u' t‖ ^ 2) (4 * ℓ)]
      congr 1 <;> ring
    rw [hI1, hI2, hI3, hI4]; ring
  -- Zero-th Fourier coefficient vanishes: fourierCoeffOn h4ℓ v 0 = 0
  have hv0 : fourierCoeffOn h4ℓ v 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    have hZeroInt : (∫ x in (0 : ℝ)..(4 * ℓ), fourier (-(0 : ℤ)) (x : AddCircle (4 * ℓ - 0)) • v x) = 0 := by
      have hEq : (∫ x in (0 : ℝ)..(4 * ℓ), fourier (-(0 : ℤ)) (x : AddCircle (4 * ℓ - 0)) • v x) =
          ∫ x in (0 : ℝ)..(4 * ℓ), v x := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp
      rw [hEq]
      have hvInt : IntervalIntegrable v volume 0 (4 * ℓ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4ℓ.le]
        exact hvMem.integrable one_le_two
      rw [hSplit4
        (hvInt.mono_set (hSub4 le_rfl hℓ.le (by linarith)))
        (hvInt.mono_set (hSub4 hℓ.le (by linarith) (by linarith)))
        (hvInt.mono_set (hSub4 (by linarith) (by linarith) (by linarith)))
        (hvInt.mono_set (hSub4 (by linarith) (by linarith) le_rfl))]
      have hI1 : (∫ x in (0 : ℝ)..ℓ, v x) = ∫ x in (0 : ℝ)..ℓ, u x :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le hℓ.le] at hx; dsimp only [v]; rw [ite_eq_left_iff.mpr fun h => (h hx.2).elim])
      have hI2 : (∫ x in ℓ..(2 * ℓ), v x) = ∫ x in (0 : ℝ)..ℓ, u x := by
        have hc : (∫ x in ℓ..(2 * ℓ), v x) = ∫ x in ℓ..(2 * ℓ), u (2 * ℓ - x) :=
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
            rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
            have h1 : ¬ x ≤ ℓ := not_le.mpr hx.1; simp [h1, hx.2])
        rw [hc, intervalIntegral.integral_comp_sub_left u (2 * ℓ)]
        congr 1 <;> ring
      have hI3 : (∫ x in (2 * ℓ)..(3 * ℓ), v x) = -(∫ x in (0 : ℝ)..ℓ, u x) := by
        have hc : (∫ x in (2 * ℓ)..(3 * ℓ), v x) = ∫ x in (2 * ℓ)..(3 * ℓ), -u (x - 2 * ℓ) :=
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
            rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
            have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
            have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr hx.1; simp [h1, h2, hx.2])
        rw [hc, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right u (2 * ℓ)]
        congr 2 <;> ring
      have hI4 : (∫ x in (3 * ℓ)..(4 * ℓ), v x) = -(∫ x in (0 : ℝ)..ℓ, u x) := by
        have hc : (∫ x in (3 * ℓ)..(4 * ℓ), v x) = ∫ x in (3 * ℓ)..(4 * ℓ), -u (4 * ℓ - x) :=
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
            rw [uIoc_of_le (by linarith)] at hx; dsimp only [v]
            have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
            have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr (by linarith [hx.1])
            have h3 : ¬ x ≤ 3 * ℓ := not_le.mpr hx.1; simp [h1, h2, h3])
        rw [hc, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left u (4 * ℓ)]
        congr 2 <;> ring
      rw [hI1, hI2, hI3, hI4]; ring
    rw [hZeroInt, smul_zero]
  -- Integration by parts on the 4 pieces: fourierCoeffOn h4ℓ w k = (2πi k / (4ℓ)) * fourierCoeffOn h4ℓ v k
  have hCoeffDeriv : ∀ k : ℤ,
      fourierCoeffOn h4ℓ w k =
        (2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ)) * fourierCoeffOn h4ℓ v k := by
    intro k
    set c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ)
    let e : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ))
    have heEq : ∀ x : ℝ, fourier (-k) (x : AddCircle (4 * ℓ - 0)) = e x := fun x => by
      rw [fourier_coe_apply]
      dsimp only [e, c]
      congr 1; simp only [sub_zero, Int.cast_neg]; ring
    have heDeriv : ∀ x : ℝ, HasDerivAt e (c * e x) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (hasDerivAt_id' x).ofReal_comp.const_mul c
      have h2 := h1.cexp
      dsimp only [e]
      rwa [mul_comm (Complex.exp (c * (x : ℂ))) c] at h2
    have heCont : Continuous e :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hFTC_piece : ∀ (a₁ b₁ : ℝ) (F F' : ℝ → ℂ),
        a₁ ≤ b₁ →
        (∀ x ∈ Icc a₁ b₁, HasDerivAt F (F' x) x) →
        ContinuousOn F' (Icc a₁ b₁) →
        (∫ x in a₁..b₁, (c * e x * F x + e x * F' x)) = e b₁ * F b₁ - e a₁ * F a₁ := by
      intro a₁ b₁ F F' hab hFD hF'C
      have hFC : ContinuousOn F (Icc a₁ b₁) := fun x hx => (hFD x hx).continuousAt.continuousWithinAt
      have hInt : IntervalIntegrable (fun x => c * e x * F x + e x * F' x) volume a₁ b₁ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact (((continuousOn_const.mul heCont.continuousOn).mul hFC).add
          (heCont.continuousOn.mul hF'C)).integrableOn_compact isCompact_Icc
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => e x * F x) (fun x hx => ?_) hInt
      rw [uIcc_of_le hab] at hx
      exact (heDeriv x).fun_mul (hFD x hx)
    have hP1 : (∫ x in (0 : ℝ)..ℓ, (c * e x * v x + e x * w x)) = e ℓ * u ℓ - e 0 * u 0 := by
      have hCong : (∫ x in (0 : ℝ)..ℓ, (c * e x * v x + e x * w x)) =
          ∫ x in (0 : ℝ)..ℓ, (c * e x * u x + e x * u' x) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le hℓ.le] at hx; dsimp only [v, w]; simp [hx.2])
      rw [hCong]; exact hFTC_piece 0 ℓ u u' hℓ.le hDeriv hCont'
    have hP2 : (∫ x in ℓ..(2 * ℓ), (c * e x * v x + e x * w x)) = e (2 * ℓ) * u 0 - e ℓ * u ℓ := by
      have hCong : (∫ x in ℓ..(2 * ℓ), (c * e x * v x + e x * w x)) =
          ∫ x in ℓ..(2 * ℓ), (c * e x * u (2 * ℓ - x) + e x * (-u' (2 * ℓ - x))) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v, w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr hx.1; simp [h1, hx.2])
      rw [hCong]
      have hMaps2 : MapsTo (fun x : ℝ => 2 * ℓ - x) (Icc ℓ (2 * ℓ)) (Icc (0 : ℝ) ℓ) :=
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hRes := hFTC_piece ℓ (2 * ℓ) (fun x => u (2 * ℓ - x)) (fun x => -u' (2 * ℓ - x)) (by linarith)
        (fun x hx => by
          have hd := (hDeriv (2 * ℓ - x) (hMaps2 hx)).scomp x
            ((hasDerivAt_const x (2 * ℓ)).sub (hasDerivAt_id' x))
          simpa [Function.comp_def] using hd)
        ((hCont'.comp (continuousOn_const.sub continuousOn_id) hMaps2).neg)
      simpa [show 2 * ℓ - 2 * ℓ = 0 by ring, show 2 * ℓ - ℓ = ℓ by ring] using hRes
    have hP3 : (∫ x in (2 * ℓ)..(3 * ℓ), (c * e x * v x + e x * w x)) =
        e (3 * ℓ) * (-u ℓ) - e (2 * ℓ) * (-u 0) := by
      have hCong : (∫ x in (2 * ℓ)..(3 * ℓ), (c * e x * v x + e x * w x)) =
          ∫ x in (2 * ℓ)..(3 * ℓ), (c * e x * (-u (x - 2 * ℓ)) + e x * (-u' (x - 2 * ℓ))) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v, w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr hx.1; simp [h1, h2, hx.2])
      rw [hCong]
      have hMaps3 : MapsTo (fun x : ℝ => x - 2 * ℓ) (Icc (2 * ℓ) (3 * ℓ)) (Icc (0 : ℝ) ℓ) :=
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hRes := hFTC_piece (2 * ℓ) (3 * ℓ) (fun x => -u (x - 2 * ℓ)) (fun x => -u' (x - 2 * ℓ)) (by linarith)
        (fun x hx => by
          have hd := ((hDeriv (x - 2 * ℓ) (hMaps3 hx)).scomp x
            ((hasDerivAt_id' x).sub (hasDerivAt_const x (2 * ℓ)))).fun_neg
          simpa [Function.comp_def] using hd)
        ((hCont'.comp (continuousOn_id.sub continuousOn_const) hMaps3).neg)
      simpa [show 3 * ℓ - 2 * ℓ = ℓ by ring, show 2 * ℓ - 2 * ℓ = 0 by ring] using hRes
    have hP4 : (∫ x in (3 * ℓ)..(4 * ℓ), (c * e x * v x + e x * w x)) =
        e (4 * ℓ) * (-u 0) - e (3 * ℓ) * (-u ℓ) := by
      have hCong : (∫ x in (3 * ℓ)..(4 * ℓ), (c * e x * v x + e x * w x)) =
          ∫ x in (3 * ℓ)..(4 * ℓ), (c * e x * (-u (4 * ℓ - x)) + e x * u' (4 * ℓ - x)) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; dsimp only [v, w]
          have h1 : ¬ x ≤ ℓ := not_le.mpr (by linarith [hx.1])
          have h2 : ¬ x ≤ 2 * ℓ := not_le.mpr (by linarith [hx.1])
          have h3 : ¬ x ≤ 3 * ℓ := not_le.mpr hx.1; simp [h1, h2, h3])
      rw [hCong]
      have hMaps4 : MapsTo (fun x : ℝ => 4 * ℓ - x) (Icc (3 * ℓ) (4 * ℓ)) (Icc (0 : ℝ) ℓ) :=
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hRes := hFTC_piece (3 * ℓ) (4 * ℓ) (fun x => -u (4 * ℓ - x)) (fun x => u' (4 * ℓ - x)) (by linarith)
        (fun x hx => by
          have hd := ((hDeriv (4 * ℓ - x) (hMaps4 hx)).scomp x
            ((hasDerivAt_const x (4 * ℓ)).sub (hasDerivAt_id' x))).fun_neg
          simpa [Function.comp_def] using hd)
        (hCont'.comp (continuousOn_const.sub continuousOn_id) hMaps4)
      simpa [show 4 * ℓ - 4 * ℓ = 0 by ring, show 4 * ℓ - 3 * ℓ = ℓ by ring] using hRes
    have hIntEV : IntervalIntegrable (fun x => e x * v x) volume 0 (4 * ℓ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4ℓ.le]
      have hM : MemLp (fun x => e x * v x) 2 (volume.restrict (Ioc 0 (4 * ℓ))) :=
        MemLp.of_bound (heCont.aestronglyMeasurable.mul hvMeas) Bv
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => by
            rw [norm_mul]
            have hE1 : ‖e x‖ = 1 := by
              dsimp only [e, c]
              have hEq : -2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ) * (x : ℂ) =
                  (((-2 * Real.pi * (k : ℝ) * x / (4 * ℓ) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [hEq, Complex.norm_exp_ofReal_mul_I]
            rw [hE1, one_mul]; exact hvBnd x hx))
      exact hM.integrable one_le_two
    have hIntEW : IntervalIntegrable (fun x => e x * w x) volume 0 (4 * ℓ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4ℓ.le]
      have hM : MemLp (fun x => e x * w x) 2 (volume.restrict (Ioc 0 (4 * ℓ))) :=
        MemLp.of_bound (heCont.aestronglyMeasurable.mul hwMeas) Bw
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => by
            rw [norm_mul]
            have hE1 : ‖e x‖ = 1 := by
              dsimp only [e, c]
              have hEq : -2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ) * (x : ℂ) =
                  (((-2 * Real.pi * (k : ℝ) * x / (4 * ℓ) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [hEq, Complex.norm_exp_ofReal_mul_I]
            rw [hE1, one_mul]; exact hwBnd x hx))
      exact hM.integrable one_le_two
    have hIntSum : IntervalIntegrable (fun x => c * e x * v x + e x * w x) volume 0 (4 * ℓ) := by
      have : (fun x => c * e x * v x + e x * w x) = fun x => c * (e x * v x) + e x * w x := by
        ext x; ring
      rw [this]; exact (hIntEV.const_mul c).add hIntEW
    have hTot : (∫ x in (0 : ℝ)..(4 * ℓ), (c * e x * v x + e x * w x)) = 0 := by
      rw [hSplit4
        (hIntSum.mono_set (hSub4 le_rfl hℓ.le (by linarith)))
        (hIntSum.mono_set (hSub4 hℓ.le (by linarith) (by linarith)))
        (hIntSum.mono_set (hSub4 (by linarith) (by linarith) (by linarith)))
        (hIntSum.mono_set (hSub4 (by linarith) (by linarith) le_rfl)),
        hP1, hP2, hP3, hP4, hu0]
      ring
    have hLin : c * (∫ x in (0 : ℝ)..(4 * ℓ), e x * v x) + (∫ x in (0 : ℝ)..(4 * ℓ), e x * w x) = 0 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hIntEV.const_mul c) hIntEW]
      simpa [mul_assoc] using hTot
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp_rw [heEq, smul_eq_mul, Complex.real_smul, sub_zero]
    have hEqW : (∫ x in (0 : ℝ)..(4 * ℓ), e x * w x) = (-c) * (∫ x in (0 : ℝ)..(4 * ℓ), e x * v x) := by
      linear_combination hLin
    rw [hEqW]
    have hNegC : -c = 2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ) := by
      dsimp only [c]; ring
    rw [hNegC]; ring
  -- Parseval on [0, 4ℓ]
  have hPV := hasSum_sq_fourierCoeffOn h4ℓ hvMem
  have hPW := hasSum_sq_fourierCoeffOn h4ℓ hwMem
  have hTermLe : ∀ k : ℤ,
      (Real.pi / (2 * ℓ)) ^ 2 * ‖fourierCoeffOn h4ℓ v k‖ ^ 2 ≤ ‖fourierCoeffOn h4ℓ w k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · rw [hk, hv0, norm_zero, zero_pow (by norm_num), mul_zero]; exact sq_nonneg _
    · rw [hCoeffDeriv k, norm_mul, mul_pow]
      have hNormFac : ‖2 * Real.pi * Complex.I * (k : ℂ) / ((4 * ℓ : ℝ) : ℂ)‖ =
          (Real.pi / (2 * ℓ)) * (k.natAbs : ℝ) := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos h4ℓ,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        field_simp [ne_of_gt hℓ]; ring
      rw [hNormFac, mul_pow]
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
        have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
        exact_mod_cast this
      have hkSq : (1 : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith
      have hMul : (Real.pi / (2 * ℓ)) ^ 2 * 1 ≤ (Real.pi / (2 * ℓ)) ^ 2 * (k.natAbs : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hkSq (sq_nonneg _)
      rw [mul_one] at hMul
      exact mul_le_mul_of_nonneg_right hMul (sq_nonneg _)
  have hSumLe : (Real.pi / (2 * ℓ)) ^ 2 * ((4 * ℓ - 0)⁻¹ • ∫ x in (0 : ℝ)..(4 * ℓ), ‖v x‖ ^ 2) ≤
      (4 * ℓ - 0)⁻¹ • ∫ x in (0 : ℝ)..(4 * ℓ), ‖w x‖ ^ 2 := by
    have hL := hPV.mul_left ((Real.pi / (2 * ℓ)) ^ 2)
    rw [← hL.tsum_eq, ← hPW.tsum_eq]
    exact hL.summable.tsum_le_tsum hTermLe hPW.summable
  rw [sub_zero, smul_eq_mul, smul_eq_mul, hvNormSq, hwNormSq] at hSumLe
  have hCancel : (Real.pi / (2 * ℓ)) ^ 2 * (∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
    have h1 : (4 * ℓ)⁻¹ * (4 * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2) = ℓ⁻¹ * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
      field_simp [ne_of_gt hℓ]
    have h2 : (4 * ℓ)⁻¹ * (4 * ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2) = ℓ⁻¹ * ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
      field_simp [ne_of_gt hℓ]
    rw [h1, h2] at hSumLe
    have := mul_le_mul_of_nonneg_left hSumLe hℓ.le
    have hl1 : ℓ * ((Real.pi / (2 * ℓ)) ^ 2 * (ℓ⁻¹ * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2)) =
        (Real.pi / (2 * ℓ)) ^ 2 * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by field_simp [ne_of_gt hℓ]
    have hl2 : ℓ * (ℓ⁻¹ * ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
      field_simp [ne_of_gt hℓ]
    linarith
  have := mul_le_mul_of_nonneg_left hCancel (by positivity : 0 ≤ (2 * ℓ / Real.pi) ^ 2)
  have hInv : (2 * ℓ / Real.pi) ^ 2 * ((Real.pi / (2 * ℓ)) ^ 2 * ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2) =
      ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
    field_simp [ne_of_gt hℓ, ne_of_gt Real.pi_pos]
  linarith

/-- **1D Wirtinger inequality (right endpoint zero):** for `ℓ > 0` and `u ∈ C¹([0, ℓ]; ℂ)` with
`u ℓ = 0`, `∫ x in 0..ℓ, ‖u x‖² ≤ (2ℓ / π)² ∫ x in 0..ℓ, ‖u' x‖²`. -/
lemma wirtinger_1d_right {ℓ : ℝ} (hℓ : 0 < ℓ) {u u' : ℝ → ℂ}
    (hDeriv : ∀ x ∈ Icc (0 : ℝ) ℓ, HasDerivAt u (u' x) x)
    (hCont' : ContinuousOn u' (Icc (0 : ℝ) ℓ))
    (huℓ : u ℓ = 0) :
    (∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2) ≤ (2 * ℓ / Real.pi) ^ 2 * (∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2) := by
  have hMaps : MapsTo (fun t : ℝ => ℓ - t) (Icc (0 : ℝ) ℓ) (Icc (0 : ℝ) ℓ) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hRes := wirtinger_1d hℓ (u := fun t => u (ℓ - t)) (u' := fun t => -u' (ℓ - t))
    (fun t ht => by
      have hd := (hDeriv (ℓ - t) (hMaps ht)).scomp t
        ((hasDerivAt_const t ℓ).sub (hasDerivAt_id' t))
      simpa [Function.comp_def] using hd)
    ((hCont'.comp (continuousOn_const.sub continuousOn_id) hMaps).neg)
    (by simpa using huℓ)
  have h1 : (∫ t in (0 : ℝ)..ℓ, ‖u (ℓ - t)‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u x‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => ‖u x‖ ^ 2) ℓ]; simp
  have h2 : (∫ t in (0 : ℝ)..ℓ, ‖-u' (ℓ - t)‖ ^ 2) = ∫ x in (0 : ℝ)..ℓ, ‖u' x‖ ^ 2 := by
    simp_rw [norm_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun x => ‖u' x‖ ^ 2) ℓ]; simp
  rwa [h1, h2] at hRes

/-! ### Part 2: Lemma 2.3(2) — Explicit `C₀`-Independent Wirtinger–Bernstein Frame Bound -/

/-- **Lemma 2.3(2):** Explicit `C₀`-independent Wirtinger–Bernstein frame bound on `[-b, b]`. -/
theorem lem_2_3_part2
    (Dmin Dmax b : ℝ) (lam : ℤ → ℝ)
    (hDmin : 0 < Dmin) (hD : Dmin ≤ Dmax) (hb0 : 0 < b) (hb : b < Dmin / 2)
    (hGaps : ∀ n : ℤ, 1 / Dmax ≤ lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ 1 / Dmin) :
    ∀ (g : Lp ℂ 2 (volume.restrict (Icc (-b) b))),
      g ∈ HermL2 (Icc (-b) b) →
      Summable (fun n : ℤ => ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ∧
      Dmin * (1 - 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 ≤
        (∑' n : ℤ, ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord (Icc (-b) b) lam g n‖ ^ 2) ≤
        Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 := by
  intro g _hgHerm
  have hDmax : 0 < Dmax := by linarith
  let J := Icc (-b) b
  have hMeasJ : MeasurableSet J := measurableSet_Icc
  have hFinJ : volume J < ⊤ := measure_Icc_lt_top
  let DenseSet : Set (Lp ℂ 2 (volume.restrict J)) :=
    {h | ∃ (g0 : ℝ → ℂ) (hMem : MemLp g0 2 (volume.restrict J)),
      IsSmoothCompactSupportIn (Ioo (-b) b) g0 ∧ h = hMem.toLp g0}
  have hDense : ∀ (f : Lp ℂ 2 (volume.restrict J)) (ε : ℝ), 0 < ε → ∃ h ∈ DenseSet, ‖f - h‖ < ε := by
    intro f ε hε
    obtain ⟨g0, hMem, hSm, hDist⟩ := exists_smooth_compact_approx_Icc hb0 f hε
    exact ⟨hMem.toLp g0, ⟨g0, hMem, hSm, rfl⟩, hDist⟩
  refine extend_frame_bounds_of_dense hFinJ lam
    (L := Dmin * (1 - 2 * b / Dmin) ^ 2) (U := Dmax * (1 + 2 * b / Dmin) ^ 2) (by positivity)
    hDense (fun h hhD => ?_) g
  obtain ⟨g0, hMem, ⟨hg0CD, hg0Supp, hg0Sub⟩, rfl⟩ := hhD
  have hg0SubJ : tsupport g0 ⊆ J := Subset.trans hg0Sub Ioo_subset_Icc_self
  let f : ℝ → ℂ := fun x => ∫ ξ in J, g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
  let g1 : ℝ → ℂ := fun ξ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * g0 ξ
  let f' : ℝ → ℂ := fun x => ∫ ξ in J, g1 ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
  have hSampleEq : ∀ n : ℤ, sampleCoord J lam (hMem.toLp g0) n = f (lam n) := fun n => by
    unfold sampleCoord; dsimp only [f]
    refine integral_congr_ae ?_
    filter_upwards [hMem.coeFn_toLp] with ξ hξ; rw [hξ]
  have hNormSq : ‖hMem.toLp g0‖ ^ 2 = ∫ ξ in J, ‖g0 ξ‖ ^ 2 := memLp_toLp_norm_sq_eq_integral hMem
  have hg1CD : ContDiff ℝ (⊤ : ℕ∞) g1 :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hg0CD
  have hg1Supp : HasCompactSupport g1 := hg0Supp.mul_left
  have hg1SubJ : tsupport g1 ⊆ J := Subset.trans (tsupport_mul_subset_right) hg0SubJ
  -- Derivative f' of f via differentiation under the integral sign
  have hfDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    let F : ℝ → ℝ → ℂ := fun t ξ => g0 ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
    let F' : ℝ → ℝ → ℂ := fun t ξ => g1 ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
    have hBoundInt : Integrable (fun ξ : ℝ => ‖g1 ξ‖) (volume.restrict J) :=
      hg1CD.continuous.norm.continuousOn.integrableOn_compact isCompact_Icc
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict J)
      (F := F) (F' := F') (x₀ := x) (s := univ) (bound := fun ξ => ‖g1 ξ‖)
      univ_mem
      (Filter.Eventually.of_forall fun t =>
        (hg0CD.continuous.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      ((hg0CD.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn.integrableOn_compact isCompact_Icc)
      ((hg1CD.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ t _ => by
        dsimp only [F']
        rw [norm_mul]
        have hE1 : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))‖ = 1 := by
          have hEq : 2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ) =
              (((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hEq, Complex.norm_exp_ofReal_mul_I]
        rw [hE1, mul_one])
      hBoundInt
      (Filter.Eventually.of_forall fun ξ t _ => by
        dsimp only [F, F', g1]
        have hLin : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ))
            (2 * Real.pi * Complex.I * (ξ : ℂ)) t := by
          have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ))
              (2 * Real.pi * Complex.I * (ξ : ℂ)) t := by
            simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (2 * Real.pi * Complex.I * (ξ : ℂ))
          have hEq : (fun s : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ)) =
              fun (s : ℝ) => 2 * Real.pi * Complex.I * (s : ℂ) * (ξ : ℂ) := by ext s; ring
          rwa [hEq] at h1
        have hExp := hLin.cexp.const_mul (g0 ξ)
        convert hExp using 1; ring)
    exact h.2
  have hfCont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfDeriv x).continuousAt
  have hf'Cont : Continuous f' := by
    have hEq : f' = fun x => 𝓕 g1 (-x) := by
      ext x; dsimp only [f']
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ J
      · rw [Set.indicator_of_mem hξ]; dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hξ]
        have h0 : g1 ξ = 0 := by by_contra hne; exact hξ (hg1SubJ (subset_tsupport g1 hne))
        simp [h0]
    rw [hEq]
    let g1S : 𝓢(ℝ, ℂ) := hg1Supp.toSchwartzMap hg1CD
    exact (𝓕 g1S).continuous.comp continuous_neg
  -- Plancherel & Bernstein
  have hPlanchF : (∫ x : ℝ, ‖f x‖ ^ 2) = ‖hMem.toLp g0‖ ^ 2 := by
    rw [hNormSq]; exact plancherel_of_smooth_compact hMeasJ hg0CD hg0Supp hg0SubJ
  have hBernstein : (∫ x : ℝ, ‖f' x‖ ^ 2) ≤ (2 * Real.pi * b) ^ 2 * ‖hMem.toLp g0‖ ^ 2 := by
    rw [plancherel_of_smooth_compact hMeasJ hg1CD hg1Supp hg1SubJ, hNormSq, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hg1CD.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_const.mul (hg0CD.continuous.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
      hMeasJ (fun ξ hξ => ?_)
    dsimp only [g1]
    rw [norm_mul, mul_pow]
    have hNormFac : ‖2 * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hNormFac]
    have hξb : |ξ| ≤ b := abs_le.mpr ⟨hξ.1, hξ.2⟩
    have hSq : (2 * Real.pi * |ξ|) ^ 2 ≤ (2 * Real.pi * b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hξb (by positivity)) 2
    exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
  -- Integrability of ‖f‖² and ‖f'‖² on ℝ
  have hIntF : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume := by
    obtain ⟨Cf, _, hCf⟩ := fourier_decay_sq_of_smooth_compact hg0CD hg0Supp
    have hDom : Integrable (fun x : ℝ => Cf ^ 2 * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hDom.mono' (hfCont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfx : f x = 𝓕 g0 (-x) := by
      dsimp only [f]; rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ J
      · rw [Set.indicator_of_mem hξ]; dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hξ]
        have h0 : g0 ξ = 0 := by by_contra hne; exact hξ (hg0SubJ (subset_tsupport g0 hne))
        simp [h0]
    have h1 : ‖f x‖ ≤ Cf / (1 + x ^ 2) := by rw [hfx]; simpa using hCf (-x)
    have h2 : ‖f x‖ ^ 2 ≤ (Cf / (1 + x ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (Cf / (1 + x ^ 2)) ^ 2 ≤ Cf ^ 2 * (1 + x ^ 2)⁻¹ := by
      rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (sq_nonneg Cf)
    exact le_trans h2 h3
  have hIntF' : Integrable (fun x : ℝ => ‖f' x‖ ^ 2) volume := by
    obtain ⟨Cf', _, hCf'⟩ := fourier_decay_sq_of_smooth_compact hg1CD hg1Supp
    have hDom : Integrable (fun x : ℝ => Cf' ^ 2 * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hDom.mono' (hf'Cont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfx : f' x = 𝓕 g1 (-x) := by
      dsimp only [f']; rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hMeasJ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ J
      · rw [Set.indicator_of_mem hξ]; dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hξ]
        have h0 : g1 ξ = 0 := by by_contra hne; exact hξ (hg1SubJ (subset_tsupport g1 hne))
        simp [h0]
    have h1 : ‖f' x‖ ≤ Cf' / (1 + x ^ 2) := by rw [hfx]; simpa using hCf' (-x)
    have h2 : ‖f' x‖ ^ 2 ≤ (Cf' / (1 + x ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (Cf' / (1 + x ^ 2)) ^ 2 ≤ Cf' ^ 2 * (1 + x ^ 2)⁻¹ := by
      rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (sq_nonneg Cf')
    exact le_trans h2 h3
  have hInvDmaxPos : (0 : ℝ) < 1 / Dmax := by positivity
  -- Midpoint partition m n = (lam n + lam (n + 1)) / 2
  let mid : ℤ → ℝ := fun n => (lam n + lam (n + 1)) / 2
  have hMidBounds : ∀ n : ℤ,
      1 / (2 * Dmax) ≤ lam n - mid (n - 1) ∧ lam n - mid (n - 1) ≤ 1 / (2 * Dmin) ∧
      1 / (2 * Dmax) ≤ mid n - lam n ∧ mid n - lam n ≤ 1 / (2 * Dmin) ∧
      1 / Dmax ≤ mid n - mid (n - 1) ∧ mid n - mid (n - 1) ≤ 1 / Dmin := by
    intro n
    have h1 := hGaps (n - 1)
    have h2 := hGaps n
    have hEq1 : lam n - mid (n - 1) = (lam ((n - 1) + 1) - lam (n - 1)) / 2 := by
      dsimp only [mid]; rw [sub_add_cancel]; ring
    have hEq2 : mid n - lam n = (lam (n + 1) - lam n) / 2 := by dsimp only [mid]; ring
    have hEq3 : mid n - mid (n - 1) = (lam n - mid (n - 1)) + (mid n - lam n) := by ring
    refine ⟨by linarith [h1.1, show (1 / Dmax) / 2 = 1 / (2 * Dmax) by ring],
      by linarith [h1.2, show (1 / Dmin) / 2 = 1 / (2 * Dmin) by ring],
      by linarith [h2.1, show (1 / Dmax) / 2 = 1 / (2 * Dmax) by ring],
      by linarith [h2.2, show (1 / Dmin) / 2 = 1 / (2 * Dmin) by ring], ?_, ?_⟩
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]
  -- Wirtinger on each interval [mid (n - 1), mid n]
  have hWirtCell : ∀ n : ℤ,
      (∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2) ≤
        (1 / (Real.pi * Dmin)) ^ 2 * (∫ x in (mid (n - 1))..(mid n), ‖f' x‖ ^ 2) := by
    intro n
    have hMB := hMidBounds n
    set ℓ₁ := lam n - mid (n - 1)
    set ℓ₂ := mid n - lam n
    have hℓ₁pos : 0 < ℓ₁ := lt_of_lt_of_le (by positivity) hMB.1
    have hℓ₂pos : 0 < ℓ₂ := lt_of_lt_of_le (by positivity) hMB.2.2.1
    have hLeft : (∫ x in (mid (n - 1))..(lam n), ‖f x - f (lam n)‖ ^ 2) ≤
        (1 / (Real.pi * Dmin)) ^ 2 * (∫ x in (mid (n - 1))..(lam n), ‖f' x‖ ^ 2) := by
      have hW := wirtinger_1d_right hℓ₁pos
        (u := fun t => f (mid (n - 1) + t) - f (lam n))
        (u' := fun t => f' (mid (n - 1) + t))
        (fun t _ => by
          have hd := (hfDeriv (mid (n - 1) + t)).scomp t ((hasDerivAt_const t _).add (hasDerivAt_id' t))
          simpa [Function.comp_def] using hd.sub_const (f (lam n)))
        (hf'Cont.comp (continuous_const.add continuous_id)).continuousOn
        (by dsimp only [ℓ₁]; rw [add_sub_cancel, sub_self])
      have hEq1 : (∫ t in (0 : ℝ)..ℓ₁, ‖f (mid (n - 1) + t) - f (lam n)‖ ^ 2) =
          ∫ x in (mid (n - 1))..(lam n), ‖f x - f (lam n)‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left (fun x => ‖f x - f (lam n)‖ ^ 2) (mid (n - 1))]
        dsimp only [ℓ₁]; simp
      have hEq2 : (∫ t in (0 : ℝ)..ℓ₁, ‖f' (mid (n - 1) + t)‖ ^ 2) =
          ∫ x in (mid (n - 1))..(lam n), ‖f' x‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left (fun x => ‖f' x‖ ^ 2) (mid (n - 1))]
        dsimp only [ℓ₁]; simp
      rw [hEq1, hEq2] at hW
      have hC : (2 * ℓ₁ / Real.pi) ^ 2 ≤ (1 / (Real.pi * Dmin)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h1 : 2 * ℓ₁ ≤ 1 / Dmin := by
          have := hMB.2.1; linarith [show 2 * (1 / (2 * Dmin)) = 1 / Dmin by field_simp [ne_of_gt hDmin]]
        calc 2 * ℓ₁ / Real.pi ≤ (1 / Dmin) / Real.pi := div_le_div_of_nonneg_right h1 Real.pi_pos.le
          _ = 1 / (Real.pi * Dmin) := by field_simp [ne_of_gt hDmin, ne_of_gt Real.pi_pos]
      exact le_trans hW (mul_le_mul_of_nonneg_right hC
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    have hRight : (∫ x in (lam n)..(mid n), ‖f x - f (lam n)‖ ^ 2) ≤
        (1 / (Real.pi * Dmin)) ^ 2 * (∫ x in (lam n)..(mid n), ‖f' x‖ ^ 2) := by
      have hW := wirtinger_1d hℓ₂pos
        (u := fun t => f (lam n + t) - f (lam n))
        (u' := fun t => f' (lam n + t))
        (fun t _ => by
          have hd := (hfDeriv (lam n + t)).scomp t ((hasDerivAt_const t _).add (hasDerivAt_id' t))
          simpa [Function.comp_def] using hd.sub_const (f (lam n)))
        (hf'Cont.comp (continuous_const.add continuous_id)).continuousOn
        (by simp)
      have hEq1 : (∫ t in (0 : ℝ)..ℓ₂, ‖f (lam n + t) - f (lam n)‖ ^ 2) =
          ∫ x in (lam n)..(mid n), ‖f x - f (lam n)‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left (fun x => ‖f x - f (lam n)‖ ^ 2) (lam n)]
        dsimp only [ℓ₂]; simp
      have hEq2 : (∫ t in (0 : ℝ)..ℓ₂, ‖f' (lam n + t)‖ ^ 2) =
          ∫ x in (lam n)..(mid n), ‖f' x‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left (fun x => ‖f' x‖ ^ 2) (lam n)]
        dsimp only [ℓ₂]; simp
      rw [hEq1, hEq2] at hW
      have hC : (2 * ℓ₂ / Real.pi) ^ 2 ≤ (1 / (Real.pi * Dmin)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h1 : 2 * ℓ₂ ≤ 1 / Dmin := by
          have := hMB.2.2.2.1; linarith [show 2 * (1 / (2 * Dmin)) = 1 / Dmin by field_simp [ne_of_gt hDmin]]
        calc 2 * ℓ₂ / Real.pi ≤ (1 / Dmin) / Real.pi := div_le_div_of_nonneg_right h1 Real.pi_pos.le
          _ = 1 / (Real.pi * Dmin) := by field_simp [ne_of_gt hDmin, ne_of_gt Real.pi_pos]
      exact le_trans hW (mul_le_mul_of_nonneg_right hC
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    have hContSubSq : Continuous (fun x : ℝ => ‖f x - f (lam n)‖ ^ 2) := by fun_prop
    have hContF'Sq : Continuous (fun x : ℝ => ‖f' x‖ ^ 2) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hContSubSq.intervalIntegrable (mid (n - 1)) (lam n))
        (hContSubSq.intervalIntegrable (lam n) (mid n)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hContF'Sq.intervalIntegrable (mid (n - 1)) (lam n))
        (hContF'Sq.intervalIntegrable (lam n) (mid n))]
    linarith
  -- Per-cell Minkowski inequalities: |√(∫_{I_n} ‖f‖²) - √(|I_n| ‖f(λ_n)‖²)| ≤ √(∫_{I_n} ‖f - f(λ_n)‖²)
  have hCellMink : ∀ n : ℤ,
      Real.sqrt ((mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2) ≤
        Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x‖ ^ 2) +
        Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2) ∧
      Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x‖ ^ 2) ≤
        Real.sqrt ((mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2) +
        Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2) := by
    intro n
    have hle : mid (n - 1) ≤ mid n := by linarith [(hMidBounds n).2.2.2.2.1, hInvDmaxPos]
    have hIntTri : ∀ (p q : ℝ → ℝ), Continuous p → Continuous q →
        (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
        Real.sqrt (∫ x in (mid (n - 1))..(mid n), (p x + q x) ^ 2) ≤
          Real.sqrt (∫ x in (mid (n - 1))..(mid n), p x ^ 2) +
          Real.sqrt (∫ x in (mid (n - 1))..(mid n), q x ^ 2) := by
      intro p q hp hq hp0 hq0
      have hPnn : 0 ≤ ∫ x in (mid (n - 1))..(mid n), p x ^ 2 :=
        intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
      have hQnn : 0 ≤ ∫ x in (mid (n - 1))..(mid n), q x ^ 2 :=
        intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
      rw [Real.sqrt_le_left (by positivity)]
      have hCS : (∫ x in (mid (n - 1))..(mid n), p x * q x) ≤
          Real.sqrt (∫ x in (mid (n - 1))..(mid n), p x ^ 2) *
          Real.sqrt (∫ x in (mid (n - 1))..(mid n), q x ^ 2) := by
        simp_rw [intervalIntegral.integral_of_le hle]
        have : IsFiniteMeasure (volume.restrict (Ioc (mid (n - 1)) (mid n))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
        obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn
        have hMemP : MemLp p (ENNReal.ofReal 2) (volume.restrict (Ioc (mid (n - 1)) (mid n))) :=
          MemLp.of_bound hp.aestronglyMeasurable Mp ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun x hx => hMp x (Ioc_subset_Icc_self hx)))
        have hMemQ : MemLp q (ENNReal.ofReal 2) (volume.restrict (Ioc (mid (n - 1)) (mid n))) :=
          MemLp.of_bound hq.aestronglyMeasurable Mq ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun x hx => hMq x (Ioc_subset_Icc_self hx)))
        have hH := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          (by constructor <;> norm_num)
          (Filter.Eventually.of_forall hp0) (Filter.Eventually.of_forall hq0) hMemP hMemQ
        have hEp : (∫ x in Ioc (mid (n - 1)) (mid n), p x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
            Real.sqrt (∫ x in Ioc (mid (n - 1)) (mid n), p x ^ 2) := by
          rw [← Real.sqrt_eq_rpow]
          congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x => Real.rpow_two _)
        have hEq : (∫ x in Ioc (mid (n - 1)) (mid n), q x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
            Real.sqrt (∫ x in Ioc (mid (n - 1)) (mid n), q x ^ 2) := by
          rw [← Real.sqrt_eq_rpow]
          congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x => Real.rpow_two _)
        rwa [hEp, hEq] at hH
      have hExp : (∫ x in (mid (n - 1))..(mid n), (p x + q x) ^ 2) =
          (∫ x in (mid (n - 1))..(mid n), p x ^ 2) +
          2 * (∫ x in (mid (n - 1))..(mid n), p x * q x) +
          (∫ x in (mid (n - 1))..(mid n), q x ^ 2) := by
        have h1 : (fun x => (p x + q x) ^ 2) = fun x => p x ^ 2 + (2 * (p x * q x) + q x ^ 2) := by
          ext x; ring
        have hIp : IntervalIntegrable (fun x => p x ^ 2) volume (mid (n - 1)) (mid n) :=
          (by fun_prop : Continuous (fun x => p x ^ 2)).intervalIntegrable _ _
        have hIpq : IntervalIntegrable (fun x => 2 * (p x * q x)) volume (mid (n - 1)) (mid n) :=
          (by fun_prop : Continuous (fun x => 2 * (p x * q x))).intervalIntegrable _ _
        have hIq : IntervalIntegrable (fun x => q x ^ 2) volume (mid (n - 1)) (mid n) :=
          (by fun_prop : Continuous (fun x => q x ^ 2)).intervalIntegrable _ _
        rw [h1, intervalIntegral.integral_add hIp (hIpq.add hIq),
          intervalIntegral.integral_add hIpq hIq, intervalIntegral.integral_const_mul]
        ring
      rw [hExp, add_sq, Real.sq_sqrt hPnn, Real.sq_sqrt hQnn]
      linarith
    have hConstEq : (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 =
        ∫ _ in (mid (n - 1))..(mid n), ‖f (lam n)‖ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    constructor
    · rw [hConstEq]
      refine le_trans (Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on hle
        (continuous_const.intervalIntegrable _ _)
        (((hfCont.norm.add (hfCont.sub continuous_const).norm).pow 2).intervalIntegrable _ _)
        fun x _ => pow_le_pow_left₀ (norm_nonneg _) (by
          have : f (lam n) = f x + (f (lam n) - f x) := by ring
          calc ‖f (lam n)‖ = ‖f x + (f (lam n) - f x)‖ := by rw [← this]
            _ ≤ ‖f x‖ + ‖f (lam n) - f x‖ := norm_add_le _ _
            _ = ‖f x‖ + ‖f x - f (lam n)‖ := by rw [norm_sub_rev]) 2))
        (hIntTri (fun x => ‖f x‖) (fun x => ‖f x - f (lam n)‖)
          hfCont.norm (hfCont.sub continuous_const).norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    · rw [hConstEq]
      refine le_trans (Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on hle
        ((hfCont.norm.pow 2).intervalIntegrable _ _)
        (((continuous_const.add (hfCont.sub continuous_const).norm).pow 2).intervalIntegrable _ _)
        fun x _ => pow_le_pow_left₀ (norm_nonneg _) (by
          have : f x = f (lam n) + (f x - f (lam n)) := by ring
          calc ‖f x‖ = ‖f (lam n) + (f x - f (lam n))‖ := by rw [← this]
            _ ≤ ‖f (lam n)‖ + ‖f x - f (lam n)‖ := norm_add_le _ _) 2))
        (hIntTri (fun _ => ‖f (lam n)‖) (fun x => ‖f x - f (lam n)‖)
          continuous_const (hfCont.sub continuous_const).norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  -- Helper: summing adjacent intervals over Finset.Icc (-N : ℤ) N
  have hSumAdj : ∀ (q : ℝ → ℝ), Continuous q → ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ x in (mid (n - 1))..(mid n), q x) =
        ∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), q x := by
    intro q hq N
    have hGen : ∀ (a₀ : ℤ) (k : ℕ),
        (∑ i ∈ Finset.range k, ∫ x in (mid (a₀ + (i : ℤ) - 1))..(mid (a₀ + (i : ℤ))), q x) =
          ∫ x in (mid (a₀ - 1))..(mid (a₀ + (k : ℤ) - 1)), q x := by
      intro a₀ k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have hEq1 : a₀ + ((j + 1 : ℕ) : ℤ) - 1 = a₀ + (j : ℤ) := by push_cast; ring
        rw [hEq1]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
    have hMap : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ x in (mid (n - 1))..(mid n), q x) =
        ∑ i ∈ Finset.range (2 * N + 1),
          ∫ x in (mid (-(N : ℤ) + (i : ℤ) - 1))..(mid (-(N : ℤ) + (i : ℤ))), q x := by
      refine Finset.sum_bij (fun n _ => (n + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        refine ⟨-(N : ℤ) + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; simp only [Finset.mem_Icc] at hn
        have hEq : -(N : ℤ) + ((n + (N : ℤ)).toNat : ℤ) = n := by omega
        rw [hEq]
    rw [hMap, hGen (-(N : ℤ)) (2 * N + 1)]
    congr 2; push_cast; ring
  -- Helper: finite-sum Minkowski from per-term triangle inequality
  have hFinMink : ∀ {s : Finset ℤ} {a b_ e : ℤ → ℝ},
      (∀ n ∈ s, 0 ≤ a n) → (∀ n ∈ s, 0 ≤ b_ n) → (∀ n ∈ s, 0 ≤ e n) →
      (∀ n ∈ s, a n ≤ b_ n + e n) →
      Real.sqrt (∑ n ∈ s, (a n) ^ 2) ≤ Real.sqrt (∑ n ∈ s, (b_ n) ^ 2) + Real.sqrt (∑ n ∈ s, (e n) ^ 2) := by
    intro s a b_ e ha0 hb0' he0 hle
    have hBnn : 0 ≤ ∑ n ∈ s, (b_ n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEnn : 0 ≤ ∑ n ∈ s, (e n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sqrt_le_left (by positivity)]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq s b_ e
    have hCross : ∑ n ∈ s, b_ n * e n ≤
        Real.sqrt (∑ n ∈ s, (b_ n) ^ 2) * Real.sqrt (∑ n ∈ s, (e n) ^ 2) := by
      have hSq : (∑ n ∈ s, b_ n * e n) ^ 2 ≤
          (Real.sqrt (∑ n ∈ s, (b_ n) ^ 2) * Real.sqrt (∑ n ∈ s, (e n) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hBnn, Real.sq_sqrt hEnn]; exact hCS
      have hNN : 0 ≤ ∑ n ∈ s, b_ n * e n := Finset.sum_nonneg fun n hn => mul_nonneg (hb0' n hn) (he0 n hn)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ n ∈ s, (b_ n) ^ 2)) (Real.sqrt_nonneg (∑ n ∈ s, (e n) ^ 2))]
    have hExpSum : (∑ n ∈ s, (b_ n + e n) ^ 2) =
        (∑ n ∈ s, (b_ n) ^ 2) + 2 * (∑ n ∈ s, b_ n * e n) + (∑ n ∈ s, (e n) ^ 2) := by
      have h1 : ∀ n : ℤ, (b_ n + e n) ^ 2 = (b_ n) ^ 2 + 2 * (b_ n * e n) + (e n) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc ∑ n ∈ s, (a n) ^ 2
        ≤ ∑ n ∈ s, (b_ n + e n) ^ 2 :=
          Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (ha0 n hn) (hle n hn) 2
      _ = (∑ n ∈ s, (b_ n) ^ 2) + 2 * (∑ n ∈ s, b_ n * e n) + (∑ n ∈ s, (e n) ^ 2) := hExpSum
      _ ≤ (Real.sqrt (∑ n ∈ s, (b_ n) ^ 2) + Real.sqrt (∑ n ∈ s, (e n) ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hBnn, Real.sq_sqrt hEnn]; linarith
  -- Bound finite sums over Finset.Icc (-N : ℤ) N
  have hFinStep : ∀ N : ℕ,
      Real.sqrt (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2) ≤
        (1 + 2 * b / Dmin) * ‖hMem.toLp g0‖ ∧
      Real.sqrt (∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2) ≤
        Real.sqrt (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2) +
        (2 * b / Dmin) * ‖hMem.toLp g0‖ := by
    intro N
    set s := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let aF : ℤ → ℝ := fun n => Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x‖ ^ 2)
    let bF : ℤ → ℝ := fun n => Real.sqrt ((mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2)
    let eF : ℤ → ℝ := fun n => Real.sqrt (∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2)
    have hAsq : ∑ n ∈ s, (aF n) ^ 2 = ∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2 := by
      rw [← hSumAdj (fun x => ‖f x‖ ^ 2) (hfCont.norm.pow 2) N]
      refine Finset.sum_congr rfl fun n _ => Real.sq_sqrt (intervalIntegral.integral_nonneg
        (by linarith [(hMidBounds n).2.2.2.2.1, hInvDmaxPos]) fun _ _ => sq_nonneg _)
    have hBsq : ∑ n ∈ s, (bF n) ^ 2 = ∑ n ∈ s, (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ => Real.sq_sqrt (mul_nonneg
        (by linarith [(hMidBounds n).2.2.2.2.1, hInvDmaxPos]) (sq_nonneg _))
    have hEsq : ∑ n ∈ s, (eF n) ^ 2 ≤ ((2 * b / Dmin) * ‖hMem.toLp g0‖) ^ 2 := by
      have h1 : ∑ n ∈ s, (eF n) ^ 2 = ∑ n ∈ s, ∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2 :=
        Finset.sum_congr rfl fun n _ => Real.sq_sqrt (intervalIntegral.integral_nonneg
          (by linarith [(hMidBounds n).2.2.2.2.1, hInvDmaxPos]) fun _ _ => sq_nonneg _)
      rw [h1]
      have hMidLe : mid (-(N : ℤ) - 1) ≤ mid (N : ℤ) := by
        have hMono : StrictMono mid := strictMono_int_of_lt_succ fun k => by
          have := (hMidBounds (k + 1)).2.2.2.2.1; rw [add_sub_cancel_right] at this; linarith
        exact (hMono.monotone (by omega))
      calc ∑ n ∈ s, ∫ x in (mid (n - 1))..(mid n), ‖f x - f (lam n)‖ ^ 2
          ≤ ∑ n ∈ s, (1 / (Real.pi * Dmin)) ^ 2 * ∫ x in (mid (n - 1))..(mid n), ‖f' x‖ ^ 2 :=
            Finset.sum_le_sum fun n _ => hWirtCell n
        _ = (1 / (Real.pi * Dmin)) ^ 2 * ∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f' x‖ ^ 2 := by
            rw [← Finset.mul_sum, hSumAdj (fun x => ‖f' x‖ ^ 2) (hf'Cont.norm.pow 2) N]
        _ ≤ (1 / (Real.pi * Dmin)) ^ 2 * ∫ x : ℝ, ‖f' x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [intervalIntegral.integral_of_le hMidLe]
            exact setIntegral_le_integral hIntF' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ ≤ (1 / (Real.pi * Dmin)) ^ 2 * ((2 * Real.pi * b) ^ 2 * ‖hMem.toLp g0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hBernstein (sq_nonneg _)
        _ = ((2 * b / Dmin) * ‖hMem.toLp g0‖) ^ 2 := by
            field_simp [ne_of_gt hDmin, ne_of_gt Real.pi_pos]
    have hEroot : Real.sqrt (∑ n ∈ s, (eF n) ^ 2) ≤ (2 * b / Dmin) * ‖hMem.toLp g0‖ := by
      calc Real.sqrt (∑ n ∈ s, (eF n) ^ 2)
          ≤ Real.sqrt (((2 * b / Dmin) * ‖hMem.toLp g0‖) ^ 2) := Real.sqrt_le_sqrt hEsq
        _ = (2 * b / Dmin) * ‖hMem.toLp g0‖ := Real.sqrt_sq (by positivity)
    have hAroot : Real.sqrt (∑ n ∈ s, (aF n) ^ 2) ≤ ‖hMem.toLp g0‖ := by
      rw [hAsq]
      have hMidLe : mid (-(N : ℤ) - 1) ≤ mid (N : ℤ) := by
        have hMono : StrictMono mid := strictMono_int_of_lt_succ fun k => by
          have := (hMidBounds (k + 1)).2.2.2.2.1; rw [add_sub_cancel_right] at this; linarith
        exact (hMono.monotone (by omega))
      have h1 : (∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2) ≤ ‖hMem.toLp g0‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hMidLe, ← hPlanchF]
        exact setIntegral_le_integral hIntF (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      calc Real.sqrt (∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2)
          ≤ Real.sqrt (‖hMem.toLp g0‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = ‖hMem.toLp g0‖ := Real.sqrt_sq (norm_nonneg _)
    have hM1 := hFinMink (s := s) (a := bF) (b_ := aF) (e := eF)
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      (fun n _ => (hCellMink n).1)
    have hM2 := hFinMink (s := s) (a := aF) (b_ := bF) (e := eF)
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      (fun n _ => (hCellMink n).2)
    rw [hBsq] at hM1 hM2; rw [hAsq] at hM2
    exact ⟨by linarith, by linarith⟩
  have hFinUpper : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 ≤ Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖hMem.toLp g0‖ ^ 2 := by
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine ⟨s.sup (fun n => n.natAbs), fun n hn => ?_⟩
      have hle : n.natAbs ≤ s.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k : ℤ => k.natAbs) hn
      rw [Finset.mem_Icc]; omega
    have h1 : (1 / Dmax) * (∑ n ∈ s, ‖f (lam n)‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ s, (1 / Dmax) * ‖f (lam n)‖ ^ 2
          ≤ ∑ n ∈ s, (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hMidBounds n).2.2.2.2.1 (sq_nonneg _)
        _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ =>
              mul_nonneg (by linarith [(hMidBounds n).2.2.2.2.1, hInvDmaxPos]) (sq_nonneg _)
    have h2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 ≤
        ((1 + 2 * b / Dmin) * ‖hMem.toLp g0‖) ^ 2 := by
      have h := (hFinStep N).1
      rw [Real.sqrt_le_left (by positivity)] at h; exact h
    simp_rw [hSampleEq]
    have h3 : (1 / Dmax) * (∑ n ∈ s, ‖f (lam n)‖ ^ 2) ≤ (1 + 2 * b / Dmin) ^ 2 * ‖hMem.toLp g0‖ ^ 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left h3 hDmax.le
    have hCancel : Dmax * ((1 / Dmax) * ∑ n ∈ s, ‖f (lam n)‖ ^ 2) = ∑ n ∈ s, ‖f (lam n)‖ ^ 2 := by
      field_simp [ne_of_gt hDmax]
    linarith
  have hSum : Summable (fun n : ℤ => ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hFinUpper
  have hUp : (∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) ≤
      Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖hMem.toLp g0‖ ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFinUpper
  have hMidTop : Tendsto (fun N : ℕ => mid (N : ℤ)) atTop atTop := by
    have hStep : ∀ k : ℕ, mid 0 + (k : ℝ) / Dmax ≤ mid (k : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        have hg := (hMidBounds ((j : ℤ) + 1)).2.2.2.2.1
        rw [add_sub_cancel_right] at hg
        push_cast; linarith [show ((j : ℝ) + 1) / Dmax = (j : ℝ) / Dmax + 1 / Dmax by ring]
    exact tendsto_atTop_mono hStep
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_div_const hDmax))
  have hMidBot : Tendsto (fun N : ℕ => mid (-(N : ℤ) - 1)) atTop atBot := by
    have hStep : ∀ k : ℕ, mid (-(k : ℤ) - 1) ≤ mid (-1) + -((k : ℝ) / Dmax) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        have hg := (hMidBounds (-(j : ℤ) - 1)).2.2.2.2.1
        have hEq : -((j + 1 : ℕ) : ℤ) - 1 = -(j : ℤ) - 1 - 1 := by push_cast; ring
        rw [hEq]
        push_cast; linarith [show ((j : ℝ) + 1) / Dmax = (j : ℝ) / Dmax + 1 / Dmax by ring]
    exact tendsto_atBot_mono hStep
      (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const hDmax)))
  have hLimF : Tendsto (fun N : ℕ => Real.sqrt (∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2))
      atTop (𝓝 ‖hMem.toLp g0‖) := by
    have h1 := (intervalIntegral_tendsto_integral hIntF hMidBot hMidTop).sqrt
    rwa [hPlanchF, Real.sqrt_sq (norm_nonneg _)] at h1
  have hLeLim : ∀ N : ℕ, Real.sqrt (∫ x in (mid (-(N : ℤ) - 1))..(mid (N : ℤ)), ‖f x‖ ^ 2) ≤
      Real.sqrt ((1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) +
      (2 * b / Dmin) * ‖hMem.toLp g0‖ := by
    intro N
    have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2 ≤
        (1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 := by
      calc ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (mid n - mid (n - 1)) * ‖f (lam n)‖ ^ 2
          ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 / Dmin) * ‖f (lam n)‖ ^ 2 :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hMidBounds n).2.2.2.2.2 (sq_nonneg _)
        _ = (1 / Dmin) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 := by
            rw [← Finset.mul_sum]; simp_rw [hSampleEq]
        _ ≤ (1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hSum.sum_le_tsum _ fun _ _ => sq_nonneg _) (by positivity)
    exact le_trans (hFinStep N).2 (add_le_add (Real.sqrt_le_sqrt h1) le_rfl)
  have hLimBound : ‖hMem.toLp g0‖ ≤
      Real.sqrt ((1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) +
      (2 * b / Dmin) * ‖hMem.toLp g0‖ :=
    le_of_tendsto hLimF (Filter.Eventually.of_forall hLeLim)
  have hSubPos : 0 < 1 - 2 * b / Dmin := by
    rw [sub_pos, div_lt_one hDmin]; linarith
  have hRootLo : (1 - 2 * b / Dmin) * ‖hMem.toLp g0‖ ≤
      Real.sqrt ((1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) := by linarith
  have hSqLo : ((1 - 2 * b / Dmin) * ‖hMem.toLp g0‖) ^ 2 ≤
      (1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 := by
    have hNN : 0 ≤ (1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
    have hSq := pow_le_pow_left₀ (by positivity) hRootLo 2
    rwa [Real.sq_sqrt hNN] at hSq
  have hLo : Dmin * (1 - 2 * b / Dmin) ^ 2 * ‖hMem.toLp g0‖ ^ 2 ≤
      ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hSqLo hDmin.le
    have hCancel : Dmin * ((1 / Dmin) * ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2) =
        ∑' n : ℤ, ‖sampleCoord J lam (hMem.toLp g0) n‖ ^ 2 := by field_simp [ne_of_gt hDmin]
    nlinarith
  exact ⟨hSum, hLo, hUp⟩

/-! ### Part 3: Lemma 2.3(3) — Real Hilbert Subspace `HermL2`, Adjoint `Aadj`, and Right Inverse `R` -/

/-- Negation preserves `volume.restrict (symBand a b)`. -/
lemma measurePreserving_neg_symBand (a b : ℝ) :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (symBand a b)) (volume.restrict (symBand a b)) := by
  have hPre : Neg.neg ⁻¹' (symBand a b) = symBand a b := by
    ext ξ; simp only [mem_preimage, symBand, mem_union, mem_Icc]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  have hMeas : MeasurableSet (symBand a b) := measurableSet_Icc.union measurableSet_Icc
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage hMeas
  rwa [hPre] at h1

lemma hermFlip_memLp (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    MemLp (fun ξ : ℝ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))) 2 (volume.restrict (symBand a b)) := by
  have hMP := measurePreserving_neg_symBand a b
  have hComp : MemLp ((g : ℝ → ℂ) ∘ (MeasurableEquiv.neg ℝ)) 2 (volume.restrict (symBand a b)) :=
    (Lp.memLp g).comp_measurePreserving hMP
  exact hComp.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hComp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => by simp)

/-- The Hermitian-conjugation involution `g ↦ (ξ ↦ conj (g (-ξ)))` on `Lp ℂ 2 (volume.restrict (symBand a b))`. -/
noncomputable def hermFlip (a b : ℝ) :
    Lp ℂ 2 (volume.restrict (symBand a b)) →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)) := by
  have hMP := measurePreserving_neg_symBand a b
  refine LinearMap.mkContinuous
    { toFun := fun g => (hermFlip_memLp a b g).toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)))
      map_add' := fun g₁ g₂ => by
        rw [Lp.ext_iff]
        filter_upwards [(hermFlip_memLp a b (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hermFlip_memLp a b g₁).toLp _) ((hermFlip_memLp a b g₂).toLp _),
          (hermFlip_memLp a b g₁).coeFn_toLp, (hermFlip_memLp a b g₂).coeFn_toLp,
          hMP.quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        have h5' : ((g₁ + g₂ : Lp ℂ 2 _) : ℝ → ℂ) (-ξ) = (g₁ : ℝ → ℂ) (-ξ) + (g₂ : ℝ → ℂ) (-ξ) := h5
        rw [h5', map_add]
      map_smul' := fun r g => by
        rw [Lp.ext_iff]
        filter_upwards [(hermFlip_memLp a b (r • g)).coeFn_toLp,
          Lp.coeFn_smul r ((hermFlip_memLp a b g).toLp _),
          (hermFlip_memLp a b g).coeFn_toLp,
          hMP.quasiMeasurePreserving.ae (Lp.coeFn_smul r g)] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        have h4' : ((r • g : Lp ℂ 2 _) : ℝ → ℂ) (-ξ) = r • (g : ℝ → ℂ) (-ξ) := h4
        rw [h4', Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal] }
    1 (fun g => by
      change ‖(hermFlip_memLp a b g).toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)))‖ ≤ 1 * ‖g‖
      rw [one_mul]
      have hSq : ‖(hermFlip_memLp a b g).toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)))‖ ^ 2 = ‖g‖ ^ 2 := by
        rw [memLp_toLp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
        simp_rw [Complex.norm_conj]
        exact hMP.integral_comp' (g := fun ξ => ‖(g : ℝ → ℂ) ξ‖ ^ 2)
      nlinarith [norm_nonneg ((hermFlip_memLp a b g).toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)))), norm_nonneg g])

lemma hermFlip_coeFn (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    (hermFlip a b g : ℝ → ℂ) =ᵐ[volume.restrict (symBand a b)]
      fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)) := by
  change ((hermFlip_memLp a b g).toLp (fun ξ => starRingEnd ℂ ((g : ℝ → ℂ) (-ξ))) : ℝ → ℂ)
    =ᵐ[volume.restrict (symBand a b)] _
  exact (hermFlip_memLp a b g).coeFn_toLp

lemma hermFlip_involutive (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    hermFlip a b (hermFlip a b g) = g := by
  have hMP := measurePreserving_neg_symBand a b
  rw [Lp.ext_iff]
  filter_upwards [hermFlip_coeFn a b (hermFlip a b g),
    hMP.quasiMeasurePreserving.ae (hermFlip_coeFn a b g)] with ξ h1 h2
  have h2' : (hermFlip a b g : ℝ → ℂ) (-ξ) = starRingEnd ℂ ((g : ℝ → ℂ) (-(-ξ))) := h2
  rw [h1, h2', neg_neg, starRingEnd_self_apply]

lemma mem_hermL2_iff_hermFlip_eq (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    g ∈ HermL2 (symBand a b) ↔ hermFlip a b g = g := by
  have hMP := measurePreserving_neg_symBand a b
  rw [Lp.ext_iff]
  constructor
  · intro hg
    filter_upwards [hermFlip_coeFn a b g, hg] with ξ h1 h2
    rw [h1, h2, starRingEnd_self_apply]
  · intro hEq
    filter_upwards [hermFlip_coeFn a b g, hEq] with ξ h1 h2
    have h3 : starRingEnd ℂ ((g : ℝ → ℂ) (-ξ)) = (g : ℝ → ℂ) ξ := h1.symm.trans h2
    have := congrArg (starRingEnd ℂ) h3
    rwa [starRingEnd_self_apply] at this

/-- `HermL2 (symBand a b)` as a closed `ℝ`-submodule of `Lp ℂ 2 (volume.restrict (symBand a b))`. -/
noncomputable def hermL2Submodule (a b : ℝ) :
    Submodule ℝ (Lp ℂ 2 (volume.restrict (symBand a b))) :=
  LinearMap.ker (hermFlip a b - ContinuousLinearMap.id ℝ _).toLinearMap

lemma mem_hermL2Submodule_iff (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (symBand a b))) :
    g ∈ hermL2Submodule a b ↔ g ∈ HermL2 (symBand a b) := by
  rw [mem_hermL2_iff_hermFlip_eq, hermL2Submodule, LinearMap.mem_ker]
  simp [sub_eq_zero]

lemma isClosed_hermL2Submodule (a b : ℝ) : IsClosed (hermL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (symBand a b)))) := by
  have hEq : (hermL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (symBand a b)))) =
      {g | hermFlip a b g = g} := by
    ext g; rw [SetLike.mem_coe, mem_hermL2Submodule_iff, mem_hermL2_iff_hermFlip_eq]; rfl
  rw [hEq]
  exact isClosed_eq (hermFlip a b).continuous continuous_id

/-- For `h ∈ HermL2 (symBand a b)`, `sampleCoord (symBand a b) lam h n` is purely real. -/
lemma sampleCoord_im_eq_zero_of_herm {a b : ℝ} (lam : ℤ → ℝ)
    {h : Lp ℂ 2 (volume.restrict (symBand a b))} (hh : h ∈ HermL2 (symBand a b)) (n : ℤ) :
    (sampleCoord (symBand a b) lam h n).im = 0 := by
  have hMP := measurePreserving_neg_symBand a b
  have hConj : starRingEnd ℂ (sampleCoord (symBand a b) lam h n) = sampleCoord (symBand a b) lam h n := by
    unfold sampleCoord
    rw [← integral_conj]
    have hNeg := (hMP.integral_comp' (g := fun ξ =>
      (h : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ)))).symm
    rw [hNeg]
    refine integral_congr_ae ?_
    filter_upwards [hh] with ξ hξ
    change starRingEnd ℂ ((h : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * (ξ : ℂ))) =
      (h : ℝ → ℂ) (-ξ) * Complex.exp (2 * Real.pi * Complex.I * (lam n : ℂ) * ((-ξ : ℝ) : ℂ))
    rw [map_mul, ← hξ, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  have := congrArg Complex.im hConj
  simp only [Complex.conj_im] at this
  linarith

/-- For `f, h ∈ HermL2 (symBand a b)`, `∫_J f ξ * conj (h ξ)` is purely real and equals
`(inner ℂ f h).re`. -/
lemma integral_mul_conj_eq_re_inner_of_herm {a b : ℝ}
    {f h : Lp ℂ 2 (volume.restrict (symBand a b))}
    (hf : f ∈ HermL2 (symBand a b)) (hh : h ∈ HermL2 (symBand a b)) :
    (∫ ξ in symBand a b, (f : ℝ → ℂ) ξ * starRingEnd ℂ ((h : ℝ → ℂ) ξ)) =
      (((inner ℂ f h).re : ℝ) : ℂ) := by
  have hMP := measurePreserving_neg_symBand a b
  have hEqInn : (∫ ξ in symBand a b, (f : ℝ → ℂ) ξ * starRingEnd ℂ ((h : ℝ → ℂ) ξ)) =
      starRingEnd ℂ (inner ℂ f h) := by
    rw [MeasureTheory.L2.inner_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [RCLike.inner_apply, map_mul, starRingEnd_self_apply, mul_comm]
  have hReal : (inner ℂ f h).im = 0 := by
    have hConj : starRingEnd ℂ (inner ℂ f h) = inner ℂ f h := by
      rw [← hEqInn, MeasureTheory.L2.inner_def]
      have hNeg := (hMP.integral_comp' (g := fun ξ => inner ℂ ((f : ℝ → ℂ) ξ) ((h : ℝ → ℂ) ξ))).symm
      rw [hNeg]
      refine integral_congr_ae ?_
      filter_upwards [hf, hh] with ξ hξf hξh
      change (f : ℝ → ℂ) ξ * starRingEnd ℂ ((h : ℝ → ℂ) ξ) = inner ℂ ((f : ℝ → ℂ) (-ξ)) ((h : ℝ → ℂ) (-ξ))
      rw [RCLike.inner_apply, hξf, hξh, starRingEnd_self_apply, mul_comm]
    have := congrArg Complex.im hConj
    simp only [Complex.conj_im] at this
    linarith
  rw [hEqInn]
  apply Complex.ext
  · rw [Complex.conj_re, Complex.ofReal_re]
  · rw [Complex.conj_im, Complex.ofReal_im, hReal, neg_zero]

/-- Polarization norm bound for a symmetric operator on a real inner product space:
if `∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫` and `∀ x, |⟪T x, x⟫| ≤ c * ‖x‖²` (`0 ≤ c`), then `‖T‖ ≤ c`. -/
lemma opNorm_le_of_symmetric_quad_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hSym : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y))
    (hQuad : ∀ x : E, |inner ℝ (T x) x| ≤ c * ‖x‖ ^ 2) :
    ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound T hc fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hc (norm_nonneg x)
  have hTxPos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  have hxPos : 0 < ‖x‖ := by
    by_contra h0; push Not at h0
    have : x = 0 := norm_le_zero_iff.mp h0
    exact hTx (by simp [this])
  -- Polarization: 4 ⟪T x, y⟫ = ⟪T(x+y), x+y⟫ - ⟪T(x-y), x-y⟫ with y = (‖x‖ / ‖T x‖) • T x
  set y : E := (‖x‖ / ‖T x‖) • T x
  have hyNorm : ‖y‖ = ‖x‖ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hxPos hTxPos), div_mul_cancel₀ _ hTxPos.ne']
  have hPol : 4 * inner ℝ (T x) y = inner ℝ (T (x + y)) (x + y) - inner ℝ (T (x - y)) (x - y) := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, hSym y x, real_inner_comm y (T x)]
    ring
  have hPar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have := parallelogram_law_with_norm ℝ x y
    linarith
  have hBnd : 4 * inner ℝ (T x) y ≤ 4 * c * ‖x‖ ^ 2 := by
    have h1 := (abs_le.mp (hQuad (x + y))).2
    have h2 := (abs_le.mp (hQuad (x - y))).1
    rw [hPol]
    have : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by rw [hPar, hyNorm]; ring
    nlinarith
  have hLHS : inner ℝ (T x) y = ‖x‖ * ‖T x‖ := by
    dsimp only [y]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hTxPos.ne']
  rw [hLHS] at hBnd
  nlinarith

/-- Reusable Neumann-series right inverse for any frame operator `A : E →L[ℝ] F` between real
Hilbert spaces satisfying `Afr ‖x‖² ≤ ‖A x‖² ≤ Bfr ‖x‖²` (`0 < Afr ≤ Bfr`). -/
lemma neumann_right_inverse_of_frame {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) {Afr Bfr : ℝ} (hAfr : 0 < Afr) (hAB : Afr ≤ Bfr)
    (hFrame : ∀ x : E, Afr * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ Bfr * ‖x‖ ^ 2) :
    ∃ B : E →L[ℝ] F,
      (∀ y : E, ContinuousLinearMap.adjoint A (B y) = y) ∧
      (∀ y : E, ‖B y‖ ≤ (1 / Real.sqrt Afr) * ‖y‖) := by
  have hBfr : 0 < Bfr := lt_of_lt_of_le hAfr hAB
  let Astar : F →L[ℝ] E := ContinuousLinearMap.adjoint A
  let S : E →L[ℝ] E := Astar.comp A
  let T₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / Bfr) • S
  have hSSym : ∀ x y : E, inner ℝ (S x) y = inner ℝ x (S y) := fun x y => by
    change inner ℝ (Astar (A x)) y = inner ℝ x (Astar (A y))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hSQuad : ∀ x : E, Afr * ‖x‖ ^ 2 ≤ inner ℝ (S x) x ∧ inner ℝ (S x) x ≤ Bfr * ‖x‖ ^ 2 := fun x => by
    have hEq : inner ℝ (S x) x = ‖A x‖ ^ 2 := by
      change inner ℝ (Astar (A x)) x = ‖A x‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [hEq]; exact hFrame x
  have hT₀Norm : ‖T₀‖ ≤ 1 - Afr / Bfr := by
    have hqPos : 0 ≤ 1 - Afr / Bfr := sub_nonneg.mpr ((div_le_one hBfr).mpr hAB)
    refine opNorm_le_of_symmetric_quad_bound T₀ hqPos ?_ ?_
    · intro x y
      simp only [T₀, FunLike.coe_sub, ContinuousLinearMap.id_apply,
        FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [hSSym x y]
    · intro x
      simp only [T₀, FunLike.coe_sub, ContinuousLinearMap.id_apply,
        FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hS := hSQuad x
      have hNonneg : 0 ≤ ‖x‖ ^ 2 - 1 / Bfr * inner ℝ (S x) x := by
        have := mul_le_mul_of_nonneg_left hS.2 (by positivity : 0 ≤ 1 / Bfr)
        have hEq : 1 / Bfr * (Bfr * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp [ne_of_gt hBfr]
        linarith
      rw [abs_of_nonneg hNonneg]
      have := mul_le_mul_of_nonneg_left hS.1 (by positivity : 0 ≤ 1 / Bfr)
      have hAlg : (1 - Afr / Bfr) * ‖x‖ ^ 2 = ‖x‖ ^ 2 - 1 / Bfr * (Afr * ‖x‖ ^ 2) := by
        field_simp [ne_of_gt hBfr]
      linarith
  set q : ℝ := 1 - Afr / Bfr
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hBfr).mpr hAB)
  have hq1 : q < 1 := by dsimp only [q]; linarith [div_pos hAfr hBfr]
  have hPowNorm : ∀ k : ℕ, ‖T₀ ^ k‖ ≤ q ^ k := fun k => by
    cases k with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ j =>
      calc ‖T₀ ^ (j + 1)‖ ≤ ‖T₀‖ ^ (j + 1) := norm_pow_le' T₀ (Nat.succ_pos j)
        _ ≤ q ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) hT₀Norm (j + 1)
  have hPowSum : Summable (fun k : ℕ => T₀ ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hq0 hq1) hPowNorm
  let Sinv : E →L[ℝ] E := (1 / Bfr) • (∑' k : ℕ, T₀ ^ k)
  have hSCompSinv : S.comp Sinv = ContinuousLinearMap.id ℝ E := by
    have hIdSub : (1 / Bfr) • S = ContinuousLinearMap.id ℝ E - T₀ := by
      dsimp only [T₀]; abel
    have hTele : ∀ N : ℕ, (1 - T₀) * (∑ k ∈ Finset.range N, T₀ ^ k) = 1 - T₀ ^ N := fun N => by
      induction N with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        abel
    have hLimL : Tendsto (fun N : ℕ => (1 - T₀) * (∑ k ∈ Finset.range N, T₀ ^ k))
        atTop (𝓝 ((1 - T₀) * (∑' k : ℕ, T₀ ^ k))) :=
      tendsto_const_nhds.mul hPowSum.hasSum.tendsto_sum_nat
    have hPowZero : Tendsto (fun N : ℕ => T₀ ^ N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) hPowNorm
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    have hLimR : Tendsto (fun N : ℕ => (1 : E →L[ℝ] E) - T₀ ^ N) atTop (𝓝 1) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : E →L[ℝ] E))).sub hPowZero
    have hProd : (1 - T₀) * (∑' k : ℕ, T₀ ^ k) = 1 :=
      tendsto_nhds_unique hLimL (hLimR.congr fun N => (hTele N).symm)
    change S * ((1 / Bfr) • ∑' k : ℕ, T₀ ^ k) = 1
    rw [mul_smul_comm, ← smul_mul_assoc]
    have hEq1 : (1 / Bfr) • S = 1 - T₀ := hIdSub
    rw [hEq1, hProd]
  let B : E →L[ℝ] F := A.comp Sinv
  refine ⟨B, fun y => by change (S.comp Sinv) y = y; rw [hSCompSinv]; rfl, fun y => ?_⟩
  set x : E := Sinv y
  have hSx : S x = y := by change (S.comp Sinv) y = y; rw [hSCompSinv]; rfl
  have hInnerEq : ‖B y‖ ^ 2 = inner ℝ y x := by
    change ‖A x‖ ^ 2 = inner ℝ y x
    rw [← hSx, ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hCS : inner ℝ y x ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have hAfrX : Afr * ‖x‖ ^ 2 ≤ ‖B y‖ ^ 2 := by
    have h1 := (hSQuad x).1; rwa [hSx, ← hInnerEq] at h1
  have hXle : ‖x‖ ≤ (1 / Afr) * ‖y‖ := by
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0]; positivity
    have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have h2 : Afr * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := le_trans hAfrX (hInnerEq ▸ hCS)
    have h3 : Afr * ‖x‖ ≤ ‖y‖ := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀ hAfr]; linarith
  have hSq : ‖B y‖ ^ 2 ≤ ((1 / Real.sqrt Afr) * ‖y‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hAfr.le, ← one_div]
    calc ‖B y‖ ^ 2 = inner ℝ y x := hInnerEq
      _ ≤ ‖y‖ * ‖x‖ := hCS
      _ ≤ ‖y‖ * ((1 / Afr) * ‖y‖) := mul_le_mul_of_nonneg_left hXle (norm_nonneg y)
      _ = 1 / Afr * ‖y‖ ^ 2 := by ring
  nlinarith [norm_nonneg (B y), mul_nonneg (by positivity : 0 ≤ 1 / Real.sqrt Afr) (norm_nonneg y)]

/-- **Lemma 2.3(3):** Bounded adjoint `Aadj` and uniform `ℝ`-linear right inverse `R`. -/
theorem lem_2_3_part3
    (a b Afr Bfr : ℝ) (lam : ℤ → ℝ)
    (ha : 0 < a) (_hab : a < b) (hAfr : 0 < Afr) (hAB : Afr ≤ Bfr)
    (hFrame : ∀ g : Lp ℂ 2 (volume.restrict (symBand a b)), g ∈ HermL2 (symBand a b) →
      Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
      Afr * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
      (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ≤ Bfr * ‖g‖ ^ 2) :
    ∃ (Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)))
      (R : Lp ℂ 2 (volume.restrict (symBand a b)) →L[ℝ] Ell2Z),
      (∀ α : Ell2Z, Aadj α ∈ HermL2 (symBand a b)) ∧
      (∀ α : Ell2Z, ‖Aadj α‖ ≤ Real.sqrt Bfr * ‖α‖) ∧
      (∀ (α : Ell2Z) (h : Lp ℂ 2 (volume.restrict (symBand a b))),
        h ∈ HermL2 (symBand a b) →
        (∫ ξ in symBand a b, (Aadj α : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
          ∑' n : ℤ, (α n : ℂ) * starRingEnd ℂ (sampleCoord (symBand a b) lam h n)) ∧
      (∀ h : Lp ℂ 2 (volume.restrict (symBand a b)), h ∈ HermL2 (symBand a b) →
        (∀ᵐ (ξ : ℝ) ∂(volume.restrict (symBand a b)),
          (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj (R h) : ℝ → ℂ) ξ = h ξ) ∧
        ‖R h‖ ≤ (1 / (2 * Real.pi * a * Real.sqrt Afr)) * ‖h‖) := by
  have hBfr : 0 < Bfr := lt_of_lt_of_le hAfr hAB
  let J := symBand a b
  have hMeasJ : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have hFinJ : volume J < ⊤ := (isCompact_Icc.union isCompact_Icc).measure_lt_top
  -- Equip H = hermL2Submodule a b with real inner product ⟪x, y⟫_ℝ = (⟪x.1, y.1⟫_ℂ).re directly
  let H := hermL2Submodule a b
  have : CompleteSpace H := (isClosed_hermL2Submodule a b).completeSpace_coe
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
  have hNormReal : ∀ z : ℂ, z.im = 0 → ‖z‖ = |z.re| := fun z hz => by
    have hEq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    conv_lhs => rw [hEq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  -- Sampling operator A : H →L[ℝ] Ell2Z
  have hMemEll2 : ∀ g : H, Memℓp (fun n : ℤ => (sampleCoord J lam (g : Lp ℂ 2 (volume.restrict J)) n).re) 2 := by
    intro g
    have hgH : (g : Lp ℂ 2 (volume.restrict J)) ∈ HermL2 J := (mem_hermL2Submodule_iff a b _).mp g.2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
    have hEq : (fun n : ℤ => |(sampleCoord J lam (g : Lp ℂ 2 (volume.restrict J)) n).re| ^ 2) =
        fun n : ℤ => ‖sampleCoord J lam (g : Lp ℂ 2 (volume.restrict J)) n‖ ^ 2 := by
      ext n
      rw [hNormReal _ (sampleCoord_im_eq_zero_of_herm lam hgH n)]
    rw [hEq]
    exact (hFrame g.1 hgH).1
  have hSampleAdd : ∀ (g₁ g₂ : Lp ℂ 2 (volume.restrict J)) (n : ℤ),
      sampleCoord J lam ((g₁ + g₂ : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n =
        sampleCoord J lam g₁ n + sampleCoord J lam g₂ n := by
    intro g₁ g₂ n
    have h1 := sampleCoord_sub hFinJ lam (g₁ + g₂) g₂ n
    rw [add_sub_cancel_right] at h1; linear_combination -h1
  have hSampleSmul : ∀ (r : ℝ) (g : Lp ℂ 2 (volume.restrict J)) (n : ℤ),
      sampleCoord J lam ((r • g : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n =
        (r : ℂ) * sampleCoord J lam g n := by
    intro r g n
    unfold sampleCoord
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r g] with ξ hξ
    rw [hξ, Pi.smul_apply, Complex.real_smul, mul_assoc]
  let A : H →L[ℝ] Ell2Z :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩
        map_add' := fun g₁ g₂ => by
          ext n
          show (sampleCoord J lam ((g₁.1 + g₂.1 : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n).re =
            (sampleCoord J lam g₁.1 n).re + (sampleCoord J lam g₂.1 n).re
          rw [hSampleAdd, Complex.add_re]
        map_smul' := fun r g => by
          ext n
          show (sampleCoord J lam ((r • g.1 : Lp ℂ 2 (volume.restrict J)) : ℝ → ℂ) n).re =
            r * (sampleCoord J lam g.1 n).re
          rw [hSampleSmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
      (Real.sqrt Bfr)
      (fun g => by
        change ‖(⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩ : Ell2Z)‖ ≤ Real.sqrt Bfr * ‖g‖
        have hgH : g.1 ∈ HermL2 J := (mem_hermL2Submodule_iff a b _).mp g.2
        have hNormSq : ‖(⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩ : Ell2Z)‖ ^ 2 =
            ∑' n : ℤ, ‖sampleCoord J lam g.1 n‖ ^ 2 := by
          have hHas := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal)
            (⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩ : Ell2Z)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hHas
          rw [← hHas.tsum_eq]
          congr 1; ext n
          rw [hNormReal _ (sampleCoord_im_eq_zero_of_herm lam hgH n)]
        have hSqLe : ‖(⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩ : Ell2Z)‖ ^ 2 ≤
            (Real.sqrt Bfr * ‖g‖) ^ 2 := by
          rw [hNormSq, mul_pow, Real.sq_sqrt hBfr.le]
          exact (hFrame g.1 hgH).2.2
        nlinarith [norm_nonneg (⟨fun n => (sampleCoord J lam g.1 n).re, hMemEll2 g⟩ : Ell2Z),
          mul_nonneg (Real.sqrt_nonneg Bfr) (norm_nonneg g)])
  have hANormSq : ∀ g : H, ‖A g‖ ^ 2 = ∑' n : ℤ, ‖sampleCoord J lam g.1 n‖ ^ 2 := by
    intro g
    have hgH : g.1 ∈ HermL2 J := (mem_hermL2Submodule_iff a b _).mp g.2
    have hHas := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (A g)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] at hHas
    rw [← hHas.tsum_eq]
    congr 1; ext n
    rw [hNormReal _ (sampleCoord_im_eq_zero_of_herm lam hgH n)]; rfl
  have hANormLe : ‖A‖ ≤ Real.sqrt Bfr :=
    ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg Bfr) fun g => by
      have hgH : g.1 ∈ HermL2 J := (mem_hermL2Submodule_iff a b _).mp g.2
      have hSq : ‖A g‖ ^ 2 ≤ (Real.sqrt Bfr * ‖g‖) ^ 2 := by
        rw [hANormSq, mul_pow, Real.sq_sqrt hBfr.le]; exact (hFrame g.1 hgH).2.2
      nlinarith [norm_nonneg (A g), mul_nonneg (Real.sqrt_nonneg Bfr) (norm_nonneg g)]
  -- Adjoint A† : Ell2Z →L[ℝ] H and lifted Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict J)
  let Astar : Ell2Z →L[ℝ] H := ContinuousLinearMap.adjoint A
  let Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict J) := H.subtypeL.comp Astar
  have hAadjMem : ∀ α : Ell2Z, Aadj α ∈ HermL2 J := fun α =>
    (mem_hermL2Submodule_iff a b _).mp (Astar α).2
  have hAadjNorm : ∀ α : Ell2Z, ‖Aadj α‖ ≤ Real.sqrt Bfr * ‖α‖ := fun α => by
    have h1 : ‖Aadj α‖ = ‖Astar α‖ := rfl
    rw [h1]
    calc ‖Astar α‖ ≤ ‖Astar‖ * ‖α‖ := Astar.le_opNorm α
      _ = ‖A‖ * ‖α‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ Real.sqrt Bfr * ‖α‖ := mul_le_mul_of_nonneg_right hANormLe (norm_nonneg α)
  have hAadjInner : ∀ (α : Ell2Z) (h : Lp ℂ 2 (volume.restrict J)), h ∈ HermL2 J →
      (∫ ξ in J, (Aadj α : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
        ∑' n : ℤ, (α n : ℂ) * starRingEnd ℂ (sampleCoord J lam h n) := by
    intro α h hh
    let hSub : H := ⟨h, (mem_hermL2Submodule_iff a b h).mpr hh⟩
    rw [integral_mul_conj_eq_re_inner_of_herm (hAadjMem α) hh]
    have hReEq : (inner ℂ (Aadj α) h).re = inner ℝ (Astar α) hSub := rfl
    rw [hReEq, ContinuousLinearMap.adjoint_inner_left A hSub α, lp.inner_eq_tsum]
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    have hIm : (sampleCoord J lam h n).im = 0 := sampleCoord_im_eq_zero_of_herm lam hh n
    have hConjEq : starRingEnd ℂ (sampleCoord J lam h n) = ((sampleCoord J lam h n).re : ℂ) := by
      apply Complex.ext
      · rw [Complex.conj_re, Complex.ofReal_re]
      · rw [Complex.conj_im, Complex.ofReal_im, hIm, neg_zero]
    rw [hConjEq]
    have hInn : inner ℝ (α n) ((A hSub) n) = α n * (sampleCoord J lam h n).re := by
      change (sampleCoord J lam h n).re * α n = _; ring
    rw [hInn]; push_cast; ring
  -- Neumann right inverse B : H →L[ℝ] Ell2Z via neumann_right_inverse_of_frame
  obtain ⟨B, hAstarB, hBNorm⟩ := neumann_right_inverse_of_frame A hAfr hAB (fun x => by
    rw [hANormSq]
    exact (hFrame x.1 ((mem_hermL2Submodule_iff a b _).mp x.2)).2)
  -- Multiplier D₀(h)(ξ) = (-2πi ξ)⁻¹ * h(ξ) on H
  let mFun : ℝ → ℂ := fun ξ => (-2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹
  have hmBound : ∀ ξ ∈ J, ‖mFun ξ‖ ≤ 1 / (2 * Real.pi * a) := by
    intro ξ hξ
    have haξ : a ≤ |ξ| := by
      rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    dsimp only [mFun]
    rw [norm_inv, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left haξ (by positivity))
  have hmMem : ∀ g : H, MemLp (fun ξ : ℝ => mFun ξ * (g.1 : ℝ → ℂ) ξ) 2 (volume.restrict J) := by
    intro g
    have hmMeas : AEStronglyMeasurable mFun (volume.restrict J) := by
      have hC : ContinuousOn mFun J :=
        ContinuousOn.inv₀ (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun ξ hξ => by
          have hξne : ξ ≠ 0 := by rcases hξ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
            (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hξne)
      exact hC.aestronglyMeasurable hMeasJ
    exact ((Lp.memLp g.1).norm.const_mul (1 / (2 * Real.pi * a))).mono'
      (hmMeas.mul (Lp.aestronglyMeasurable g.1))
      ((ae_restrict_iff' hMeasJ).mpr (Filter.Eventually.of_forall fun ξ hξ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmBound ξ hξ) (norm_nonneg _)))
  have hmHerm : ∀ g : H, (hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ) ∈ H := by
    intro g
    rw [mem_hermL2Submodule_iff]
    change ∀ᵐ ξ ∂(volume.restrict J),
      ((hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ) : ℝ → ℂ) (-ξ) =
        starRingEnd ℂ (((hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ) : ℝ → ℂ) ξ)
    have hgH : g.1 ∈ HermL2 J := (mem_hermL2Submodule_iff a b _).mp g.2
    have hMP := measurePreserving_neg_symBand a b
    filter_upwards [(hmMem g).coeFn_toLp, hMP.quasiMeasurePreserving.ae (hmMem g).coeFn_toLp, hgH] with ξ h1 h2 h3
    have h2' : ((hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ) : ℝ → ℂ) (-ξ) =
        mFun (-ξ) * (g.1 : ℝ → ℂ) (-ξ) := h2
    rw [h1, h2', h3, map_mul]
    congr 1
    dsimp only [mFun]
    rw [map_inv₀]; congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  let D₀ : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨(hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ), hmHerm g⟩
        map_add' := fun g₁ g₂ => by
          apply Subtype.ext; rw [Lp.ext_iff]
          filter_upwards [(hmMem (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add ((hmMem g₁).toLp _) ((hmMem g₂).toLp _),
            (hmMem g₁).coeFn_toLp, (hmMem g₂).coeFn_toLp, Lp.coeFn_add g₁.1 g₂.1] with ξ h1 h2 h3 h4 h5
          change ((hmMem (g₁ + g₂)).toLp _ : ℝ → ℂ) ξ = (((hmMem g₁).toLp _ + (hmMem g₂).toLp _ : Lp ℂ 2 _) : ℝ → ℂ) ξ
          rw [h1, h2, Pi.add_apply, h3, h4]
          change mFun ξ * ((g₁.1 + g₂.1 : Lp ℂ 2 _) : ℝ → ℂ) ξ = _
          rw [h5, Pi.add_apply, mul_add]
        map_smul' := fun r g => by
          apply Subtype.ext; rw [Lp.ext_iff]
          filter_upwards [(hmMem (r • g)).coeFn_toLp, Lp.coeFn_smul r ((hmMem g).toLp _),
            (hmMem g).coeFn_toLp, Lp.coeFn_smul r g.1] with ξ h1 h2 h3 h4
          change ((hmMem (r • g)).toLp _ : ℝ → ℂ) ξ = ((r • (hmMem g).toLp _ : Lp ℂ 2 _) : ℝ → ℂ) ξ
          rw [h1, h2, Pi.smul_apply, h3]
          change mFun ξ * ((r • g.1 : Lp ℂ 2 _) : ℝ → ℂ) ξ = _
          rw [h4, Pi.smul_apply, Complex.real_smul, Complex.real_smul]; ring }
      (1 / (2 * Real.pi * a))
      (fun g => by
        have hSq : ‖(hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ)‖ ^ 2 ≤
            (1 / (2 * Real.pi * a) * ‖g‖) ^ 2 := by
          rw [memLp_toLp_norm_sq_eq_integral, mul_pow]
          have hNormEq : ‖g‖ ^ 2 = ∫ ξ in J, ‖(g.1 : ℝ → ℂ) ξ‖ ^ 2 := lp_norm_sq_eq_integral g.1
          rw [hNormEq, ← integral_const_mul]
          have hIntL : Integrable (fun ξ => ‖mFun ξ * (g.1 : ℝ → ℂ) ξ‖ ^ 2) (volume.restrict J) :=
            ((hmMem g).integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Filter.Eventually.of_forall fun _ => by simp)
          have hIntR : Integrable (fun ξ => (1 / (2 * Real.pi * a)) ^ 2 * ‖(g.1 : ℝ → ℂ) ξ‖ ^ 2) (volume.restrict J) :=
            (((Lp.memLp g.1).integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Filter.Eventually.of_forall fun _ => by simp)).const_mul _
          refine integral_mono_ae hIntL hIntR ((ae_restrict_iff' hMeasJ).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_))
          dsimp only
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmBound ξ hξ) 2) (sq_nonneg _)
        change ‖(hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ)‖ ≤ 1 / (2 * Real.pi * a) * ‖g‖
        nlinarith [norm_nonneg ((hmMem g).toLp (fun ξ => mFun ξ * (g.1 : ℝ → ℂ) ξ)),
          mul_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi * a)) (norm_nonneg g)])
  let P_raw : Lp ℂ 2 (volume.restrict J) →L[ℝ] Lp ℂ 2 (volume.restrict J) :=
    ((1 : ℝ) / 2) • (ContinuousLinearMap.id ℝ _ + hermFlip a b)
  have hPRange : ∀ h : Lp ℂ 2 (volume.restrict J), P_raw h ∈ H := fun h => by
    rw [mem_hermL2Submodule_iff, mem_hermL2_iff_hermFlip_eq]
    have hPev : P_raw h = ((1 : ℝ) / 2) • (h + hermFlip a b h) := rfl
    rw [hPev, map_smul, map_add, hermFlip_involutive, add_comm]
  let P : Lp ℂ 2 (volume.restrict J) →L[ℝ] H := P_raw.codRestrict H hPRange
  have hPId : ∀ (h : Lp ℂ 2 (volume.restrict J)) (hh : h ∈ HermL2 J),
      (P h : Lp ℂ 2 (volume.restrict J)) = h := fun h hh => by
    change ((1 : ℝ) / 2) • (h + hermFlip a b h) = h
    have hf := (mem_hermL2_iff_hermFlip_eq a b h).mp hh
    rw [hf, ← two_smul ℝ h, smul_smul]; norm_num
  let R : Lp ℂ 2 (volume.restrict J) →L[ℝ] Ell2Z := (B.comp D₀).comp P
  refine ⟨Aadj, R, hAadjMem, hAadjNorm, hAadjInner, fun h hh => ?_⟩
  have hPhEq : P h = ⟨h, (mem_hermL2Submodule_iff a b h).mpr hh⟩ := Subtype.ext (hPId h hh)
  constructor
  · have hAadjR : Aadj (R h) = (D₀ (P h)).1 := by
      change (Astar (B (D₀ (P h)))).1 = (D₀ (P h)).1
      rw [hAstarB]
    rw [hAadjR, hPhEq]
    filter_upwards [(hmMem ⟨h, (mem_hermL2Submodule_iff a b h).mpr hh⟩).coeFn_toLp,
      ae_restrict_mem hMeasJ] with ξ hξ hξJ
    change (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ((hmMem ⟨h, (mem_hermL2Submodule_iff a b h).mpr hh⟩).toLp _ : ℝ → ℂ) ξ = (h : ℝ → ℂ) ξ
    rw [hξ]
    dsimp only [mFun]
    have hξne : ξ ≠ 0 := by rcases hξJ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hDenNe : (-2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hξne)
    rw [← mul_assoc, mul_inv_cancel₀ hDenNe, one_mul]
  · calc ‖R h‖ = ‖B (D₀ (P h))‖ := rfl
      _ ≤ (1 / Real.sqrt Afr) * ‖D₀ (P h)‖ := hBNorm _
      _ ≤ (1 / Real.sqrt Afr) * ((1 / (2 * Real.pi * a)) * ‖P h‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (D₀.le_opNorm (P h))
            (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))
      _ = (1 / (2 * Real.pi * a * Real.sqrt Afr)) * ‖h‖ := by
          have hNormP : ‖P h‖ = ‖h‖ := by rw [hPhEq]; rfl
          rw [hNormP]; ring

/-! ### Combined Lemma 2.3 Proof Matching `KLLevelZero.lem_2_3_frame` -/

/-- **Lemma 2.3 (100% Unconditional Proof):** Unified proof of Parts (1), (2), and (3). -/
theorem lem_2_3_frame_proof :
    (∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
      0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → InHalfWindow m Dmin Dmax a b →
      ∃ Kfr : ℝ, 0 ≤ Kfr ∧
        ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀)
          (g : Lp ℂ 2 (volume.restrict (symBand a b))),
          g ∈ HermL2 (symBand a b) →
          Summable (fun n : ℤ => ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
          (Dmin - Kfr / C₀) * ‖g‖ ^ 2 ≤
            (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ∧
          (∑' n : ℤ, ‖sampleCoord (symBand a b) (fun k => φ.φ k) g n‖ ^ 2) ≤
            (Dmax + Kfr / C₀) * ‖g‖ ^ 2) ∧
    (∀ (Dmin Dmax b : ℝ) (lam : ℤ → ℝ),
      0 < Dmin → Dmin ≤ Dmax → 0 < b → b < Dmin / 2 →
      (∀ n : ℤ, 1 / Dmax ≤ lam (n + 1) - lam n ∧ lam (n + 1) - lam n ≤ 1 / Dmin) →
      ∀ (g : Lp ℂ 2 (volume.restrict (Set.Icc (-b) b))),
        g ∈ HermL2 (Set.Icc (-b) b) →
        Summable (fun n : ℤ => ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ∧
        Dmin * (1 - 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2 ≤
          (∑' n : ℤ, ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ∧
        (∑' n : ℤ, ‖sampleCoord (Set.Icc (-b) b) lam g n‖ ^ 2) ≤
          Dmax * (1 + 2 * b / Dmin) ^ 2 * ‖g‖ ^ 2) ∧
    (∀ (a b Afr Bfr : ℝ) (lam : ℤ → ℝ),
      0 < a → a < b → 0 < Afr → Afr ≤ Bfr →
      (∀ g : Lp ℂ 2 (volume.restrict (symBand a b)), g ∈ HermL2 (symBand a b) →
        Summable (fun n : ℤ => ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
        Afr * ‖g‖ ^ 2 ≤ (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ∧
        (∑' n : ℤ, ‖sampleCoord (symBand a b) lam g n‖ ^ 2) ≤ Bfr * ‖g‖ ^ 2) →
      ∃ (Aadj : Ell2Z →L[ℝ] Lp ℂ 2 (volume.restrict (symBand a b)))
        (R : Lp ℂ 2 (volume.restrict (symBand a b)) →L[ℝ] Ell2Z),
        (∀ α : Ell2Z, Aadj α ∈ HermL2 (symBand a b)) ∧
        (∀ α : Ell2Z, ‖Aadj α‖ ≤ Real.sqrt Bfr * ‖α‖) ∧
        (∀ (α : Ell2Z) (h : Lp ℂ 2 (volume.restrict (symBand a b))),
          h ∈ HermL2 (symBand a b) →
          (∫ ξ in symBand a b, (Aadj α : ℝ → ℂ) ξ * starRingEnd ℂ (h ξ)) =
            ∑' n : ℤ, (α n : ℂ) * starRingEnd ℂ (sampleCoord (symBand a b) lam h n)) ∧
        (∀ h : Lp ℂ 2 (volume.restrict (symBand a b)), h ∈ HermL2 (symBand a b) →
          (∀ᵐ (ξ : ℝ) ∂(volume.restrict (symBand a b)),
            (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Aadj (R h) : ℝ → ℂ) ξ = h ξ) ∧
          ‖R h‖ ≤ (1 / (2 * Real.pi * a * Real.sqrt Afr)) * ‖h‖)) :=
  ⟨lem_2_3_part1, lem_2_3_part2, lem_2_3_part3⟩

end Lane1
end KLLevelZero
end
