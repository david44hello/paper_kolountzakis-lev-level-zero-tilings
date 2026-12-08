/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import KLLevelZero.Proofs.Lane2.Basic

/-!
# Proof of Corollary 1.2 (Elementary Proof of Lev's Level-Zero-Only Theorem)

Part 1 proves unconditionally (by Fubini–Tonelli on `[x, x + R)`) that every bounded-density
set `Λ ⊂ ℝ` admitting a nonzero-level `L¹` tiling `g + Λ = w` (`w ≠ 0`) satisfies `∫ g ≠ 0`,
`(w / ∫ g).im = 0`, `HasUniformDensity1D Λ (w / ∫ g).re`, and `D⁻(Λ) = D⁺(Λ)`.
Part 2 deduces the existence of uniformly discrete level-zero-only sets from Theorem 1.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-- For `g ∈ L¹(ℝ)`, the tail integral `∫ u in (Icc (-L) L)ᶜ, ‖g u‖` can be made arbitrarily small. -/
lemma exists_tail_integral_lt {g : ℝ → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ (∫ u in (Icc (-L) L)ᶜ, ‖g u‖) < ε := by
  have hlim : Tendsto (fun n : ℕ => ∫ u in (Icc (-(n : ℝ)) (n : ℝ))ᶜ, ‖g u‖) atTop (nhds 0) := by
    have hrewrite : ∀ n : ℕ, (∫ u in (Icc (-(n : ℝ)) (n : ℝ))ᶜ, ‖g u‖) =
        ∫ u : ℝ, ((Icc (-(n : ℝ)) (n : ℝ))ᶜ).indicator (fun t => ‖g t‖) u := by
      intro n
      rw [integral_indicator measurableSet_Icc.compl]
    simp_rw [hrewrite]
    have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖g u‖) ?_ hg.norm ?_ ?_
    · intro n
      exact hg.norm.aestronglyMeasurable.indicator measurableSet_Icc.compl
    · intro n
      refine Eventually.of_forall (fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) u)]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) u
    · refine Eventually.of_forall (fun u => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |u| + 1)] with n hn
      have hu : |u| ≤ (n : ℝ) := by
        have h1 : |u| ≤ (Nat.ceil |u| : ℝ) := Nat.le_ceil |u|
        have h2 : (Nat.ceil |u| : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hn)
        linarith
      have hmem : u ∈ Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hu
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨(max N 1 : ℕ), by exact_mod_cast le_max_right N 1, ?_⟩
  exact hN (max N 1) (le_max_left N 1)

/-- Tonelli bound for nonnegative measurable `h : ℝ → ENNReal` summed over bounded-density `Λ`
and integrated over `Ico x (x + R)`. -/
lemma tsum_lintegral_Ico_sub_le {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {h : ℝ → ENNReal} (hh : AEMeasurable h volume)
    (x R : ℝ) (hR : 0 ≤ R) :
    (∑' y : Λ, ∫⁻ t in Ico x (x + R), h (t - (y : ℝ))) ≤
      ENNReal.ofReal ((M : ℝ) * (R + 2)) * ∫⁻ u : ℝ, h u := by
  have : Countable Λ := (BoundedDensity1D.countable ⟨M, hM⟩).to_subtype
  have hshift : ∀ y : Λ, (∫⁻ t in Ico x (x + R), h (t - (y : ℝ))) =
      ∫⁻ u : ℝ, (Ico (x - (y : ℝ)) (x + R - (y : ℝ))).indicator h u := by
    intro y
    rw [← lintegral_indicator measurableSet_Ico]
    have hcomp := lintegral_sub_right_eq_self (μ := volume)
      (fun u => (Ico (x - (y : ℝ)) (x + R - (y : ℝ))).indicator h u) (y : ℝ)
    rw [← hcomp]
    congr 1; ext t
    by_cases ht : t ∈ Ico x (x + R)
    · have ht' : t - (y : ℝ) ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : t - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := by
        intro h'; exact ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  simp_rw [hshift]
  rw [← lintegral_tsum (fun y : Λ => hh.indicator measurableSet_Ico)]
  rw [← lintegral_const_mul'' _ hh]
  refine lintegral_mono (fun u => ?_)
  set S : Set Λ := {z : Λ | (z : ℝ) ∈ Ico (x - u) (x + R - u)}
  have hsupp : ∀ y : Λ, (Ico (x - (y : ℝ)) (x + R - (y : ℝ))).indicator h u =
      S.indicator (fun _ => h u) y := by
    intro y
    by_cases hy : u ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ))
    · have hy' : y ∈ S := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y ∉ S := by
        intro h'; exact hy ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  simp_rw [hsupp]
  have hSfin_R : (Λ ∩ Ico (x - u) (x + R - u)).Finite :=
    BoundedDensity1D.finite_Ico hM (x - u) (x + R - u)
  have hSfin : S.Finite := by
    refine (hSfin_R.preimage Subtype.val_injective.injOn).subset ?_
    intro z hz
    exact ⟨z.2, hz⟩
  rw [tsum_eq_sum (s := hSfin.toFinset) (fun y hy => by
    rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)]
  have hsum_const : ∑ y ∈ hSfin.toFinset, S.indicator (fun _ => h u) y =
      (hSfin.toFinset.card : ENNReal) * h u := by
    have h1 : ∀ y ∈ hSfin.toFinset, S.indicator (fun _ => h u) y = h u := by
      intro y hy
      exact Set.indicator_of_mem (hSfin.mem_toFinset.mp hy) _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  gcongr
  have hcard_le : (hSfin.toFinset.card : ℝ) ≤ (M : ℝ) * (R + 2) := by
    have h1 : hSfin.toFinset.card ≤ (Λ ∩ Icc (x - u) (x + R - u)).ncard := by
      have himg : Subtype.val '' S ⊆ Λ ∩ Icc (x - u) (x + R - u) := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.2, hz.1, hz.2.le⟩
      rw [← Set.ncard_eq_toFinset_card S hSfin, ← Set.ncard_image_of_injective S Subtype.val_injective]
      exact Set.ncard_le_ncard himg (BoundedDensity1D.finite_Icc hM _ _)
    have h2 : ((Λ ∩ Icc (x - u) (x + R - u)).ncard : ℝ) ≤ (M : ℝ) * (R + 2) := by
      have := BoundedDensity1D.ncard_Icc_le_real hM (x - u) (x + R - u) (by linarith)
      linarith
    exact (Nat.cast_le.mpr h1).trans h2
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard_le

/-- Core quantitative Fubini–Tonelli discrepancy estimate for any nonzero-level `L¹` tiling:
`‖w - (#(Λ ∩ [x, x + R)) / R) * ∫ g‖ ≤ 2 M (1 + 2 / R) ε + 4 M (L + 2) (∫ ‖g‖) / R`. -/
lemma nonzero_level_tiling_discrepancy {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {g : ℝ → ℂ} (hg : Integrable g) {w : ℂ} (hTile : TilesAtLevel1D g Λ w)
    {ε L : ℝ} (hL : 1 ≤ L) (hTail : (∫ u in (Icc (-L) L)ᶜ, ‖g u‖) < ε)
    (x R : ℝ) (hR : 2 * L < R) :
    ‖w - (((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) * (∫ u : ℝ, g u)‖ ≤
      2 * (M : ℝ) * (1 + 2 / R) * ε + 4 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) / R := by
  have : Countable Λ := (BoundedDensity1D.countable ⟨M, hM⟩).to_subtype
  have hRpos : 0 < R := by linarith
  have hεpos : 0 < ε := lt_of_le_of_lt (integral_nonneg (fun _ => norm_nonneg _)) hTail
  -- Step 1: Fubini on Ico x (x + R)
  have hmeas_y : ∀ y : Λ, AEStronglyMeasurable (fun t : ℝ => g (t - (y : ℝ)))
      (volume.restrict (Ico x (x + R))) := fun y =>
    (hg.comp_sub_right (y : ℝ)).aestronglyMeasurable.restrict
  have htonelli : (∑' y : Λ, ∫⁻ t in Ico x (x + R), ‖g (t - (y : ℝ))‖ₑ) ≠ ⊤ := by
    have hle := tsum_lintegral_Ico_sub_le hM hg.aestronglyMeasurable.enorm x R hRpos.le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne) hle
  have hFubini : (∫ t in Ico x (x + R), ∑' y : Λ, g (t - (y : ℝ))) =
      ∑' y : Λ, ∫ t in Ico x (x + R), g (t - (y : ℝ)) :=
    integral_tsum hmeas_y htonelli
  have hLHS : (∫ t in Ico x (x + R), ∑' y : Λ, g (t - (y : ℝ))) = (R : ℂ) * w := by
    have hae : (fun t : ℝ => ∑' y : Λ, g (t - (y : ℝ))) =ᵐ[volume.restrict (Ico x (x + R))]
        (fun _ => w) := by
      filter_upwards [ae_restrict_of_ae hTile] with t ht
      exact ht.2
    rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ x + R - x)]
    simp [Complex.real_smul]
  have hshift_int : ∀ y : Λ, (∫ t in Ico x (x + R), g (t - (y : ℝ))) =
      ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u := by
    intro y
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u => (Ico (x - (y : ℝ)) (x + R - (y : ℝ))).indicator g u) (y : ℝ)
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico, ← h1]
    congr 1; ext t
    by_cases ht : t ∈ Ico x (x + R)
    · have ht' : t - (y : ℝ) ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : t - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := by
        intro h'; exact ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  -- Summability of ‖∫_{Ico (x-y) (x+R-y)} g‖
  have hsum_norm : Summable (fun y : Λ => ‖∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u‖) := by
    have hsum_enorm : Summable (fun y : Λ => ∫⁻ t in Ico x (x + R), ‖g (t - (y : ℝ))‖ₑ) :=
      ENNReal.summable
    have hlt_top : (∑' y : Λ, ENNReal.ofReal ‖∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u‖) ≠ ⊤ := by
      refine ne_top_of_le_ne_top htonelli (ENNReal.tsum_le_tsum fun y => ?_)
      rw [← hshift_int y]
      calc ENNReal.ofReal ‖∫ t in Ico x (x + R), g (t - (y : ℝ))‖
          ≤ ENNReal.ofReal (∫ t in Ico x (x + R), ‖g (t - (y : ℝ))‖) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
        _ = ∫⁻ t in Ico x (x + R), ‖g (t - (y : ℝ))‖ₑ := by
            rw [ofReal_integral_norm_eq_lintegral_enorm ((hg.comp_sub_right (y : ℝ)).integrableOn)]
    exact ENNReal.summable_toReal hlt_top |>.congr (fun y => ENNReal.toReal_ofReal (norm_nonneg _))
  -- Step 2: Split Λ into InI = {y : Λ | y ∈ Ico x (x + R)} and OutI = InIᶜ
  set InI : Set Λ := {y : Λ | (y : ℝ) ∈ Ico x (x + R)}
  have hInI_fin : InI.Finite :=
    ((BoundedDensity1D.finite_Ico hM x (x + R)).preimage Subtype.val_injective.injOn).subset
      (fun y hy => ⟨y.2, hy⟩)
  have hInI_card : hInI_fin.toFinset.card = (Λ ∩ Ico x (x + R)).ncard := by
    rw [← Set.ncard_eq_toFinset_card InI hInI_fin, ← Set.ncard_image_of_injective InI Subtype.val_injective]
    congr 1; ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz1⟩, hz2, rfl⟩
  have hsplit_eq : (R : ℂ) * w - ((Λ ∩ Ico x (x + R)).ncard : ℂ) * (∫ u : ℝ, g u) =
      (∑ y ∈ hInI_fin.toFinset, ((∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u)) +
      (∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y) := by
    have htot : (R : ℂ) * w = ∑' y : Λ, ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u := by
      rw [← hLHS, hFubini]; congr 1; ext y; exact hshift_int y
    rw [htot]
    have hsplit : (∑' y : Λ, ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) =
        (∑' y : Λ, InI.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y) +
        (∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y) := by
      rw [← (hsum_norm.of_norm.indicator InI).tsum_add (hsum_norm.of_norm.indicator InIᶜ)]
      congr 1; ext y
      by_cases hy : y ∈ InI
      · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
    rw [hsplit]
    have hIn_sum : (∑' y : Λ, InI.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y) =
        ∑ y ∈ hInI_fin.toFinset, ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u := by
      rw [tsum_eq_sum (s := hInI_fin.toFinset)]
      · refine Finset.sum_congr rfl (fun y hy => Set.indicator_of_mem (hInI_fin.mem_toFinset.mp hy) _)
      · intro y hy; rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy
    rw [hIn_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hInI_card]
    ring
  -- Step 3: Bound the interior sum (first term)
  have hTerm1_bound :
      ‖∑ y ∈ hInI_fin.toFinset, ((∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u)‖ ≤
        (M : ℝ) * (R + 1) * ε + 2 * (M : ℝ) * (L + 1) * (∫ u : ℝ, ‖g u‖) := by
    have hnorm_elem : ∀ y ∈ hInI_fin.toFinset,
        ‖(∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u‖ ≤
          if (y : ℝ) ∈ Ico (x + L) (x + R - L) then ε else ∫ u : ℝ, ‖g u‖ := by
      intro y _
      have hdiff : (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u =
          - ∫ u in (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ, g u := by
        have hadd := integral_add_compl (s := Ico (x - (y : ℝ)) (x + R - (y : ℝ))) measurableSet_Ico hg
        -- `∫_{Ico} g + ∫_{Icoᶜ} g = ∫ g`
        linear_combination hadd
      rw [hdiff, norm_neg]
      have hle_compl : ‖∫ u in (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ, g u‖ ≤
          ∫ u in (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ, ‖g u‖ :=
        norm_integral_le_integral_norm _
      split_ifs with hmid
      · have hsub : (Ico (x - (y : ℝ)) (x + R - (y : ℝ)))ᶜ ⊆ (Icc (-L) L)ᶜ := by
          rw [compl_subset_compl]
          intro u ⟨hu1, hu2⟩
          exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
        exact hle_compl.trans ((setIntegral_mono_set hg.norm.integrableOn
          (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE).trans hTail.le)
      · exact hle_compl.trans (setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _))
    calc ‖∑ y ∈ hInI_fin.toFinset, ((∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u)‖
        ≤ ∑ y ∈ hInI_fin.toFinset, ‖(∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ y ∈ hInI_fin.toFinset, (if (y : ℝ) ∈ Ico (x + L) (x + R - L) then ε else ∫ u : ℝ, ‖g u‖) :=
          Finset.sum_le_sum hnorm_elem
      _ ≤ (hInI_fin.toFinset.card : ℝ) * ε +
            ((hInI_fin.toFinset.filter (fun y : Λ => (y : ℝ) ∉ Ico (x + L) (x + R - L))).card : ℝ) *
              (∫ u : ℝ, ‖g u‖) := by
          have hpt : ∀ y ∈ hInI_fin.toFinset,
              (if (y : ℝ) ∈ Ico (x + L) (x + R - L) then ε else ∫ u : ℝ, ‖g u‖) ≤
                ε + (if (y : ℝ) ∉ Ico (x + L) (x + R - L) then ∫ u : ℝ, ‖g u‖ else 0) := by
            intro y _
            by_cases hm : (y : ℝ) ∈ Ico (x + L) (x + R - L)
            · simp [hm]
            · simp [hm]; linarith
          calc ∑ y ∈ hInI_fin.toFinset, (if (y : ℝ) ∈ Ico (x + L) (x + R - L) then ε else ∫ u : ℝ, ‖g u‖)
              ≤ ∑ y ∈ hInI_fin.toFinset, (ε + if (y : ℝ) ∉ Ico (x + L) (x + R - L) then ∫ u : ℝ, ‖g u‖ else 0) :=
                Finset.sum_le_sum hpt
            _ = (hInI_fin.toFinset.card : ℝ) * ε +
                  ((hInI_fin.toFinset.filter (fun y : Λ => (y : ℝ) ∉ Ico (x + L) (x + R - L))).card : ℝ) *
                    (∫ u : ℝ, ‖g u‖) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
                  Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (R + 1) * ε + 2 * (M : ℝ) * (L + 1) * (∫ u : ℝ, ‖g u‖) := by
          have hc1 : (hInI_fin.toFinset.card : ℝ) ≤ (M : ℝ) * (R + 1) := by
            rw [hInI_card]
            exact BoundedDensity1D.ncard_Ico_le_real hM x R hRpos.le
          have hc2 : ((hInI_fin.toFinset.filter (fun y : Λ => (y : ℝ) ∉ Ico (x + L) (x + R - L))).card : ℝ) ≤
              2 * (M : ℝ) * (L + 1) := by
            set F : Finset Λ := hInI_fin.toFinset.filter (fun y : Λ => (y : ℝ) ∉ Ico (x + L) (x + R - L))
            have himg : Subtype.val '' (F : Set Λ) ⊆
                (Λ ∩ Ico x (x + L)) ∪ (Λ ∩ Ico (x + R - L) (x + R)) := by
              rintro _ ⟨y, hyF, rfl⟩
              have hyIn : (y : ℝ) ∈ Ico x (x + R) := hInI_fin.mem_toFinset.mp (Finset.mem_filter.mp hyF).1
              have hyNot : (y : ℝ) ∉ Ico (x + L) (x + R - L) := (Finset.mem_filter.mp hyF).2
              by_cases hyl : (y : ℝ) < x + L
              · exact Or.inl ⟨y.2, hyIn.1, hyl⟩
              · push Not at hyl
                have hyr : x + R - L ≤ (y : ℝ) := by
                  by_contra hlt; push Not at hlt; exact hyNot ⟨hyl, hlt⟩
                exact Or.inr ⟨y.2, hyr, hyIn.2⟩
            have hfinU := (BoundedDensity1D.finite_Ico hM x (x + L)).union
              (BoundedDensity1D.finite_Ico hM (x + R - L) (x + R))
            have hnat : F.card ≤ (Λ ∩ Ico x (x + L)).ncard + (Λ ∩ Ico (x + R - L) (x + R)).ncard := by
              calc F.card = (Subtype.val '' (F : Set Λ)).ncard := by
                    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
                _ ≤ ((Λ ∩ Ico x (x + L)) ∪ (Λ ∩ Ico (x + R - L) (x + R))).ncard :=
                    Set.ncard_le_ncard himg hfinU
                _ ≤ _ := Set.ncard_union_le _ _
            have h1 := BoundedDensity1D.ncard_Ico_le_real hM x L (by linarith)
            have h2 := BoundedDensity1D.ncard_Ico_le_real hM (x + R - L) L (by linarith)
            have heq2 : x + R - L + L = x + R := by ring
            rw [heq2] at h2
            have hnatR : (F.card : ℝ) ≤ ((Λ ∩ Ico x (x + L)).ncard : ℝ) +
                ((Λ ∩ Ico (x + R - L) (x + R)).ncard : ℝ) := by exact_mod_cast hnat
            linarith
          have hint_nn : 0 ≤ ∫ u : ℝ, ‖g u‖ := integral_nonneg (fun _ => norm_nonneg _)
          nlinarith
  -- Step 4: Bound the exterior sum (second term)
  set Collar : Set Λ := {y : Λ | (y : ℝ) ∈ Ico (x - L) x ∪ Ico (x + R) (x + R + L + 1)}
  have hCollar_fin : Collar.Finite :=
    (((BoundedDensity1D.finite_Ico hM (x - L) x).union
        (BoundedDensity1D.finite_Ico hM (x + R) (x + R + L + 1))).preimage
      Subtype.val_injective.injOn).subset (by
        rintro y (hy | hy)
        · exact Or.inl ⟨y.2, hy⟩
        · exact Or.inr ⟨y.2, hy⟩)
  have hCollar_card : (hCollar_fin.toFinset.card : ℝ) ≤ 2 * (M : ℝ) * (L + 2) := by
    have himg : Subtype.val '' Collar ⊆
        (Λ ∩ Ico (x - L) x) ∪ (Λ ∩ Ico (x + R) (x + R + L + 1)) := by
      rintro _ ⟨y, hy | hy, rfl⟩
      · exact Or.inl ⟨y.2, hy⟩
      · exact Or.inr ⟨y.2, hy⟩
    have hfinU := (BoundedDensity1D.finite_Ico hM (x - L) x).union
      (BoundedDensity1D.finite_Ico hM (x + R) (x + R + L + 1))
    have hnat : hCollar_fin.toFinset.card ≤
        (Λ ∩ Ico (x - L) x).ncard + (Λ ∩ Ico (x + R) (x + R + L + 1)).ncard := by
      rw [← Set.ncard_eq_toFinset_card Collar hCollar_fin,
          ← Set.ncard_image_of_injective Collar Subtype.val_injective]
      exact (Set.ncard_le_ncard himg hfinU).trans (Set.ncard_union_le _ _)
    have h1 := BoundedDensity1D.ncard_Ico_le_real hM (x - L) L (by linarith)
    have h2 := BoundedDensity1D.ncard_Ico_le_real hM (x + R) (L + 1) (by linarith)
    have heq1 : x - L + L = x := by ring
    have heq2 : x + R + (L + 1) = x + R + L + 1 := by ring
    rw [heq1] at h1; rw [heq2] at h2
    have hnatR : (hCollar_fin.toFinset.card : ℝ) ≤ ((Λ ∩ Ico (x - L) x).ncard : ℝ) +
        ((Λ ∩ Ico (x + R) (x + R + L + 1)).ncard : ℝ) := by exact_mod_cast hnat
    linarith
  have hTerm2_bound :
      ‖∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y‖ ≤
        (M : ℝ) * (R + 2) * ε + 2 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) := by
    have hnorm_sum := hsum_norm.indicator InIᶜ
    have hle1 : ‖∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y‖ ≤
        ∑' y : Λ, InIᶜ.indicator (fun z : Λ => ‖∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u‖) y := by
      calc _ ≤ ∑' y : Λ, ‖InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y‖ :=
            norm_tsum_le_tsum_norm (by simpa [norm_indicator_eq_indicator_norm] using hnorm_sum)
        _ = _ := by congr 1; ext y; exact norm_indicator_eq_indicator_norm _ _
    -- Split InIᶜ into Collar and Far := InIᶜ \ Collar
    let fOut : Λ → ℝ := fun z =>
      if z ∈ Collar then ∫ u : ℝ, ‖g u‖
      else ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖
    have hpt_le : ∀ y : Λ,
        InIᶜ.indicator (fun z : Λ => ‖∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u‖) y ≤
          Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y +
            (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) := by
      intro y
      by_cases hyIn : y ∈ InI
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyIn)]
        exact add_nonneg (indicator_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _)) y)
          (integral_nonneg (fun _ => norm_nonneg _))
      · rw [Set.indicator_of_mem (Set.mem_compl hyIn)]
        by_cases hyC : y ∈ Collar
        · rw [Set.indicator_of_mem hyC]
          have h1 : ‖∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u‖ ≤ ∫ u : ℝ, ‖g u‖ :=
            (norm_integral_le_integral_norm _).trans
              (setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _))
          linarith [integral_nonneg (μ := volume.restrict (Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ))
            (f := fun u => ‖g u‖) (fun _ => norm_nonneg _)]
        · rw [Set.indicator_of_notMem hyC, zero_add]
          have hsub : Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ⊆ (Icc (-L) L)ᶜ := by
            intro u ⟨hu1, hu2⟩ huIcc
            have hyNotI : ¬ (x ≤ (y : ℝ) ∧ (y : ℝ) < x + R) := hyIn
            have hyNotC1 : ¬ (x - L ≤ (y : ℝ) ∧ (y : ℝ) < x) := fun h => hyC (Or.inl h)
            have hyNotC2 : ¬ (x + R ≤ (y : ℝ) ∧ (y : ℝ) < x + R + L + 1) := fun h => hyC (Or.inr h)
            by_cases hyl : (y : ℝ) < x
            · have : (y : ℝ) < x - L := by
                by_contra hge; push Not at hge; exact hyNotC1 ⟨hge, hyl⟩
              linarith [huIcc.2]
            · push Not at hyl
              have : x + R ≤ (y : ℝ) := by
                by_contra hlt; push Not at hlt; exact hyNotI ⟨hyl, hlt⟩
              have : x + R + L + 1 ≤ (y : ℝ) := by
                by_contra hlt; push Not at hlt; exact hyNotC2 ⟨this, hlt⟩
              linarith [huIcc.1]
          have hinter : Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ =
              Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := inter_eq_left.mpr hsub
          rw [hinter]
          exact norm_integral_le_integral_norm _
    -- Tonelli bound on the far integral sum
    have hfar_le_enn : (∑' y : Λ, ENNReal.ofReal
        (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖)) ≤
        ENNReal.ofReal ((M : ℝ) * (R + 2)) * ENNReal.ofReal ε := by
      let hTailFn : ℝ → ENNReal := ((Icc (-L) L)ᶜ).indicator (fun u => ‖g u‖ₑ)
      have hhMeas : AEMeasurable hTailFn volume :=
        hg.aestronglyMeasurable.enorm.indicator measurableSet_Icc.compl
      have hterm : ∀ y : Λ,
          ENNReal.ofReal (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) =
            ∫⁻ t in Ico x (x + R), hTailFn (t - (y : ℝ)) := by
        intro y
        rw [ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
        rw [← lintegral_indicator (measurableSet_Ico.inter measurableSet_Icc.compl)]
        rw [← lintegral_indicator measurableSet_Ico]
        have hcomp := lintegral_sub_right_eq_self (μ := volume)
          (fun u => (Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ).indicator (fun z => ‖g z‖ₑ) u) (y : ℝ)
        rw [← hcomp]
        congr 1; ext t
        by_cases ht : t ∈ Ico x (x + R)
        · have ht' : t - (y : ℝ) ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          by_cases hc : t - (y : ℝ) ∈ (Icc (-L) L)ᶜ
          · simp [hTailFn, Set.indicator_of_mem ht, Set.indicator_of_mem hc,
              Set.indicator_of_mem (show t - (y : ℝ) ∈ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ from ⟨ht', hc⟩)]
          · simp [hTailFn, Set.indicator_of_mem ht, Set.indicator_of_notMem hc,
              Set.indicator_of_notMem (show t - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ from fun h => hc h.2)]
        · have ht' : t - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) := by
            intro h'; exact ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
          simp [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (show t - (y : ℝ) ∉ Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ from fun h => ht' h.1)]
      simp_rw [hterm]
      calc (∑' y : Λ, ∫⁻ t in Ico x (x + R), hTailFn (t - (y : ℝ)))
          ≤ ENNReal.ofReal ((M : ℝ) * (R + 2)) * ∫⁻ u : ℝ, hTailFn u :=
            tsum_lintegral_Ico_sub_le hM hhMeas x R hRpos.le
        _ = ENNReal.ofReal ((M : ℝ) * (R + 2)) * ENNReal.ofReal (∫ u in (Icc (-L) L)ᶜ, ‖g u‖) := by
            congr 1
            rw [lintegral_indicator measurableSet_Icc.compl,
              ← ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
        _ ≤ ENNReal.ofReal ((M : ℝ) * (R + 2)) * ENNReal.ofReal ε := by
            gcongr
    have hfar_ne_top : (∑' y : Λ, ENNReal.ofReal
        (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfar_le_enn
    have hfar_summable : Summable (fun y : Λ =>
        ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) :=
      (ENNReal.summable_toReal hfar_ne_top).congr (fun y =>
        ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)))
    have hfar_sum_le : (∑' y : Λ,
        ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) ≤
        (M : ℝ) * (R + 2) * ε := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfar_le_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hεpos.le] at h1
      calc (∑' y : Λ, ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖)
          = ∑' y : Λ, (ENNReal.ofReal (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖)).toReal := by
            congr 1; ext y; exact (ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))).symm
        _ = (∑' y : Λ, ENNReal.ofReal (∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖)).toReal :=
            (ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)).symm
        _ ≤ (M : ℝ) * (R + 2) * ε := h1
    have hCollar_summable : Summable (fun y : Λ => Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y) := by
      refine summable_of_ne_finset_zero (s := hCollar_fin.toFinset) (fun y hy => ?_)
      rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy
    have hCollar_sum : (∑' y : Λ, Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y) =
        (hCollar_fin.toFinset.card : ℝ) * (∫ u : ℝ, ‖g u‖) := by
      rw [tsum_eq_sum (s := hCollar_fin.toFinset) (fun y hy => by
        rw [Set.indicator_of_notMem]; simpa [Set.Finite.mem_toFinset] using hy)]
      have h1 : ∀ y ∈ hCollar_fin.toFinset,
          Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y = ∫ u : ℝ, ‖g u‖ :=
        fun y hy => Set.indicator_of_mem (hCollar_fin.mem_toFinset.mp hy) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    calc ‖∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y‖
        ≤ ∑' y : Λ, InIᶜ.indicator (fun z : Λ => ‖∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u‖) y := hle1
      _ ≤ ∑' y : Λ, (Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y +
            ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) :=
          hnorm_sum.tsum_le_tsum hpt_le (hCollar_summable.add hfar_summable)
      _ = (∑' y : Λ, Collar.indicator (fun _ => ∫ u : ℝ, ‖g u‖) y) +
            (∑' y : Λ, ∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)) ∩ (Icc (-L) L)ᶜ, ‖g u‖) :=
          hCollar_summable.tsum_add hfar_summable
      _ ≤ 2 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) + (M : ℝ) * (R + 2) * ε := by
          rw [hCollar_sum]
          have hint_nn : 0 ≤ ∫ u : ℝ, ‖g u‖ := integral_nonneg (fun _ => norm_nonneg _)
          nlinarith
      _ = (M : ℝ) * (R + 2) * ε + 2 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) := by ring
  -- Step 5: Combine and divide by R
  have hcomb : ‖(R : ℂ) * w - ((Λ ∩ Ico x (x + R)).ncard : ℂ) * (∫ u : ℝ, g u)‖ ≤
      2 * (M : ℝ) * (R + 2) * ε + 4 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) := by
    rw [hsplit_eq]
    have htri := norm_add_le
      (∑ y ∈ hInI_fin.toFinset, ((∫ u in Ico (x - (y : ℝ)) (x + R - (y : ℝ)), g u) - ∫ u : ℝ, g u))
      (∑' y : Λ, InIᶜ.indicator (fun z : Λ => ∫ u in Ico (x - (z : ℝ)) (x + R - (z : ℝ)), g u) y)
    have hint_nn : 0 ≤ ∫ u : ℝ, ‖g u‖ := integral_nonneg (fun _ => norm_nonneg _)
    nlinarith
  have hdiv_eq : w - (((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) * (∫ u : ℝ, g u) =
      ((R : ℂ) * w - ((Λ ∩ Ico x (x + R)).ncard : ℂ) * (∫ u : ℝ, g u)) / (R : ℂ) := by
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    push_cast; field_simp [hRne]
  rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  calc ‖(R : ℂ) * w - ((Λ ∩ Ico x (x + R)).ncard : ℂ) * (∫ u : ℝ, g u)‖ / R
      ≤ (2 * (M : ℝ) * (R + 2) * ε + 4 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖)) / R :=
        div_le_div_of_nonneg_right hcomb hRpos.le
    _ = 2 * (M : ℝ) * (1 + 2 / R) * ε + 4 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖) / R := by
        field_simp [hRpos.ne']

/-- **Corollary 1.2 (Part 1):** Every nonzero-level `L¹` tiling over a bounded-density set `Λ`
forces `∫ g ≠ 0`, `(w / ∫ g).im = 0`, `HasUniformDensity1D Λ (w / ∫ g).re`, and
`D⁻(Λ) = D⁺(Λ)`. -/
theorem cor_1_2_part1
    (Λ : Set ℝ) (hBD : BoundedDensity1D Λ)
    (g : ℝ → ℂ) (w : ℂ) (hg : Integrable g) (hw : w ≠ 0) (hTile : TilesAtLevel1D g Λ w) :
    (∫ x : ℝ, g x) ≠ 0 ∧ (w / ∫ x : ℝ, g x).im = 0 ∧
    HasUniformDensity1D Λ (w / ∫ x : ℝ, g x).re ∧
    lowerBeurlingDensity1D Λ = upperBeurlingDensity1D Λ := by
  rcases hBD with ⟨M, hM⟩
  have hconv : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
      ‖w - (((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) * (∫ u : ℝ, g u)‖ < δ := by
    intro δ hδ
    set ε : ℝ := δ / (8 * ((M : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨L, hL, hTail⟩ := exists_tail_integral_lt hg hε
    set C₂ : ℝ := 4 * (M : ℝ) * (L + 2) * (∫ u : ℝ, ‖g u‖)
    have hC₂ : 0 ≤ C₂ := by
      have : 0 ≤ ∫ u : ℝ, ‖g u‖ := integral_nonneg (fun _ => norm_nonneg _)
      positivity
    refine ⟨max (2 * L + 2) (4 * (C₂ + 1) / δ), by positivity, fun R hR x => ?_⟩
    have hR_2L : 2 * L < R := by linarith [le_max_left (2 * L + 2) (4 * (C₂ + 1) / δ)]
    have hR_ge2 : 2 ≤ R := by linarith
    have hR_pos : 0 < R := by linarith
    have hdisc := nonzero_level_tiling_discrepancy hM hg hTile hL hTail x R hR_2L
    have h1 : 2 * (M : ℝ) * (1 + 2 / R) * ε ≤ δ / 2 := by
      have h2R : 1 + 2 / R ≤ 2 := by
        have : 2 / R ≤ 1 := (div_le_one hR_pos).mpr hR_ge2
        linarith
      calc 2 * (M : ℝ) * (1 + 2 / R) * ε
          ≤ 2 * (M : ℝ) * 2 * ε := by
            apply mul_le_mul_of_nonneg_right _ hε.le
            exact mul_le_mul_of_nonneg_left h2R (by positivity)
        _ = 4 * (M : ℝ) * (δ / (8 * ((M : ℝ) + 1))) := by dsimp [ε]; ring
        _ ≤ 4 * ((M : ℝ) + 1) * (δ / (8 * ((M : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ = δ / 2 := by
            have hne : (M : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
    have h2 : C₂ / R < δ / 2 := by
      have hR_C : 4 * (C₂ + 1) / δ ≤ R := (le_max_right _ _).trans hR
      have hmul : 4 * (C₂ + 1) ≤ R * δ := (div_le_iff₀ hδ).mp hR_C
      rw [div_lt_iff₀ hR_pos]
      nlinarith
    exact lt_of_le_of_lt hdisc (by linarith)
  have hint_ne : (∫ u : ℝ, g u) ≠ 0 := by
    intro hzero
    obtain ⟨R₀, hR₀, hbound⟩ := hconv (‖w‖) (norm_pos_iff.mpr hw)
    have h0 := hbound R₀ le_rfl 0
    rw [hzero, mul_zero, sub_zero] at h0
    exact lt_irrefl _ h0
  have hnorm_pos : 0 < ‖∫ u : ℝ, g u‖ := norm_pos_iff.mpr hint_ne
  have hUnifC : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ,
      ‖(((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) - w / (∫ u : ℝ, g u)‖ < ε := by
    intro ε hε
    obtain ⟨R₀, hR₀, hbound⟩ := hconv (ε * ‖∫ u : ℝ, g u‖) (mul_pos hε hnorm_pos)
    refine ⟨R₀, hR₀, fun R hR x => ?_⟩
    have h1 := hbound R hR x
    have heq : (((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) - w / (∫ u : ℝ, g u) =
        -(w - (((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) * (∫ u : ℝ, g u)) / (∫ u : ℝ, g u) := by
      field_simp [hint_ne]
      ring
    rw [heq, norm_div, norm_neg, div_lt_iff₀ hnorm_pos]
    exact h1
  have him : (w / ∫ u : ℝ, g u).im = 0 := by
    by_contra hne
    have hpos : 0 < |(w / ∫ u : ℝ, g u).im| := abs_pos.mpr hne
    obtain ⟨R₀, _, hbound⟩ := hUnifC |(w / ∫ u : ℝ, g u).im| hpos
    have h1 := hbound R₀ le_rfl 0
    have h2 : |(w / ∫ u : ℝ, g u).im| ≤
        ‖(((Λ ∩ Ico (0 : ℝ) (0 + R₀)).ncard : ℝ) / R₀ : ℂ) - w / (∫ u : ℝ, g u)‖ := by
      have him_eq : ((((Λ ∩ Ico (0 : ℝ) (0 + R₀)).ncard : ℝ) / R₀ : ℂ) - w / (∫ u : ℝ, g u)).im =
          -(w / ∫ u : ℝ, g u).im := by simp
      calc |(w / ∫ u : ℝ, g u).im| = |-(w / ∫ u : ℝ, g u).im| := (abs_neg _).symm
        _ = |((((Λ ∩ Ico (0 : ℝ) (0 + R₀)).ncard : ℝ) / R₀ : ℂ) - w / (∫ u : ℝ, g u)).im| := by rw [him_eq]
        _ ≤ _ := Complex.abs_im_le_norm _
    linarith
  have hUnif : HasUniformDensity1D Λ (w / ∫ u : ℝ, g u).re := by
    intro ε hε
    obtain ⟨R₀, hR₀, hbound⟩ := hUnifC ε hε
    refine ⟨R₀, hR₀, fun R hR x => ?_⟩
    have h1 := hbound R hR x
    have hre_eq : ((((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) - w / (∫ u : ℝ, g u)).re =
        ((Λ ∩ Ico x (x + R)).ncard : ℝ) / R - (w / ∫ u : ℝ, g u).re := by simp
    calc |((Λ ∩ Ico x (x + R)).ncard : ℝ) / R - (w / ∫ u : ℝ, g u).re|
        = |((((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) - w / (∫ u : ℝ, g u)).re| := by rw [hre_eq]
      _ ≤ ‖(((Λ ∩ Ico x (x + R)).ncard : ℝ) / R : ℂ) - w / (∫ u : ℝ, g u)‖ :=
          Complex.abs_re_le_norm _
      _ < ε := h1
  have hlu := hasUniformDensity1D_lower_and_upper_eq hUnif
  exact ⟨hint_ne, him, hUnif, hlu.1.trans hlu.2.symm⟩

/-- **Corollary 1.2 (Part 2, parameterized by Theorem 1):** Given any Theorem 1 witness on
`(0, Dmin / 2)`, `Λ` has `D⁻(Λ) = Dmin < Dmax = D⁺(Λ)` and hence admits no nonzero-level `L¹` tiling. -/
theorem cor_1_2_part2_of_thm1
    (hThm1 : ∀ (m : ℕ) (Dmin dmin dmax Dmax a b : ℝ),
      0 < Dmin → Dmin ≤ dmin → dmin ≤ dmax → dmax ≤ Dmax → 0 < a →
      InHalfWindow m Dmin Dmax a b →
      ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
        UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧ IsRealEvenSchwartz1D f ∧
        tsupport (𝓕 (f : ℝ → ℂ)) ⊆ symBandOpen a b ∧
        TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
        FourierVanishesOn1D Λ (symBandOpen a b) ∧
        beurlingSpectrum1D Λ = Set.Icc Dmin Dmax ∧ symSpectrum1D Λ = Set.Icc dmin dmax)
    (Dmin Dmax : ℝ) (hDmin : 0 < Dmin) (hD : Dmin < Dmax) :
    ∃ (Λ : Set ℝ) (f : 𝓢(ℝ, ℂ)),
      UniformlyDiscrete1D Λ ∧ BoundedDensity1D Λ ∧ IsRealEvenSchwartz1D f ∧
      TilesEverywhereWithTail1D (fun x => f x) Λ 0 ∧
      (∀ (g : ℝ → ℂ) (w : ℂ), Integrable g → w ≠ 0 → ¬ TilesAtLevel1D g Λ w) := by
  have hWin : InHalfWindow 0 Dmin Dmax (Dmin / 6) (Dmin / 3) :=
    Or.inl ⟨by simp; linarith, by linarith, by simp; linarith⟩
  obtain ⟨Λ, f, hUD, hBD, hRE, _, hTile, _, hBeur, _⟩ :=
    hThm1 0 Dmin Dmin Dmax Dmax (Dmin / 6) (Dmin / 3) hDmin le_rfl hD.le le_rfl (by linarith) hWin
  refine ⟨Λ, f, hUD, hBD, hRE, hTile, fun g w hg hw hT => ?_⟩
  have hlu := (cor_1_2_part1 Λ hBD g w hg hw hT).2.2.2
  have hlow : lowerBeurlingDensity1D Λ = Dmin := by
    simp [lowerBeurlingDensity1D, hBeur, csInf_Icc hD.le]
  have hup : upperBeurlingDensity1D Λ = Dmax := by
    simp [upperBeurlingDensity1D, hBeur, csSup_Icc hD.le]
  linarith

end KLLevelZero.Lane2
end