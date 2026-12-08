/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Bounds
public import KLLevelZero.Proofs.Lane2.Basic

/-!
# Block Matching and Product Bounds for Theorem 2 (Part 1)

Clean modular proof of `exists_block_matching_and_bounds` (`main.tex` L971–990):
- Block partition `B0p`, `B0m`, `Bm m` and matching map `blockK`
- Lower bound at `0` (`eq:Ftilde-lower`)
- Exterior upper bound for `|x| ≥ C₁ L` (`eq:Ftilde-upper`)
-/

@[expose] public section

namespace KLLevelZero.Lane2

open Set

lemma finset_prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma finset_prod_le_prod_of_subset_one_le_real {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have h1 : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * ∏ i ∈ t \ s, f i := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [h1]
  have hge1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    calc (1 : ℝ) = ∏ _i ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ t \ s, f i := finset_prod_le_prod_real (fun _ _ => zero_le_one)
          (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1)
  have hnn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => zero_le_one.trans (hf1 i (hst hi))
  nlinarith

/-- Elementary binomial product bound: `∏_{j=0}^{K-1} (1 + K / (j + 1)) = C(2K, K) ≤ 4^K`. -/
lemma prod_one_add_div_le_four_pow (K : ℕ) :
    (∏ j ∈ Finset.range K, (1 + (K : ℝ) / ((j : ℝ) + 1))) ≤ (4 : ℝ) ^ K := by
  have heq : (∏ j ∈ Finset.range K, (1 + (K : ℝ) / ((j : ℝ) + 1))) = (Nat.choose (K + K) K : ℝ) := by
    have hgen : ∀ n : ℕ, (∏ j ∈ Finset.range n, (1 + (K : ℝ) / ((j : ℝ) + 1))) = (Nat.choose (K + n) n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        have hch : (m + 1) * Nat.choose (K + (m + 1)) (m + 1) = (K + m + 1) * Nat.choose (K + m) m := by
          have h1 := Nat.add_one_mul_choose_eq (K + m) m
          have h2 : K + m + 1 = K + (m + 1) := by omega
          rw [h2] at h1
          linarith
        have hchR : ((m : ℝ) + 1) * (Nat.choose (K + (m + 1)) (m + 1) : ℝ) =
            ((K : ℝ) + (m : ℝ) + 1) * (Nat.choose (K + m) m : ℝ) := by exact_mod_cast hch
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        calc (Nat.choose (K + m) m : ℝ) * (1 + (K : ℝ) / ((m : ℝ) + 1))
            = (((K : ℝ) + (m : ℝ) + 1) * (Nat.choose (K + m) m : ℝ)) / ((m : ℝ) + 1) := by
              field_simp [hm1]; ring
          _ = (((m : ℝ) + 1) * (Nat.choose (K + (m + 1)) (m + 1) : ℝ)) / ((m : ℝ) + 1) := by rw [← hchR]
          _ = (Nat.choose (K + (m + 1)) (m + 1) : ℝ) := mul_div_cancel_left₀ _ hm1
    exact hgen K
  rw [heq]
  have hle : Nat.choose (K + K) K ≤ 2 ^ (K + K) := Nat.choose_le_two_pow (K + K) K
  have hpow : (2 : ℝ) ^ (K + K) = (4 : ℝ) ^ K := by
    rw [pow_add, ← mul_pow]; norm_num
  calc (Nat.choose (K + K) K : ℝ) ≤ (2 : ℝ) ^ (K + K) := by exact_mod_cast hle
    _ = (4 : ℝ) ^ K := hpow

/-! ### Top-level Block Partition and Matching Definitions -/

noncomputable def blockB0p (S : Finset ℝ) (η₀ : ℝ) (L : ℕ) : Finset ℝ :=
  S.filter (fun y => η₀ < y ∧ y < (L : ℝ))

noncomputable def blockB0m (S : Finset ℝ) (η₀ : ℝ) (L : ℕ) : Finset ℝ :=
  S.filter (fun y => -(L : ℝ) ≤ y ∧ y < -η₀)

noncomputable def blockBm (S : Finset ℝ) (L : ℕ) (m : ℤ) : Finset ℝ :=
  S.filter (fun y => (m : ℝ) * (L : ℝ) ≤ y ∧ y < ((m : ℝ) + 1) * (L : ℝ))

noncomputable def blockRankP (S : Finset ℝ) (η₀ : ℝ) (L : ℕ) (y : ℝ) : ℕ :=
  ((blockB0p S η₀ L).filter (fun z => z < y)).card

noncomputable def blockRankM (S : Finset ℝ) (η₀ : ℝ) (L : ℕ) (y : ℝ) : ℕ :=
  ((blockB0m S η₀ L).filter (fun z => y < z)).card

noncomputable def blockRankB (S : Finset ℝ) (L : ℕ) (m : ℤ) (y : ℝ) : ℕ :=
  ((blockBm S L m).filter (fun z => z < y)).card

noncomputable def blockK (S : Finset ℝ) (D η₀ : ℝ) (L : ℕ) (y : ℝ) : ℤ :=
  if η₀ < y ∧ y < (L : ℝ) then ((blockRankP S η₀ L y : ℤ) + 1)
  else if -(L : ℝ) ≤ y ∧ y < -η₀ then -((blockRankM S η₀ L y : ℤ) + 1)
  else
    let m : ℤ := Int.floor (y / (L : ℝ))
    Int.ceil ((m : ℝ) * D * (L : ℝ)) + (blockRankB S L m y : ℤ)

private lemma rank_lt_iff_finset (F : Finset ℝ) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ F) (hlt : y₁ < y₂) :
    (F.filter (fun z => z < y₁)).card < (F.filter (fun z => z < y₂)).card := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hlt⟩
  · have h1 : y₁ ∈ F.filter (fun z => z < y₂) := Finset.mem_filter.mpr ⟨hy₁, hlt⟩
    exact lt_irrefl y₁ (Finset.mem_filter.mp (hsub h1)).2

private lemma rank_gt_iff_finset (F : Finset ℝ) {y₁ y₂ : ℝ} (hy₂ : y₂ ∈ F) (hlt : y₁ < y₂) :
    (F.filter (fun z => y₂ < z)).card < (F.filter (fun z => y₁ < z)).card := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz'.1, hlt.trans hz'.2⟩
  · have h1 : y₂ ∈ F.filter (fun z => y₁ < z) := Finset.mem_filter.mpr ⟨hy₂, hlt⟩
    exact lt_irrefl y₂ (Finset.mem_filter.mp (hsub h1)).2

private lemma floor_div_eq_zero_of_Ioo {y L : ℝ} (hL : 0 < L) (h1 : 0 ≤ y) (h2 : y < L) :
    Int.floor (y / L) = 0 := by
  rw [Int.floor_eq_iff]
  simp only [Int.cast_zero, zero_add]
  exact ⟨div_nonneg h1 hL.le, (div_lt_iff₀ hL).mpr (by linarith)⟩

private lemma floor_div_eq_neg_one_of_Ico {y L : ℝ} (hL : 0 < L) (h1 : -L ≤ y) (h2 : y < 0) :
    Int.floor (y / L) = -1 := by
  rw [Int.floor_eq_iff]
  simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
  exact ⟨(le_div_iff₀ hL).mpr (by linarith), (div_lt_iff₀ hL).mpr (by linarith)⟩

/-! ### Step 1: Core Properties of `blockK` -/

lemma blockK_card_and_location
    {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hD_eq : D = α + 2 * ε)
    (hη₀_pos : 0 < η₀)
    {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hL_eps : 1 / ε ≤ (L : ℝ)) (hL_D : 1 / D ≤ (L : ℝ))
    (hBlock : ∀ s : ℝ, -((C₁ : ℝ) * (L : ℝ)) ≤ s → s + (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) →
      ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ))
    {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀) :
    (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → ((blockBm S L m).card : ℝ) ≤ (α + ε) * (L : ℝ)) ∧
    ((blockB0p S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ) ∧
    ((blockB0m S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ) ∧
    (∀ y ∈ S,
      (y ∈ blockB0p S η₀ L → 0 < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (L : ℝ)) ∧
      (y ∈ blockB0m S η₀ L → -(L : ℝ) < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < 0) ∧
      (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → m ≠ 0 → m ≠ -1 → y ∈ blockBm S L m →
        (m : ℝ) * (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < ((m : ℝ) + 1) * (L : ℝ))) ∧
    (∀ y ∈ S, y ∈ blockB0p S η₀ L ∨ y ∈ blockB0m S η₀ L ∨
      ∃ m : ℤ, -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ) ∧ m ≠ 0 ∧ m ≠ -1 ∧ y ∈ blockBm S L m) := by
  have hDpos : 0 < D := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith [show 0 < 1 / D by positivity]
  have hBm_card : ∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) →
      ((blockBm S L m).card : ℝ) ≤ (α + ε) * (L : ℝ) := by
    intro m hm1 hm2
    have hm1R : -((C₁ : ℝ) * (L : ℝ)) ≤ (m : ℝ) * (L : ℝ) := by
      have : -(C₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hm2R : (m : ℝ) * (L : ℝ) + (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) := by
      have : (m : ℝ) + 1 ≤ (C₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm2
      nlinarith
    have hsub : ((blockBm S L m : Set ℝ)) ⊆ Λ ∩ Ico ((m : ℝ) * (L : ℝ)) ((m : ℝ) * (L : ℝ) + (L : ℝ)) := by
      intro y hy
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hyS := hS_coe ▸ Finset.mem_coe.mpr hy'.1
      exact ⟨hyS.1.1, hy'.2.1, by linarith [hy'.2.2]⟩
    have hnat : (blockBm S L m).card ≤ (Λ ∩ Ico ((m : ℝ) * (L : ℝ)) ((m : ℝ) * (L : ℝ) + (L : ℝ))).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (BoundedDensity1D.finite_Ico hM _ _)
    exact (Nat.cast_le.mpr hnat).trans (hBlock _ hm1R hm2R)
  have hB0p_card : ((blockB0p S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ) := by
    have hsub : blockB0p S η₀ L ⊆ blockBm S L 0 := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, by simp; linarith [hy'.2.1], by simp [hy'.2.2]⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hBm_card 0 (by omega) (by omega))
  have hB0m_card : ((blockB0m S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ) := by
    have hsub : blockB0m S η₀ L ⊆ blockBm S L (-1) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, by simp [hy'.2.1], by simp; linarith [hy'.2.2]⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hBm_card (-1) (by omega) (by omega))
  have hk_block : ∀ y ∈ S,
      (y ∈ blockB0p S η₀ L → 0 < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (L : ℝ)) ∧
      (y ∈ blockB0m S η₀ L → -(L : ℝ) < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < 0) ∧
      (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → m ≠ 0 → m ≠ -1 → y ∈ blockBm S L m →
        (m : ℝ) * (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < ((m : ℝ) + 1) * (L : ℝ)) := by
    intro y _
    refine ⟨fun hyP => ?_, fun hyM => ?_, fun m hm1 hm2 hm0 hmneg1 hyBm => ?_⟩
    · have hyP' := (Finset.mem_filter.mp hyP).2
      have hk_eq : blockK S D η₀ L y = (blockRankP S η₀ L y : ℤ) + 1 := by simp [blockK, hyP'.1, hyP'.2]
      rw [hk_eq]
      have hrank_lt : blockRankP S η₀ L y < (blockB0p S η₀ L).card := by
        dsimp [blockRankP]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        exact lt_irrefl y (Finset.mem_filter.mp (hsub hyP)).2
      have h1 : (blockRankP S η₀ L y : ℝ) + 1 ≤ ((blockB0p S η₀ L).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hrank_lt
      have h2 : ((blockB0p S η₀ L).card : ℝ) < D * (L : ℝ) := by
        have hεL : 1 ≤ ε * (L : ℝ) := (div_le_iff₀ hε).mp hL_eps |>.trans_eq (by ring)
        nlinarith [hB0p_card]
      push_cast
      exact ⟨by positivity, (div_lt_iff₀ hDpos).mpr (by linarith)⟩
    · have hyM' := (Finset.mem_filter.mp hyM).2
      have hnotP : ¬ (η₀ < y ∧ y < (L : ℝ)) := fun h => by linarith [hyM'.2]
      have hk_eq : blockK S D η₀ L y = -((blockRankM S η₀ L y : ℤ) + 1) := by
        simp [blockK, hnotP, hyM'.1, hyM'.2]
      rw [hk_eq]
      have hrank_lt : blockRankM S η₀ L y < (blockB0m S η₀ L).card := by
        dsimp [blockRankM]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        exact lt_irrefl y (Finset.mem_filter.mp (hsub hyM)).2
      have h1 : (blockRankM S η₀ L y : ℝ) + 1 ≤ ((blockB0m S η₀ L).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hrank_lt
      have h2 : ((blockB0m S η₀ L).card : ℝ) < D * (L : ℝ) := by
        have hεL : 1 ≤ ε * (L : ℝ) := (div_le_iff₀ hε).mp hL_eps |>.trans_eq (by ring)
        nlinarith [hB0m_card]
      push_cast
      exact ⟨by rw [lt_div_iff₀ hDpos]; linarith,
        by rw [div_lt_iff₀ hDpos]; linarith [show (0 : ℝ) ≤ (blockRankM S η₀ L y : ℝ) by positivity]⟩
    · have hyBm' := (Finset.mem_filter.mp hyBm).2
      have hfl : Int.floor (y / (L : ℝ)) = m :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr hyBm'.1, (div_lt_iff₀ hLpos).mpr hyBm'.2⟩
      have hnotP : ¬ (η₀ < y ∧ y < (L : ℝ)) := fun h =>
        hm0 (hfl.symm.trans (floor_div_eq_zero_of_Ioo hLpos (by linarith [h.1]) h.2))
      have hnotM : ¬ (-(L : ℝ) ≤ y ∧ y < -η₀) := fun h =>
        hmneg1 (hfl.symm.trans (floor_div_eq_neg_one_of_Ico hLpos h.1 (by linarith [h.2])))
      have hk_eq : blockK S D η₀ L y = Int.ceil ((m : ℝ) * D * (L : ℝ)) + (blockRankB S L m y : ℤ) := by
        simp [blockK, hnotP, hnotM, hfl]
      rw [hk_eq]
      have hrank_lt : blockRankB S L m y < (blockBm S L m).card := by
        dsimp [blockRankB]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        exact lt_irrefl y (Finset.mem_filter.mp (hsub hyBm)).2
      have hcard_le := hBm_card m hm1 hm2
      have hεL : 1 ≤ ε * (L : ℝ) := (div_le_iff₀ hε).mp hL_eps |>.trans_eq (by ring)
      have hceil_ge : (m : ℝ) * D * (L : ℝ) ≤ (Int.ceil ((m : ℝ) * D * (L : ℝ)) : ℝ) := Int.le_ceil _
      have hceil_lt : (Int.ceil ((m : ℝ) * D * (L : ℝ)) : ℝ) < (m : ℝ) * D * (L : ℝ) + 1 := Int.ceil_lt_add_one _
      have hrank_le : (blockRankB S L m y : ℝ) + 1 ≤ ((blockBm S L m).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hrank_lt
      push_cast
      constructor
      · rw [le_div_iff₀ hDpos]
        have hnn : (0 : ℝ) ≤ (blockRankB S L m y : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [div_lt_iff₀ hDpos]
        nlinarith
  have hS_cases : ∀ y ∈ S, y ∈ blockB0p S η₀ L ∨ y ∈ blockB0m S η₀ L ∨
      ∃ m : ℤ, -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ) ∧ m ≠ 0 ∧ m ≠ -1 ∧ y ∈ blockBm S L m := by
    intro y hyS
    have hy_set := hS_coe ▸ Finset.mem_coe.mpr hyS
    have hy_Ico : -((C₁ : ℝ) * (L : ℝ)) ≤ y ∧ y < (C₁ : ℝ) * (L : ℝ) := hy_set.1.2
    have hy_out : y < -η₀ ∨ η₀ < y := by
      have hnot := hy_set.2
      rw [mem_Icc] at hnot; push Not at hnot
      by_cases h1 : y < -η₀
      · exact Or.inl h1
      · push Not at h1; exact Or.inr (hnot h1)
    by_cases hp : η₀ < y ∧ y < (L : ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hyS, hp⟩)
    · by_cases hm : -(L : ℝ) ≤ y ∧ y < -η₀
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hyS, hm⟩))
      · right; right
        set m : ℤ := Int.floor (y / (L : ℝ))
        have hm_le : (m : ℝ) * (L : ℝ) ≤ y := (le_div_iff₀ hLpos).mp (Int.floor_le _)
        have hm_lt : y < ((m : ℝ) + 1) * (L : ℝ) := (div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one _)
        have hm1 : -(C₁ : ℤ) ≤ m := by
          have h1 : -(C₁ : ℝ) ≤ y / (L : ℝ) := (le_div_iff₀ hLpos).mpr (by linarith)
          exact Int.le_floor.mpr (by exact_mod_cast h1)
        have hm2 : m < (C₁ : ℤ) := by
          have h1 : y / (L : ℝ) < (C₁ : ℝ) := (div_lt_iff₀ hLpos).mpr hy_Ico.2
          have h2 : (m : ℝ) < (C₁ : ℝ) := (Int.floor_le _).trans_lt h1
          exact_mod_cast h2
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0] at hm_le hm_lt; simp at hm_le hm_lt
          rcases hy_out with h | h
          · linarith
          · exact hp ⟨h, hm_lt⟩
        have hmneg1 : m ≠ -1 := by
          intro h1; rw [h1] at hm_le hm_lt; simp at hm_le hm_lt
          rcases hy_out with h | h
          · exact hm ⟨hm_le, h⟩
          · linarith
        exact ⟨m, hm1, hm2, hm0, hmneg1, Finset.mem_filter.mpr ⟨hyS, hm_le, hm_lt⟩⟩
  exact ⟨hBm_card, hB0p_card, hB0m_card, hk_block, hS_cases⟩

lemma blockK_sign_inj_pos
    {Λ : Set ℝ} {α ε D η₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hD_eq : D = α + 2 * ε)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / (4 * D))
    {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hL_D : 1 / D ≤ (L : ℝ))
    {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀)
    (hk_block : ∀ y ∈ S,
      (y ∈ blockB0p S η₀ L → 0 < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (L : ℝ)) ∧
      (y ∈ blockB0m S η₀ L → -(L : ℝ) < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < 0) ∧
      (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → m ≠ 0 → m ≠ -1 → y ∈ blockBm S L m →
        (m : ℝ) * (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < ((m : ℝ) + 1) * (L : ℝ)))
    (hS_cases : ∀ y ∈ S, y ∈ blockB0p S η₀ L ∨ y ∈ blockB0m S η₀ L ∨
      ∃ m : ℤ, -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ) ∧ m ≠ 0 ∧ m ≠ -1 ∧ y ∈ blockBm S L m) :
    (∀ y ∈ S, 0 < y * ((blockK S D η₀ L y : ℝ) / D) ∧ |y - (blockK S D η₀ L y : ℝ) / D| ≤ (L : ℝ) ∧
      -((C₁ : ℝ) * (L : ℝ)) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (C₁ : ℝ) * (L : ℝ) ∧
      (1 : ℝ) / D ≤ |(blockK S D η₀ L y : ℝ) / D|) ∧
    (∀ y ∈ S, blockK S D η₀ L y ≠ 0) ∧
    Set.InjOn (blockK S D η₀ L) (S : Set ℝ) ∧
    (∀ y ∈ S, ∀ x ∈ Icc (-η₀) η₀, 0 < (x - y) / (x - (blockK S D η₀ L y : ℝ) / D)) := by
  have hDpos : 0 < D := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith [show 0 < 1 / D by positivity]
  have hC₁_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have hCL_ge : (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) := by nlinarith
  have hk_sign : ∀ y ∈ S, 0 < y * ((blockK S D η₀ L y : ℝ) / D) ∧ |y - (blockK S D η₀ L y : ℝ) / D| ≤ (L : ℝ) ∧
      -((C₁ : ℝ) * (L : ℝ)) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (C₁ : ℝ) * (L : ℝ) ∧
      (1 : ℝ) / D ≤ |(blockK S D η₀ L y : ℝ) / D| := by
    intro y hyS
    have hblk := hk_block y hyS
    rcases hS_cases y hyS with hyP | hyM | ⟨m, hm1, hm2, hm0, hmneg1, hyBm⟩
    · have hyP' := (Finset.mem_filter.mp hyP).2
      obtain ⟨hk1, hk2⟩ := hblk.1 hyP
      have hk_ge1 : (1 : ℝ) / D ≤ (blockK S D η₀ L y : ℝ) / D := by
        have hk_eq : blockK S D η₀ L y = (blockRankP S η₀ L y : ℤ) + 1 := by simp [blockK, hyP'.1, hyP'.2]
        rw [hk_eq]; push_cast
        exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (blockRankP S η₀ L y)]) hDpos.le
      refine ⟨mul_pos (by linarith) hk1, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith, by rwa [abs_of_pos hk1]⟩
    · have hyM' := (Finset.mem_filter.mp hyM).2
      obtain ⟨hk1, hk2⟩ := hblk.2.1 hyM
      have hnotP : ¬ (η₀ < y ∧ y < (L : ℝ)) := fun h => by linarith [hyM'.2]
      have hk_le1 : (blockK S D η₀ L y : ℝ) / D ≤ -(1 / D) := by
        have hk_eq : blockK S D η₀ L y = -((blockRankM S η₀ L y : ℤ) + 1) := by
          simp [blockK, hnotP, hyM'.1, hyM'.2]
        rw [hk_eq]; push_cast; rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (blockRankM S η₀ L y)]) hDpos.le)
      refine ⟨mul_pos_of_neg_of_neg (by linarith) hk2, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith, by rw [abs_of_neg hk2]; linarith⟩
    · have hyBm' := (Finset.mem_filter.mp hyBm).2
      obtain ⟨hk1, hk2⟩ := hblk.2.2 m hm1 hm2 hm0 hmneg1 hyBm
      have hm_cases : (1 : ℤ) ≤ m ∨ m ≤ -2 := by omega
      have hpos_m : 0 < y * ((blockK S D η₀ L y : ℝ) / D) ∧ 1 / D ≤ |(blockK S D η₀ L y : ℝ) / D| := by
        rcases hm_cases with hm_pos | hm_neg
        · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hy_pos : (L : ℝ) ≤ y := by nlinarith
          have hk_pos : (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D := by nlinarith
          exact ⟨mul_pos (by linarith) (by linarith), by rw [abs_of_pos (by linarith)]; linarith⟩
        · have hmR : (m : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m + 1 ≤ -1 by omega)
          have hy_neg : y < -(L : ℝ) := by nlinarith
          have hk_neg : (blockK S D η₀ L y : ℝ) / D < -(L : ℝ) := by nlinarith
          exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith),
            by rw [abs_of_neg (by linarith)]; linarith⟩
      have hm1R : -(C₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2R : (m : ℝ) + 1 ≤ (C₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm2
      exact ⟨hpos_m.1, abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith, by nlinarith, hpos_m.2⟩
  have hk_ne_zero : ∀ y ∈ S, blockK S D η₀ L y ≠ 0 := by
    intro y hyS hk0
    have hpos := (hk_sign y hyS).1
    rw [hk0] at hpos; simp at hpos
  have hk_inj : Set.InjOn (blockK S D η₀ L) (S : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    wlog hlt : y₁ < y₂ generalizing y₁ y₂
    · exact this hy₂ hy₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hy₁S : y₁ ∈ S := Finset.mem_coe.mp hy₁
    have hy₂S : y₂ ∈ S := Finset.mem_coe.mp hy₂
    have hq_eq : (blockK S D η₀ L y₁ : ℝ) / D = (blockK S D η₀ L y₂ : ℝ) / D := by rw [heq]
    have hb1 := hk_block y₁ hy₁S
    have hb2 := hk_block y₂ hy₂S
    rcases hS_cases y₁ hy₁S with h1P | h1M | ⟨m₁, hm1a, hm1b, hm10, hm1n1, h1Bm⟩
    · rcases hS_cases y₂ hy₂S with h2P | h2M | ⟨m₂, hm2a, hm2b, hm20, hm2n1, h2Bm⟩
      · have h1P' := (Finset.mem_filter.mp h1P).2
        have h2P' := (Finset.mem_filter.mp h2P).2
        have hk1 : blockK S D η₀ L y₁ = (blockRankP S η₀ L y₁ : ℤ) + 1 := by simp [blockK, h1P'.1, h1P'.2]
        have hk2 : blockK S D η₀ L y₂ = (blockRankP S η₀ L y₂ : ℤ) + 1 := by simp [blockK, h2P'.1, h2P'.2]
        have hr_lt := rank_lt_iff_finset (blockB0p S η₀ L) h1P hlt
        simp only [hk1, hk2, blockRankP] at heq; omega
      · linarith [(hb1.1 h1P).1, (hb2.2.1 h2M).2]
      · have hk1 := hb1.1 h1P
        have hk2 := hb2.2.2 m₂ hm2a hm2b hm20 hm2n1 h2Bm
        have hm2_cases : (1 : ℤ) ≤ m₂ ∨ m₂ ≤ -2 := by omega
        rcases hm2_cases with hpos | hneg
        · have : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hpos
          nlinarith
        · have : (m₂ : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m₂ + 1 ≤ -1 by omega)
          nlinarith
    · rcases hS_cases y₂ hy₂S with h2P | h2M | ⟨m₂, hm2a, hm2b, hm20, hm2n1, h2Bm⟩
      · linarith [(hb1.2.1 h1M).2, (hb2.1 h2P).1]
      · have h1M' := (Finset.mem_filter.mp h1M).2
        have h2M' := (Finset.mem_filter.mp h2M).2
        have hnot1P : ¬ (η₀ < y₁ ∧ y₁ < (L : ℝ)) := fun h => by linarith [h1M'.2]
        have hnot2P : ¬ (η₀ < y₂ ∧ y₂ < (L : ℝ)) := fun h => by linarith [h2M'.2]
        have hk1 : blockK S D η₀ L y₁ = -((blockRankM S η₀ L y₁ : ℤ) + 1) := by
          simp [blockK, hnot1P, h1M'.1, h1M'.2]
        have hk2 : blockK S D η₀ L y₂ = -((blockRankM S η₀ L y₂ : ℤ) + 1) := by
          simp [blockK, hnot2P, h2M'.1, h2M'.2]
        have hr_lt := rank_gt_iff_finset (blockB0m S η₀ L) h2M hlt
        simp only [hk1, hk2, blockRankM] at heq; omega
      · have hk1 := hb1.2.1 h1M
        have hk2 := hb2.2.2 m₂ hm2a hm2b hm20 hm2n1 h2Bm
        have hm2_cases : (1 : ℤ) ≤ m₂ ∨ m₂ ≤ -2 := by omega
        rcases hm2_cases with hpos | hneg
        · have : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hpos
          nlinarith
        · have : (m₂ : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m₂ + 1 ≤ -1 by omega)
          nlinarith
    · rcases hS_cases y₂ hy₂S with h2P | h2M | ⟨m₂, hm2a, hm2b, hm20, hm2n1, h2Bm⟩
      · have hk1 := hb1.2.2 m₁ hm1a hm1b hm10 hm1n1 h1Bm
        have hk2 := hb2.1 h2P
        have hm1_cases : (1 : ℤ) ≤ m₁ ∨ m₁ ≤ -2 := by omega
        rcases hm1_cases with hpos | hneg
        · have : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hpos
          nlinarith
        · have : (m₁ : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m₁ + 1 ≤ -1 by omega)
          nlinarith
      · have hk1 := hb1.2.2 m₁ hm1a hm1b hm10 hm1n1 h1Bm
        have hk2 := hb2.2.1 h2M
        have hm1_cases : (1 : ℤ) ≤ m₁ ∨ m₁ ≤ -2 := by omega
        rcases hm1_cases with hpos | hneg
        · have : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hpos
          nlinarith
        · have : (m₁ : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m₁ + 1 ≤ -1 by omega)
          nlinarith
      · have hk1 := hb1.2.2 m₁ hm1a hm1b hm10 hm1n1 h1Bm
        have hk2 := hb2.2.2 m₂ hm2a hm2b hm20 hm2n1 h2Bm
        have hm_eq : m₁ = m₂ := by
          have h1 : m₁ < m₂ + 1 := by exact_mod_cast (show (m₁ : ℝ) < (m₂ : ℝ) + 1 by nlinarith)
          have h2 : m₂ < m₁ + 1 := by exact_mod_cast (show (m₂ : ℝ) < (m₁ : ℝ) + 1 by nlinarith)
          omega
        subst hm_eq
        have h1Bm' := (Finset.mem_filter.mp h1Bm).2
        have h2Bm' := (Finset.mem_filter.mp h2Bm).2
        have hfl1 : Int.floor (y₁ / (L : ℝ)) = m₁ :=
          Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h1Bm'.1, (div_lt_iff₀ hLpos).mpr h1Bm'.2⟩
        have hfl2 : Int.floor (y₂ / (L : ℝ)) = m₁ :=
          Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h2Bm'.1, (div_lt_iff₀ hLpos).mpr h2Bm'.2⟩
        have hnot1P : ¬ (η₀ < y₁ ∧ y₁ < (L : ℝ)) := fun h =>
          hm10 (hfl1.symm.trans (floor_div_eq_zero_of_Ioo hLpos (by linarith [h.1]) h.2))
        have hnot1M : ¬ (-(L : ℝ) ≤ y₁ ∧ y₁ < -η₀) := fun h =>
          hm1n1 (hfl1.symm.trans (floor_div_eq_neg_one_of_Ico hLpos h.1 (by linarith [h.2])))
        have hnot2P : ¬ (η₀ < y₂ ∧ y₂ < (L : ℝ)) := fun h =>
          hm10 (hfl2.symm.trans (floor_div_eq_zero_of_Ioo hLpos (by linarith [h.1]) h.2))
        have hnot2M : ¬ (-(L : ℝ) ≤ y₂ ∧ y₂ < -η₀) := fun h =>
          hm1n1 (hfl2.symm.trans (floor_div_eq_neg_one_of_Ico hLpos h.1 (by linarith [h.2])))
        have hkeq1 : blockK S D η₀ L y₁ = Int.ceil ((m₁ : ℝ) * D * (L : ℝ)) + (blockRankB S L m₁ y₁ : ℤ) := by
          simp [blockK, hnot1P, hnot1M, hfl1]
        have hkeq2 : blockK S D η₀ L y₂ = Int.ceil ((m₁ : ℝ) * D * (L : ℝ)) + (blockRankB S L m₁ y₂ : ℤ) := by
          simp [blockK, hnot2P, hnot2M, hfl2]
        have hr_lt := rank_lt_iff_finset (blockBm S L m₁) h1Bm hlt
        simp only [hkeq1, hkeq2, blockRankB] at heq; omega
  have hpos_core : ∀ y ∈ S, ∀ x ∈ Icc (-η₀) η₀, 0 < (x - y) / (x - (blockK S D η₀ L y : ℝ) / D) := by
    intro y hyS x hx
    have hy_set := hS_coe ▸ Finset.mem_coe.mpr hyS
    have hsign := (hk_sign y hyS).1
    have hge_q := (hk_sign y hyS).2.2.2.2
    have hη_lt_q : η₀ < |(blockK S D η₀ L y : ℝ) / D| := by
      have : 1 / (4 * D) < 1 / D := by rw [div_lt_div_iff₀ (by positivity) hDpos]; linarith
      linarith
    have hy_out : y < -η₀ ∨ η₀ < y := by
      have hnot := hy_set.2; rw [mem_Icc] at hnot; push Not at hnot
      by_cases h1 : y < -η₀; exact Or.inl h1; push Not at h1; exact Or.inr (hnot h1)
    rcases hy_out with hy_neg | hy_pos
    · have hq_neg : (blockK S D η₀ L y : ℝ) / D < 0 := by nlinarith
      have hq_lt : (blockK S D η₀ L y : ℝ) / D < -η₀ := by rw [abs_of_neg hq_neg] at hη_lt_q; linarith
      exact div_pos (by linarith [hx.1]) (by linarith [hx.1])
    · have hq_pos : 0 < (blockK S D η₀ L y : ℝ) / D := by nlinarith
      have hq_gt : η₀ < (blockK S D η₀ L y : ℝ) / D := by rw [abs_of_pos hq_pos] at hη_lt_q; linarith
      exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  exact ⟨hk_sign, hk_ne_zero, hk_inj, hpos_core⟩

/-! ### Step 2: Lower Bound at `0` (`eq:Ftilde-lower`) -/

private lemma blockK_lower_B0p
    {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hDpos : 0 < D) (hη₀_pos : 0 < η₀) {C₁ L : ℕ} {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀)
    (hB0p_card : ((blockB0p S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hterm_pos : ∀ y ∈ S, 0 < (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) :
    let κ₀ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
    let κ₁ := min 1 (D / (2 * (M : ℝ) + 1))
    κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ)) ≤
      ∏ y ∈ blockB0p S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
  intro κ₀ κ₁
  have hκ₀_pos : 0 < κ₀ := lt_min zero_lt_one (by positivity)
  have hκ₀_le1 : κ₀ ≤ 1 := min_le_left _ _
  have hκ₁_pos : 0 < κ₁ := lt_min zero_lt_one (by positivity)
  have hκ₁_le1 : κ₁ ≤ 1 := min_le_left _ _
  have hpt : ∀ y ∈ blockB0p S η₀ L,
      (if blockRankP S η₀ L y < 2 * M then κ₀ else κ₁) ≤
        (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
    intro y hyP
    have hyP' := (Finset.mem_filter.mp hyP).2
    have hk_eq : blockK S D η₀ L y = (blockRankP S η₀ L y : ℤ) + 1 := by simp [blockK, hyP'.1, hyP'.2]
    have heq_rat : (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) =
        y * D / ((blockRankP S η₀ L y : ℝ) + 1) := by
      rw [hk_eq, zero_sub, zero_sub, neg_div_neg_eq]; push_cast; field_simp [hDpos.ne']
    rw [heq_rat]
    split_ifs with hrlt
    · have hrle : (blockRankP S η₀ L y : ℝ) + 1 ≤ 2 * (M : ℝ) + 1 := by
        exact_mod_cast (show blockRankP S η₀ L y + 1 ≤ 2 * M + 1 by omega)
      calc κ₀ ≤ η₀ * D / (2 * (M : ℝ) + 1) := min_le_right _ _
        _ ≤ y * D / ((blockRankP S η₀ L y : ℝ) + 1) :=
            div_le_div₀ (mul_nonneg (by linarith [hyP'.1]) hDpos.le)
              (mul_le_mul_of_nonneg_right hyP'.1.le hDpos.le) (by positivity) hrle
    · push Not at hrlt
      have hsub_y : ((blockB0p S η₀ L).filter (fun z => z < y) : Set ℝ) ⊆ Λ ∩ Ico 0 (0 + y) := by
        intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have hzS := hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hz'.1).1
        have hzP := (Finset.mem_filter.mp hz'.1).2
        exact ⟨hzS.1.1, by linarith, by linarith [hz'.2]⟩
      have hcard_y : (blockRankP S η₀ L y : ℝ) ≤ (M : ℝ) * (y + 1) := by
        have h1 : blockRankP S η₀ L y ≤ (Λ ∩ Ico 0 (0 + y)).ncard := by
          dsimp [blockRankP]
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub_y (BoundedDensity1D.finite_Ico hM 0 (0 + y))
        exact (Nat.cast_le.mpr h1).trans (BoundedDensity1D.ncard_Ico_le_real hM 0 y (by linarith))
      have hM_pos : 0 < M := by
        have hyS := hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hyP).1
        have h1 : 1 ≤ (Λ ∩ Ico y (y + 1)).ncard :=
          Set.ncard_pos (hM y).1 |>.mpr ⟨y, hyS.1.1, le_rfl, by linarith⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (hM y).2)
      have hMy_ge : (blockRankP S η₀ L y : ℝ) + 1 ≤ (2 * (M : ℝ) + 1) * y := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
        have hr2M : 2 * (M : ℝ) ≤ (blockRankP S η₀ L y : ℝ) := by exact_mod_cast hrlt
        have hy_ge1 : 1 ≤ y := by nlinarith
        nlinarith
      calc κ₁ ≤ D / (2 * (M : ℝ) + 1) := min_le_right _ _
        _ ≤ y * D / ((blockRankP S η₀ L y : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  set Low := (blockB0p S η₀ L).filter (fun y => blockRankP S η₀ L y < 2 * M)
  set High := (blockB0p S η₀ L).filter (fun y => ¬ blockRankP S η₀ L y < 2 * M)
  have hLow_card : Low.card ≤ 2 * M := by
    have hinj_r : Set.InjOn (blockRankP S η₀ L) (Low : Set ℝ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ blockB0p S η₀ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).1
      have h2 : y₂ ∈ blockB0p S η₀ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := rank_lt_iff_finset (blockB0p S η₀ L) h1 hlt; dsimp [blockRankP] at heq; omega
      · have := rank_lt_iff_finset (blockB0p S η₀ L) h2 hgt; dsimp [blockRankP] at heq; omega
    have himg : Low.image (blockRankP S η₀ L) ⊆ Finset.range (2 * M) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨y, hy, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    calc Low.card = (Low.image (blockRankP S η₀ L)).card := (Finset.card_image_of_injOn hinj_r).symm
      _ ≤ (Finset.range (2 * M)).card := Finset.card_le_card himg
      _ = 2 * M := Finset.card_range _
  have hHigh_card : (High.card : ℝ) ≤ (α + ε) * (L : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hB0p_card
  have hκ₀_pow : κ₀ ^ (2 * M) ≤ κ₀ ^ Low.card := pow_le_pow_of_le_one hκ₀_pos.le hκ₀_le1 hLow_card
  have hκ₁_pow : κ₁ ^ ((α + ε) * (L : ℝ)) ≤ κ₁ ^ High.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hκ₁_pos hκ₁_le1 hHigh_card
  have hsplit : blockB0p S η₀ L = Low ∪ High := by
    ext y; simp only [Low, High, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Low High := Finset.disjoint_left.mpr fun y h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  calc κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ))
      ≤ κ₀ ^ Low.card * κ₁ ^ High.card :=
        mul_le_mul hκ₀_pow hκ₁_pow (Real.rpow_nonneg hκ₁_pos.le _) (pow_nonneg hκ₀_pos.le _)
    _ = (∏ _y ∈ Low, κ₀) * (∏ _y ∈ High, κ₁) := by simp
    _ ≤ (∏ y ∈ Low, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) *
          (∏ y ∈ High, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) := by
        apply mul_le_mul
        · refine finset_prod_le_prod_real (fun _ _ => hκ₀_pos.le) fun y hy => ?_
          have h1 := hpt y (Finset.mem_filter.mp hy).1
          simp only [(Finset.mem_filter.mp hy).2, ↓reduceIte] at h1
          exact h1
        · refine finset_prod_le_prod_real (fun _ _ => hκ₁_pos.le) fun y hy => ?_
          have h1 := hpt y (Finset.mem_filter.mp hy).1
          rwa [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_filter.mp hy).2)] at h1
        · exact Finset.prod_nonneg fun _ _ => hκ₁_pos.le
        · exact Finset.prod_nonneg fun y hy =>
            (hterm_pos y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).le
    _ = ∏ y ∈ blockB0p S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
        rw [← Finset.prod_union hdisj, ← hsplit]

private lemma blockK_lower_B0m
    {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hDpos : 0 < D) (hη₀_pos : 0 < η₀) {C₁ L : ℕ} {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀)
    (hB0m_card : ((blockB0m S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hterm_pos : ∀ y ∈ S, 0 < (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) :
    let κ₀ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
    let κ₁ := min 1 (D / (2 * (M : ℝ) + 1))
    κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ)) ≤
      ∏ y ∈ blockB0m S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
  intro κ₀ κ₁
  have hκ₀_pos : 0 < κ₀ := lt_min zero_lt_one (by positivity)
  have hκ₀_le1 : κ₀ ≤ 1 := min_le_left _ _
  have hκ₁_pos : 0 < κ₁ := lt_min zero_lt_one (by positivity)
  have hκ₁_le1 : κ₁ ≤ 1 := min_le_left _ _
  have hpt : ∀ y ∈ blockB0m S η₀ L,
      (if blockRankM S η₀ L y < 2 * M then κ₀ else κ₁) ≤
        (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
    intro y hyM
    have hyM' := (Finset.mem_filter.mp hyM).2
    have hnotP : ¬ (η₀ < y ∧ y < (L : ℝ)) := fun h => by linarith [hyM'.2]
    have hk_eq : blockK S D η₀ L y = -((blockRankM S η₀ L y : ℤ) + 1) := by
      simp [blockK, hnotP, hyM'.1, hyM'.2]
    have heq_rat : (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) =
        (-y) * D / ((blockRankM S η₀ L y : ℝ) + 1) := by
      rw [hk_eq, zero_sub, zero_sub, neg_div_neg_eq]; push_cast; field_simp [hDpos.ne']
    rw [heq_rat]
    split_ifs with hrlt
    · have hrle : (blockRankM S η₀ L y : ℝ) + 1 ≤ 2 * (M : ℝ) + 1 := by
        exact_mod_cast (show blockRankM S η₀ L y + 1 ≤ 2 * M + 1 by omega)
      calc κ₀ ≤ η₀ * D / (2 * (M : ℝ) + 1) := min_le_right _ _
        _ ≤ (-y) * D / ((blockRankM S η₀ L y : ℝ) + 1) :=
            div_le_div₀ (mul_nonneg (by linarith [hyM'.2]) hDpos.le)
              (mul_le_mul_of_nonneg_right (by linarith [hyM'.2]) hDpos.le) (by positivity) hrle
    · push Not at hrlt
      have hsub_y : ((blockB0m S η₀ L).filter (fun z => y < z) : Set ℝ) ⊆ Λ ∩ Ico y (y + (-y)) := by
        intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have hzS := hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hz'.1).1
        have hzM := (Finset.mem_filter.mp hz'.1).2
        exact ⟨hzS.1.1, hz'.2.le, by linarith [hzM.2]⟩
      have hcard_y : (blockRankM S η₀ L y : ℝ) ≤ (M : ℝ) * ((-y) + 1) := by
        have h1 : blockRankM S η₀ L y ≤ (Λ ∩ Ico y (y + (-y))).ncard := by
          dsimp [blockRankM]
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub_y (BoundedDensity1D.finite_Ico hM y (y + (-y)))
        exact (Nat.cast_le.mpr h1).trans (BoundedDensity1D.ncard_Ico_le_real hM y (-y) (by linarith))
      have hM_pos : 0 < M := by
        have hyS := hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hyM).1
        have h1 : 1 ≤ (Λ ∩ Ico y (y + 1)).ncard :=
          Set.ncard_pos (hM y).1 |>.mpr ⟨y, hyS.1.1, le_rfl, by linarith⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (hM y).2)
      have hMy_ge : (blockRankM S η₀ L y : ℝ) + 1 ≤ (2 * (M : ℝ) + 1) * (-y) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
        have hr2M : 2 * (M : ℝ) ≤ (blockRankM S η₀ L y : ℝ) := by exact_mod_cast hrlt
        have hy_ge1 : 1 ≤ -y := by nlinarith
        nlinarith
      calc κ₁ ≤ D / (2 * (M : ℝ) + 1) := min_le_right _ _
        _ ≤ (-y) * D / ((blockRankM S η₀ L y : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  set Low := (blockB0m S η₀ L).filter (fun y => blockRankM S η₀ L y < 2 * M)
  set High := (blockB0m S η₀ L).filter (fun y => ¬ blockRankM S η₀ L y < 2 * M)
  have hLow_card : Low.card ≤ 2 * M := by
    have hinj_r : Set.InjOn (blockRankM S η₀ L) (Low : Set ℝ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ blockB0m S η₀ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).1
      have h2 : y₂ ∈ blockB0m S η₀ L := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := rank_gt_iff_finset (blockB0m S η₀ L) h2 hlt; dsimp [blockRankM] at heq; omega
      · have := rank_gt_iff_finset (blockB0m S η₀ L) h1 hgt; dsimp [blockRankM] at heq; omega
    have himg : Low.image (blockRankM S η₀ L) ⊆ Finset.range (2 * M) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨y, hy, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    calc Low.card = (Low.image (blockRankM S η₀ L)).card := (Finset.card_image_of_injOn hinj_r).symm
      _ ≤ (Finset.range (2 * M)).card := Finset.card_le_card himg
      _ = 2 * M := Finset.card_range _
  have hHigh_card : (High.card : ℝ) ≤ (α + ε) * (L : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hB0m_card
  have hκ₀_pow : κ₀ ^ (2 * M) ≤ κ₀ ^ Low.card := pow_le_pow_of_le_one hκ₀_pos.le hκ₀_le1 hLow_card
  have hκ₁_pow : κ₁ ^ ((α + ε) * (L : ℝ)) ≤ κ₁ ^ High.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hκ₁_pos hκ₁_le1 hHigh_card
  have hsplit : blockB0m S η₀ L = Low ∪ High := by
    ext y; simp only [Low, High, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Low High := Finset.disjoint_left.mpr fun y h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  calc κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ))
      ≤ κ₀ ^ Low.card * κ₁ ^ High.card :=
        mul_le_mul hκ₀_pow hκ₁_pow (Real.rpow_nonneg hκ₁_pos.le _) (pow_nonneg hκ₀_pos.le _)
    _ = (∏ _y ∈ Low, κ₀) * (∏ _y ∈ High, κ₁) := by simp
    _ ≤ (∏ y ∈ Low, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) *
          (∏ y ∈ High, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) := by
        apply mul_le_mul
        · refine finset_prod_le_prod_real (fun _ _ => hκ₀_pos.le) fun y hy => ?_
          have h1 := hpt y (Finset.mem_filter.mp hy).1
          simp only [(Finset.mem_filter.mp hy).2, ↓reduceIte] at h1
          exact h1
        · refine finset_prod_le_prod_real (fun _ _ => hκ₁_pos.le) fun y hy => ?_
          have h1 := hpt y (Finset.mem_filter.mp hy).1
          rwa [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_filter.mp hy).2)] at h1
        · exact Finset.prod_nonneg fun _ _ => hκ₁_pos.le
        · exact Finset.prod_nonneg fun y hy =>
            (hterm_pos y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).le
    _ = ∏ y ∈ blockB0m S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
        rw [← Finset.prod_union hdisj, ← hsplit]

lemma blockK_lower_bound_zero
    {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hDpos : 0 < D) (hη₀_pos : 0 < η₀)
    {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hLpos : (0 : ℝ) < (L : ℝ)) {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀)
    (hBm_card : ∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → ((blockBm S L m).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hB0p_card : ((blockB0p S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hB0m_card : ((blockB0m S η₀ L).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hk_block : ∀ y ∈ S,
      (y ∈ blockB0p S η₀ L → 0 < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (L : ℝ)) ∧
      (y ∈ blockB0m S η₀ L → -(L : ℝ) < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < 0) ∧
      (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → m ≠ 0 → m ≠ -1 → y ∈ blockBm S L m →
        (m : ℝ) * (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < ((m : ℝ) + 1) * (L : ℝ)))
    (hS_cases : ∀ y ∈ S, y ∈ blockB0p S η₀ L ∨ y ∈ blockB0m S η₀ L ∨
      ∃ m : ℤ, -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ) ∧ m ≠ 0 ∧ m ≠ -1 ∧ y ∈ blockBm S L m)
    (hterm_pos : ∀ y ∈ S, 0 < (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) :
    let κ₀ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
    let κ₁ := min 1 (D / (2 * (M : ℝ) + 1))
    let A₁ := 2 * (α + ε) * Real.log (1 / κ₁)
    κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤
      ∏ y ∈ S, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
  intro κ₀ κ₁ A₁
  have hC₁pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (show 0 < C₁ by omega)
  have hκ₀_pos : 0 < κ₀ := lt_min zero_lt_one (by positivity)
  have hκ₁_pos : 0 < κ₁ := lt_min zero_lt_one (by positivity)
  set PosIdx : Finset ℤ := Finset.Icc 1 ((C₁ : ℤ) - 1)
  set NegIdx : Finset ℤ := Finset.Icc (-(C₁ : ℤ)) (-2)
  have hPart : S = blockB0p S η₀ L ∪ blockB0m S η₀ L ∪
      (PosIdx.biUnion (blockBm S L)) ∪ (NegIdx.biUnion (blockBm S L)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_biUnion, PosIdx, NegIdx, Finset.mem_Icc]
    constructor
    · intro hyS
      rcases hS_cases y hyS with hP | hM' | ⟨m, hm1, hm2, hm0, hmneg1, hBm⟩
      · exact Or.inl (Or.inl (Or.inl hP))
      · exact Or.inl (Or.inl (Or.inr hM'))
      · have : 1 ≤ m ∨ m ≤ -2 := by omega
        rcases this with hp | hn
        · exact Or.inl (Or.inr ⟨m, ⟨hp, by omega⟩, hBm⟩)
        · exact Or.inr ⟨m, ⟨hm1, hn⟩, hBm⟩
    · rintro (((hP | hM') | ⟨m, _, hBm⟩) | ⟨m, _, hBm⟩)
      · exact (Finset.mem_filter.mp hP).1
      · exact (Finset.mem_filter.mp hM').1
      · exact (Finset.mem_filter.mp hBm).1
      · exact (Finset.mem_filter.mp hBm).1
  have hDisj_Bm : ∀ m₁ m₂ : ℤ, m₁ ≠ m₂ → Disjoint (blockBm S L m₁) (blockBm S L m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (Finset.mem_filter.mp hy1).2
    have h2 := (Finset.mem_filter.mp hy2).2
    have hfl1 : Int.floor (y / (L : ℝ)) = m₁ :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h1.1, (div_lt_iff₀ hLpos).mpr h1.2⟩
    have hfl2 : Int.floor (y / (L : ℝ)) = m₂ :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h2.1, (div_lt_iff₀ hLpos).mpr h2.2⟩
    exact hne (hfl1.symm.trans hfl2)
  have hProd_split : (∏ y ∈ S, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) =
      (∏ y ∈ blockB0p S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) *
      (∏ y ∈ blockB0m S η₀ L, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) *
      (∏ m ∈ PosIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) *
      (∏ m ∈ NegIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)) := by
    let gTerm : ℝ → ℝ := fun y => (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D)
    change (∏ y ∈ S, gTerm y) =
      (∏ y ∈ blockB0p S η₀ L, gTerm y) * (∏ y ∈ blockB0m S η₀ L, gTerm y) *
      (∏ m ∈ PosIdx, ∏ y ∈ blockBm S L m, gTerm y) * (∏ m ∈ NegIdx, ∏ y ∈ blockBm S L m, gTerm y)
    conv_lhs => rw [hPart]
    have hd1 : Disjoint (blockB0p S η₀ L) (blockB0m S η₀ L) := Finset.disjoint_left.mpr fun y h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.2]
    have hd2 : Disjoint (blockB0p S η₀ L ∪ blockB0m S η₀ L) (PosIdx.biUnion (blockBm S L)) :=
      Finset.disjoint_left.mpr fun y h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨m, hm, hBm⟩
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hy_ge : (L : ℝ) ≤ y := by nlinarith [(Finset.mem_filter.mp hBm).2.1]
        rcases Finset.mem_union.mp h1 with hP | hM'
        · linarith [(Finset.mem_filter.mp hP).2.2]
        · linarith [(Finset.mem_filter.mp hM').2.2]
    have hd3 : Disjoint (blockB0p S η₀ L ∪ blockB0m S η₀ L ∪ PosIdx.biUnion (blockBm S L))
        (NegIdx.biUnion (blockBm S L)) := Finset.disjoint_left.mpr fun y h1 h2 => by
      rcases Finset.mem_biUnion.mp h2 with ⟨m, hm, hBm⟩
      have hm2 : (m : ℝ) + 1 ≤ -1 := by
        exact_mod_cast (show m + 1 ≤ -1 by have := (Finset.mem_Icc.mp hm).2; omega)
      have hy_lt : y < -(L : ℝ) := by nlinarith [(Finset.mem_filter.mp hBm).2.2]
      rcases Finset.mem_union.mp h1 with hPM | hPos
      · rcases Finset.mem_union.mp hPM with hP | hM'
        · linarith [(Finset.mem_filter.mp hP).2.1]
        · linarith [(Finset.mem_filter.mp hM').2.1]
      · rcases Finset.mem_biUnion.mp hPos with ⟨m', hm', hBm'⟩
        have : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm').1
        nlinarith [(Finset.mem_filter.mp hBm').2.1]
    rw [Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1,
      Finset.prod_biUnion (fun m₁ _ m₂ _ hne => hDisj_Bm m₁ m₂ hne),
      Finset.prod_biUnion (fun m₁ _ m₂ _ hne => hDisj_Bm m₁ m₂ hne)]
  have hB0p_prod := blockK_lower_B0p hM hDpos hη₀_pos hS_coe hB0p_card hterm_pos
  have hB0m_prod := blockK_lower_B0m hM hDpos hη₀_pos hS_coe hB0m_card hterm_pos
  have hTele : (∏ n ∈ Finset.Icc 1 (C₁ - 1), ((n : ℝ) / ((n : ℝ) + 1))) = (1 : ℝ) / (C₁ : ℝ) := by
    have hind : ∀ N : ℕ, 1 ≤ N → (∏ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) / ((n : ℝ) + 1))) = 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsub : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        simp only [Nat.add_sub_cancel]
        rw [hsub, Finset.prod_insert hnot, ih]
        have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        push_cast; field_simp [hmpos]
    exact hind C₁ (by omega)
  have hPos_prod : ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) ≤
      ∏ m ∈ PosIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
    have hblock_m : ∀ m ∈ PosIdx, ((m : ℝ) / ((m : ℝ) + 1)) ^ ((α + ε) * (L : ℝ)) ≤
        ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
      intro m hm
      have hm1 : (1 : ℤ) ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m < (C₁ : ℤ) := by have := (Finset.mem_Icc.mp hm).2; omega
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℤ) < m by omega)
      have hrat_pos : 0 < (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hrat_le1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcard := hBm_card m (by omega) hm2
      calc ((m : ℝ) / ((m : ℝ) + 1)) ^ ((α + ε) * (L : ℝ))
          ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ (blockBm S L m).card := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hcard
        _ = ∏ _y ∈ blockBm S L m, ((m : ℝ) / ((m : ℝ) + 1)) := (Finset.prod_const _).symm
        _ ≤ ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
            refine finset_prod_le_prod_real (fun _ _ => hrat_pos.le) fun y hy => ?_
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hyB := (Finset.mem_filter.mp hy).2
            have hkb := (hk_block y hyS).2.2 m (by omega) hm2 (by omega) (by omega) hy
            have hnum : (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) = y / ((blockK S D η₀ L y : ℝ) / D) := by ring
            rw [hnum]
            calc (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) * (L : ℝ)) / (((m : ℝ) + 1) * (L : ℝ)) := by
                  field_simp [hLpos.ne']
              _ ≤ y / ((blockK S D η₀ L y : ℝ) / D) :=
                  div_le_div₀ (by nlinarith) hyB.1 (by nlinarith) hkb.2.le
    calc ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ))
        = (∏ n ∈ Finset.Icc 1 (C₁ - 1), ((n : ℝ) / ((n : ℝ) + 1))) ^ ((α + ε) * (L : ℝ)) := by rw [hTele]
      _ = ∏ n ∈ Finset.Icc 1 (C₁ - 1), ((n : ℝ) / ((n : ℝ) + 1)) ^ ((α + ε) * (L : ℝ)) :=
          (Real.finsetProd_rpow (Finset.Icc 1 (C₁ - 1)) (fun n => (n : ℝ) / ((n : ℝ) + 1))
            (fun n hn => by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              positivity) ((α + ε) * (L : ℝ))).symm
      _ = ∏ m ∈ PosIdx, ((m : ℝ) / ((m : ℝ) + 1)) ^ ((α + ε) * (L : ℝ)) := by
          refine Finset.prod_bij (fun n _ => (n : ℤ)) (fun n hn => ?_) (fun _ _ _ _ h => by exact_mod_cast h)
            (fun m hm => ?_) (fun n _ => by push_cast; rfl)
          · simp only [PosIdx, Finset.mem_Icc] at hn ⊢; omega
          · simp only [PosIdx, Finset.mem_Icc] at hm
            exact ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      _ ≤ ∏ m ∈ PosIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) :=
          finset_prod_le_prod_real (fun m hm => Real.rpow_nonneg (by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            positivity) _) hblock_m
  have hNeg_prod : ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) ≤
      ∏ m ∈ NegIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
    have hblock_m : ∀ m ∈ NegIdx, (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ)) ^ ((α + ε) * (L : ℝ)) ≤
        ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
      intro m hm
      have hm1 : -(C₁ : ℤ) ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ -2 := (Finset.mem_Icc.mp hm).2
      have hn1 : (1 : ℝ) ≤ ((-m - 1 : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -m - 1 by omega)
      have hn2 : (2 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ -m by omega)
      have hrat_pos : 0 < ((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ) := by positivity
      have hrat_le1 : ((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; push_cast; linarith
      have hcard := hBm_card m hm1 (by omega)
      calc (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ)) ^ ((α + ε) * (L : ℝ))
          ≤ (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ)) ^ (blockBm S L m).card := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hcard
        _ = ∏ _y ∈ blockBm S L m, (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ)) := (Finset.prod_const _).symm
        _ ≤ ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) := by
            refine finset_prod_le_prod_real (fun _ _ => hrat_pos.le) fun y hy => ?_
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hyB := (Finset.mem_filter.mp hy).2
            have hkb := (hk_block y hyS).2.2 m hm1 (by omega) (by omega) (by omega) hy
            have hnum : (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) =
                (-y) / (-((blockK S D η₀ L y : ℝ) / D)) := by ring
            rw [hnum]
            have hnum_ge : ((-m - 1 : ℤ) : ℝ) * (L : ℝ) ≤ -y := by push_cast; linarith [hyB.2]
            have hden_le : -((blockK S D η₀ L y : ℝ) / D) ≤ ((-m : ℤ) : ℝ) * (L : ℝ) := by
              push_cast; linarith [hkb.1]
            have hden_pos : 0 < -((blockK S D η₀ L y : ℝ) / D) := by
              have : (m : ℝ) + 1 ≤ -1 := by exact_mod_cast (show m + 1 ≤ -1 by omega)
              nlinarith [hkb.2]
            have hny_nn : 0 ≤ -y := by
              have : 0 ≤ ((-m - 1 : ℤ) : ℝ) * (L : ℝ) := by positivity
              linarith
            calc (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ))
                = (((-m - 1 : ℤ) : ℝ) * (L : ℝ)) / (((-m : ℤ) : ℝ) * (L : ℝ)) := by field_simp [hLpos.ne']
              _ ≤ (-y) / (-((blockK S D η₀ L y : ℝ) / D)) := div_le_div₀ hny_nn hnum_ge hden_pos hden_le
    calc ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ))
        = (∏ n ∈ Finset.Icc 1 (C₁ - 1), ((n : ℝ) / ((n : ℝ) + 1))) ^ ((α + ε) * (L : ℝ)) := by rw [hTele]
      _ = ∏ n ∈ Finset.Icc 1 (C₁ - 1), ((n : ℝ) / ((n : ℝ) + 1)) ^ ((α + ε) * (L : ℝ)) :=
          (Real.finsetProd_rpow (Finset.Icc 1 (C₁ - 1)) (fun n => (n : ℝ) / ((n : ℝ) + 1))
            (fun n hn => by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              positivity) ((α + ε) * (L : ℝ))).symm
      _ = ∏ m ∈ NegIdx, (((-m - 1 : ℤ) : ℝ) / ((-m : ℤ) : ℝ)) ^ ((α + ε) * (L : ℝ)) := by
          refine Finset.prod_bij (fun n _ => -((n : ℤ) + 1)) (fun n hn => ?_) (fun _ _ _ _ h => by omega)
            (fun m hm => ?_) (fun n _ => by congr 1; push_cast; ring)
          · simp only [NegIdx, Finset.mem_Icc] at hn ⊢; omega
          · simp only [NegIdx, Finset.mem_Icc] at hm
            exact ⟨(-m - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      _ ≤ ∏ m ∈ NegIdx, ∏ y ∈ blockBm S L m, (0 - y) / (0 - (blockK S D η₀ L y : ℝ) / D) :=
          finset_prod_le_prod_real (fun m hm => Real.rpow_nonneg (by
            have hm2 : m ≤ -2 := (Finset.mem_Icc.mp hm).2
            have h1 : (1 : ℝ) ≤ ((-m - 1 : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -m - 1 by omega)
            have h2 : (2 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ -m by omega)
            positivity) _) hblock_m
  rw [hProd_split]
  have hRHS_eq : κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) =
      (κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ))) * (κ₀ ^ (2 * M) * κ₁ ^ ((α + ε) * (L : ℝ))) *
      ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) * ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) := by
    have hκ0_4M : κ₀ ^ (4 * M) = κ₀ ^ (2 * M) * κ₀ ^ (2 * M) := by rw [← pow_add]; congr 1; omega
    have hκ1_rpow : κ₁ ^ ((α + ε) * (L : ℝ)) * κ₁ ^ ((α + ε) * (L : ℝ)) =
        Real.exp (-A₁ * (L : ℝ)) := by
      dsimp only [A₁]
      rw [← Real.rpow_add hκ₁_pos, Real.rpow_def_of_pos hκ₁_pos, Real.log_div one_ne_zero hκ₁_pos.ne',
        Real.log_one, zero_sub]
      congr 1; ring
    have hC1_rpow : ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) * ((1 : ℝ) / (C₁ : ℝ)) ^ ((α + ε) * (L : ℝ)) =
        Real.exp (-(2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ))) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 / (C₁ : ℝ)),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / (C₁ : ℝ)),
        Real.log_div one_ne_zero hC₁pos.ne', Real.log_one, zero_sub]
      congr 1; ring
    rw [hκ0_4M, sub_eq_add_neg, Real.exp_add, ← hκ1_rpow, ← hC1_rpow]
    ring
  rw [hRHS_eq]
  refine mul_le_mul
    (mul_le_mul
      (mul_le_mul hB0p_prod hB0m_prod (by positivity)
        (Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le))
      hPos_prod (by positivity)
      (mul_nonneg (Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le)
        (Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le)))
    hNeg_prod (by positivity)
    (mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le)
        (Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le))
      (Finset.prod_nonneg fun m _ =>
        Finset.prod_nonneg fun y hy => (hterm_pos y (Finset.mem_filter.mp hy).1).le))

/-! ### Step 3: Exterior Upper Bound (`eq:Ftilde-upper`), Close + Near and Far -/

private lemma blockK_upper_close_and_near
    {D : ℝ} (hDpos : 0 < D) {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hL_D : 1 / D ≤ (L : ℝ))
    {S : Finset ℝ} {k : ℝ → ℤ}
    (hk_sign : ∀ y ∈ S, 0 < y * ((k y : ℝ) / D) ∧ |y - (k y : ℝ) / D| ≤ (L : ℝ) ∧
      -((C₁ : ℝ) * (L : ℝ)) ≤ (k y : ℝ) / D ∧ (k y : ℝ) / D < (C₁ : ℝ) * (L : ℝ) ∧
      (1 : ℝ) / D ≤ |(k y : ℝ) / D|)
    (hk_inj : Set.InjOn k (S : Set ℝ))
    {x : ℝ} (hx_ge : (C₁ : ℝ) * (L : ℝ) ≤ |x|) (hx_ne : ∀ y ∈ S, x ≠ (k y : ℝ) / D) :
    let q : ℝ → ℝ := fun y => (k y : ℝ) / D
    let S_close : Finset ℝ := S.filter (fun y => |x - q y| < 1 / (2 * D))
    let S_near : Finset ℝ := S.filter (fun y => 1 / (2 * D) ≤ |x - q y| ∧ |x - q y| ≤ 2 * (L : ℝ))
    |Real.sinc (Real.pi * D * x) * ∏ y ∈ S_close, (x - y) / (x - q y)| ≤ 1 ∧
    (∏ y ∈ S_near, |(x - y) / (x - q y)|) ≤ 4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ)) := by
  intro q S_close S_near
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith [show 0 < 1 / D by positivity]
  have hC₁pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (show 0 < C₁ by omega)
  have hClose_card : S_close.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
    have h1 := Finset.mem_filter.mp hy₁
    have h2 := Finset.mem_filter.mp hy₂
    have hdist : |q y₁ - q y₂| < 1 / D := by
      have htri : |q y₁ - q y₂| ≤ |x - q y₁| + |x - q y₂| := by
        have : q y₁ - q y₂ = (x - q y₂) - (x - q y₁) := by ring
        rw [this]; calc |(x - q y₂) - (x - q y₁)| ≤ |x - q y₂| + |x - q y₁| := abs_sub _ _
          _ = _ := add_comm _ _
      have hhalf : 1 / (2 * D) + 1 / (2 * D) = 1 / D := by field_simp [hDpos.ne']; ring
      linarith [h1.2, h2.2, hhalf]
    have hk_diff : |(k y₁ - k y₂ : ℤ)| < 1 := by
      have hq : |q y₁ - q y₂| = |((k y₁ - k y₂ : ℤ) : ℝ)| / D := by
        dsimp [q]; rw [← sub_div, abs_div, abs_of_pos hDpos]; push_cast; rfl
      rw [hq, div_lt_div_iff_of_pos_right hDpos] at hdist
      exact_mod_cast hdist
    have hk_eq : k y₁ = k y₂ := by rw [abs_lt] at hk_diff; omega
    exact hk_inj (Finset.mem_coe.mpr h1.1) (Finset.mem_coe.mpr h2.1) hk_eq
  have hClose_bound : |Real.sinc (Real.pi * D * x) * ∏ y ∈ S_close, (x - y) / (x - q y)| ≤ 1 := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hClose_card with ⟨y₀, hy₀⟩
    by_cases hemp : S_close = ∅
    · rw [hemp, Finset.prod_empty, mul_one]
      by_cases hx0 : Real.pi * D * x = 0
      · rw [hx0, Real.sinc_zero]; norm_num
      · rw [Real.sinc_of_ne_zero hx0, abs_div, div_le_one (abs_pos.mpr hx0)]; exact Real.abs_sin_le_abs
    · obtain ⟨y₁, hy₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsing : S_close = {y₁} := by
        ext z; constructor
        · intro hz
          have h1 := Finset.mem_singleton.mp (hy₀ hz)
          have h2 := Finset.mem_singleton.mp (hy₀ hy₁)
          exact Finset.mem_singleton.mpr (h1.trans h2.symm)
        · intro hz; rwa [Finset.mem_singleton.mp hz]
      rw [hsing, Finset.prod_singleton]
      have hy₁S : y₁ ∈ S := (Finset.mem_filter.mp hy₁).1
      have hy₁c : |x - q y₁| < 1 / (2 * D) := (Finset.mem_filter.mp hy₁).2
      have hx_ne0 : x ≠ 0 := by intro h0; subst h0; simp at hx_ge; nlinarith
      have hsin_eq : |Real.sin (Real.pi * D * x)| = |Real.sin (Real.pi * D * (x - q y₁))| := by
        have harg : Real.pi * D * (x - q y₁) = Real.pi * D * x - (k y₁ : ℝ) * Real.pi := by
          dsimp [q]; field_simp [hDpos.ne']
        rw [harg, Real.sin_sub_int_mul_pi, abs_mul]
        have h1 : |(-1 : ℝ) ^ k y₁| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
        rw [h1, one_mul]
      rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hDpos.ne') hx_ne0),
        abs_mul, abs_div, abs_div, hsin_eq]
      have hsin_le : |Real.sin (Real.pi * D * (x - q y₁))| ≤ Real.pi * D * |x - q y₁| := by
        calc _ ≤ |Real.pi * D * (x - q y₁)| := Real.abs_sin_le_abs
          _ = Real.pi * D * |x - q y₁| := by rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hDpos)]
      have hden_pos : 0 < |x - q y₁| := abs_pos.mpr (sub_ne_zero.mpr (hx_ne y₁ hy₁S))
      have hnum_le : |x - y₁| ≤ |x| := by
        have htri : |x - y₁| ≤ |x - q y₁| + |y₁ - q y₁| := by
          have : x - y₁ = (x - q y₁) - (y₁ - q y₁) := by ring
          rw [this]; exact abs_sub _ _
        have hdiff := (hk_sign y₁ hy₁S).2.1
        have h12D : 1 / (2 * D) ≤ (L : ℝ) := by
          have : 1 / (2 * D) ≤ 1 / D := by rw [div_le_div_iff₀ (by positivity) hDpos]; linarith
          linarith
        have h6 : 2 * (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) := by
          have : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
          nlinarith
        linarith
      calc |Real.sin (Real.pi * D * (x - q y₁))| / |Real.pi * D * x| * (|x - y₁| / |x - q y₁|)
          ≤ (Real.pi * D * |x - q y₁|) / (Real.pi * D * |x|) * (|x - y₁| / |x - q y₁|) := by
            rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hDpos)]
            gcongr
        _ = |x - y₁| / |x| := by field_simp [Real.pi_ne_zero, hDpos.ne', (abs_pos.mpr hx_ne0).ne', hden_pos.ne']
        _ ≤ 1 := (div_le_one (abs_pos.mpr hx_ne0)).mpr hnum_le
  refine ⟨hClose_bound, ?_⟩
  set K : ℕ := Nat.ceil (2 * D * (L : ℝ))
  have hOneSide : (∀ y ∈ S, q y < x) ∨ (∀ y ∈ S, x ≤ q y) := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx_ge
      exact Or.inl fun y hy => lt_of_lt_of_le (hk_sign y hy).2.2.2.1 hx_ge
    · rw [abs_of_neg hx0] at hx_ge
      exact Or.inr fun y hy => le_trans (by linarith) (hk_sign y hy).2.2.1
  let distRank : ℝ → ℕ := fun y => (S_near.filter (fun z => |x - q z| < |x - q y|)).card
  have hdist_inj : Set.InjOn (fun y => |x - q y|) (S_near : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).1
    have h2 : y₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).1
    have hq_eq : q y₁ = q y₂ := by
      dsimp only at heq
      rcases hOneSide with hlt | hge
      · rw [abs_of_pos (sub_pos.mpr (hlt y₁ h1)), abs_of_pos (sub_pos.mpr (hlt y₂ h2))] at heq; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr (hge y₁ h1)), abs_of_nonpos (sub_nonpos.mpr (hge y₂ h2))] at heq; linarith
    have hk_eq : k y₁ = k y₂ := by
      have : (k y₁ : ℝ) = (k y₂ : ℝ) := (div_left_inj' hDpos.ne').mp hq_eq
      exact_mod_cast this
    exact hk_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hk_eq
  have hdist_step_lb : ∀ y ∈ S_near, 1 / (2 * D) + (distRank y : ℝ) / D ≤ |x - q y| := by
    intro y hy
    have hind : ∀ r : ℕ, ∀ z ∈ S_near, distRank z = r → 1 / (2 * D) + (r : ℝ) / D ≤ |x - q z| := by
      intro r
      induction r with
      | zero =>
        intro z hz _
        simp only [Nat.cast_zero, zero_div, add_zero]
        exact (Finset.mem_filter.mp hz).2.1
      | succ m ih =>
        intro z hz hrz
        set F := S_near.filter (fun w => |x - q w| < |x - q z|)
        have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [show F.card = distRank z from rfl, hrz]; omega)
        obtain ⟨w, hwF, hw_max⟩ := F.exists_max_image (fun w => |x - q w|) hF_ne
        have hwN : w ∈ S_near := (Finset.mem_filter.mp hwF).1
        have hw_lt : |x - q w| < |x - q z| := (Finset.mem_filter.mp hwF).2
        have hrw : distRank w = m := by
          have hEqF : S_near.filter (fun u => |x - q u| < |x - q w|) = F.erase w := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_erase, F]
            constructor
            · rintro ⟨huN, hlt⟩
              refine ⟨fun h => by subst h; exact lt_irrefl _ hlt, huN, hlt.trans hw_lt⟩
            · rintro ⟨hne, huN, hlt⟩
              refine ⟨huN, lt_of_le_of_ne (hw_max u (Finset.mem_filter.mpr ⟨huN, hlt⟩)) ?_⟩
              intro heq
              exact hne (hdist_inj (Finset.mem_coe.mpr huN) (Finset.mem_coe.mpr hwN) heq)
          have hcard_er : (F.erase w).card = m := by
            rw [Finset.card_erase_of_mem hwF, show F.card = distRank z from rfl, hrz]; omega
          dsimp [distRank]; rw [hEqF, hcard_er]
        have hih := ih w hwN hrw
        have hstep : 1 / D ≤ |x - q z| - |x - q w| := by
          have hgap : |x - q z| - |x - q w| = |q z - q w| := by
            have hzS := (Finset.mem_filter.mp hz).1
            have hwS := (Finset.mem_filter.mp hwN).1
            rcases hOneSide with hlt | hge
            · rw [abs_of_pos (sub_pos.mpr (hlt z hzS)), abs_of_pos (sub_pos.mpr (hlt w hwS))] at hw_lt ⊢
              rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr (hge z hzS)), abs_of_nonpos (sub_nonpos.mpr (hge w hwS))] at hw_lt ⊢
              rw [abs_of_pos (by linarith)]; linarith
          rw [hgap]
          have hkne : k z ≠ k w := fun h => by
            have hzw := hk_inj (Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1)
              (Finset.mem_coe.mpr (Finset.mem_filter.mp hwN).1) h
            subst hzw; exact lt_irrefl _ hw_lt
          have hge1 : (1 : ℝ) ≤ |((k z - k w : ℤ) : ℝ)| := by
            have : (1 : ℤ) ≤ |k z - k w| := Int.one_le_abs (sub_ne_zero.mpr hkne)
            exact_mod_cast this
          have hq : |q z - q w| = |((k z - k w : ℤ) : ℝ)| / D := by
            dsimp [q]; rw [← sub_div, abs_div, abs_of_pos hDpos]; push_cast; rfl
          rw [hq]; exact div_le_div_of_nonneg_right hge1 hDpos.le
        push_cast; rw [add_div]; linarith
    exact hind (distRank y) y hy rfl
  have hdist_lb : ∀ y ∈ S_near, ((distRank y : ℝ) + 1) / (2 * D) ≤ |x - q y| := by
    intro y hy
    have h1 := hdist_step_lb y hy
    have h2 : ((distRank y : ℝ) + 1) / (2 * D) ≤ 1 / (2 * D) + (distRank y : ℝ) / D := by
      have : 0 ≤ (distRank y : ℝ) := Nat.cast_nonneg _
      rw [div_le_iff₀ (by positivity)]
      have hring : (1 / (2 * D) + (distRank y : ℝ) / D) * (2 * D) = 1 + 2 * (distRank y : ℝ) := by
        field_simp [hDpos.ne']
      linarith
    exact h2.trans h1
  have hrank_inj : Set.InjOn distRank (S_near : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hd_ne : |x - q y₁| ≠ |x - q y₂| := fun h => hne (hdist_inj hy₁ hy₂ h)
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · have hcard : distRank y₁ < distRank y₂ := by
        refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
        · have hz' := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hlt⟩
        · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hy₁, hlt⟩))).2
      omega
    · have hcard : distRank y₂ < distRank y₁ := by
        refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
        · have hz' := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hgt⟩
        · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hy₂, hgt⟩))).2
      omega
  have hrank_lt_K : ∀ y ∈ S_near, distRank y < K := by
    intro y hy
    have h1 := hdist_step_lb y hy
    have h2 := (Finset.mem_filter.mp hy).2.2
    have htight : (distRank y : ℝ) < 2 * D * (L : ℝ) := by
      have h3 : (distRank y : ℝ) / D < 2 * (L : ℝ) := by linarith [show 0 < 1 / (2 * D) by positivity]
      exact (div_lt_iff₀ hDpos).mp h3 |>.trans_eq (by ring)
    exact_mod_cast (lt_of_lt_of_le htight (Nat.le_ceil _))
  have hprod_le : ∏ y ∈ S_near, |(x - y) / (x - q y)| ≤ ∏ j ∈ Finset.range K, (1 + (K : ℝ) / ((j : ℝ) + 1)) := by
    have hpt : ∀ y ∈ S_near, |(x - y) / (x - q y)| ≤ 1 + (K : ℝ) / ((distRank y : ℝ) + 1) := by
      intro y hy
      have hyS := (Finset.mem_filter.mp hy).1
      have htri : |x - y| ≤ |x - q y| + |y - q y| := by
        have : x - y = (x - q y) - (y - q y) := by ring
        rw [this]; exact abs_sub _ _
      have hpos_d : 0 < |x - q y| := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hy).2.1
      rw [abs_div]
      calc |x - y| / |x - q y|
          ≤ (|x - q y| + |y - q y|) / |x - q y| := div_le_div_of_nonneg_right htri hpos_d.le
        _ = 1 + |y - q y| / |x - q y| := by field_simp [hpos_d.ne']
        _ ≤ 1 + (L : ℝ) / (((distRank y : ℝ) + 1) / (2 * D)) := by
            gcongr
            · exact (hk_sign y hyS).2.1
            · exact hdist_lb y hy
        _ = 1 + (2 * D * (L : ℝ)) / ((distRank y : ℝ) + 1) := by field_simp [hDpos.ne']
        _ ≤ 1 + (K : ℝ) / ((distRank y : ℝ) + 1) := by gcongr; exact Nat.le_ceil _
    calc ∏ y ∈ S_near, |(x - y) / (x - q y)|
        ≤ ∏ y ∈ S_near, (1 + (K : ℝ) / ((distRank y : ℝ) + 1)) :=
          finset_prod_le_prod_real (fun _ _ => abs_nonneg _) hpt
      _ = ∏ j ∈ S_near.image distRank, (1 + (K : ℝ) / ((j : ℝ) + 1)) :=
          (Finset.prod_image (f := fun j : ℕ => 1 + (K : ℝ) / ((j : ℝ) + 1))
            (fun a ha b hb h => hrank_inj ha hb h)).symm
      _ ≤ ∏ j ∈ Finset.range K, (1 + (K : ℝ) / ((j : ℝ) + 1)) :=
          finset_prod_le_prod_of_subset_one_le_real
            (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
              exact Finset.mem_range.mpr (hrank_lt_K y hy))
            (fun j _ => by linarith [show (0 : ℝ) ≤ (K : ℝ) / ((j : ℝ) + 1) by positivity])
  calc ∏ y ∈ S_near, |(x - y) / (x - q y)|
      ≤ (4 : ℝ) ^ K := hprod_le.trans (prod_one_add_div_le_four_pow K)
    _ ≤ 4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ)) := by
        have hK_lt : (K : ℝ) ≤ 2 * D * (L : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 : Real.log 4 * (K : ℝ) ≤ Real.log 4 * (2 * D * (L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hK_lt (Real.log_nonneg (by norm_num))
        calc Real.exp (Real.log 4 * (K : ℝ))
            ≤ Real.exp (Real.log 4 * (2 * D * (L : ℝ) + 1)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (Real.log 4) * Real.exp ((2 * D * Real.log 4) * (L : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = 4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ)) := by rw [Real.exp_log (by norm_num)]

private lemma blockK_upper_far
    {Λ : Set ℝ} {α ε D η₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hη₀_pos : 0 < η₀)
    {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hLpos : (0 : ℝ) < (L : ℝ)) {S : Finset ℝ}
    (hS_coe : (S : Set ℝ) = (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀)
    (hBm_card : ∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → ((blockBm S L m).card : ℝ) ≤ (α + ε) * (L : ℝ))
    (hk_block : ∀ y ∈ S,
      (y ∈ blockB0p S η₀ L → 0 < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (L : ℝ)) ∧
      (y ∈ blockB0m S η₀ L → -(L : ℝ) < (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < 0) ∧
      (∀ m : ℤ, -(C₁ : ℤ) ≤ m → m < (C₁ : ℤ) → m ≠ 0 → m ≠ -1 → y ∈ blockBm S L m →
        (m : ℝ) * (L : ℝ) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < ((m : ℝ) + 1) * (L : ℝ)))
    (hS_cases : ∀ y ∈ S, y ∈ blockB0p S η₀ L ∨ y ∈ blockB0m S η₀ L ∨
      ∃ m : ℤ, -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ) ∧ m ≠ 0 ∧ m ≠ -1 ∧ y ∈ blockBm S L m)
    (hk_sign : ∀ y ∈ S, 0 < y * ((blockK S D η₀ L y : ℝ) / D) ∧ |y - (blockK S D η₀ L y : ℝ) / D| ≤ (L : ℝ) ∧
      -((C₁ : ℝ) * (L : ℝ)) ≤ (blockK S D η₀ L y : ℝ) / D ∧ (blockK S D η₀ L y : ℝ) / D < (C₁ : ℝ) * (L : ℝ) ∧
      (1 : ℝ) / D ≤ |(blockK S D η₀ L y : ℝ) / D|)
    {x : ℝ} (hx_ge : (C₁ : ℝ) * (L : ℝ) ≤ |x|) :
    let q : ℝ → ℝ := fun y => (blockK S D η₀ L y : ℝ) / D
    let S_far : Finset ℝ := S.filter (fun y => 2 * (L : ℝ) < |x - q y|)
    (∏ y ∈ S_far, |(x - y) / (x - q y)|) ≤
      Real.exp (2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) := by
  intro q S_far
  have hC₁pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (show 0 < C₁ by omega)
  by_cases hfe : S_far = ∅
  · rw [hfe, Finset.prod_empty]
    have hlog : 0 ≤ Real.log (2 * (C₁ : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact Real.one_le_exp (by positivity)
  · have hFne : S_far.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfe
    let jband : ℝ → ℕ := fun y => Nat.floor (|x - q y| / (L : ℝ))
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := S_far.exists_min_image jband hFne
    set j₀ : ℕ := jband y_min
    have hj₀_ge2 : 2 ≤ j₀ := by
      have hgt := (Finset.mem_filter.mp hy_min_mem).2
      have h2 : (2 : ℝ) ≤ |x - q y_min| / (L : ℝ) := (le_div_iff₀ hLpos).mpr (by linarith)
      exact Nat.le_floor h2
    let rband : ℝ → ℕ := fun y => jband y - j₀
    have hrband_lt : ∀ y ∈ S_far, rband y < 2 * C₁ + 1 := by
      intro y hy
      have hyS := (Finset.mem_filter.mp hy).1
      have hyminS := (Finset.mem_filter.mp hy_min_mem).1
      have hq1 := hk_sign y hyS
      have hq2 := hk_sign y_min hyminS
      have hdiam : |x - q y| - |x - q y_min| ≤ 2 * (C₁ : ℝ) * (L : ℝ) := by
        have htri : |x - q y| ≤ |x - q y_min| + |q y_min - q y| := by
          have : x - q y = (x - q y_min) + (q y_min - q y) := by ring
          rw [this]; exact abs_add_le _ _
        have hqq : |q y_min - q y| ≤ 2 * (C₁ : ℝ) * (L : ℝ) :=
          abs_le.mpr ⟨by linarith [hq1.2.2.2.1, hq2.2.2.1], by linarith [hq1.2.2.1, hq2.2.2.2.1]⟩
        linarith
      have hfl1 : (jband y : ℝ) ≤ |x - q y| / (L : ℝ) := Nat.floor_le (by positivity)
      have hfl2 : |x - q y_min| / (L : ℝ) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff_R : (jband y : ℝ) - (j₀ : ℝ) < 2 * (C₁ : ℝ) + 1 := by
        have hdiv : (|x - q y| - |x - q y_min|) / (L : ℝ) ≤ 2 * (C₁ : ℝ) := by
          rw [div_le_iff₀ hLpos]; linarith
        rw [sub_div] at hdiv; linarith
      have hj_ge : j₀ ≤ jband y := hy_min y hy
      have hcast : ((jband y - j₀ : ℕ) : ℝ) < ((2 * C₁ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj_ge]; push_cast; linarith
      exact_mod_cast hcast
    have hOneSide : (∀ y ∈ S, q y < x) ∨ (∀ y ∈ S, x ≤ q y) := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx_ge
        exact Or.inl fun y hy => lt_of_lt_of_le (hk_sign y hy).2.2.2.1 hx_ge
      · rw [abs_of_neg hx0] at hx_ge
        exact Or.inr fun y hy => le_trans (by linarith) (hk_sign y hy).2.2.1
    have hBand_card : ∀ r ∈ Finset.range (2 * C₁ + 1),
        ((S_far.filter (fun y => rband y = r)).card : ℝ) ≤ 2 * (α + ε) * (L : ℝ) := by
      intro r _
      set Fr := S_far.filter (fun y => rband y = r)
      by_cases hre : Fr = ∅
      · rw [hre, Finset.card_empty, Nat.cast_zero]; positivity
      · obtain ⟨y_lo, hy_lo, hy_lo_min⟩ := Fr.exists_min_image q (Finset.nonempty_iff_ne_empty.mpr hre)
        set m₀ : ℤ := Int.floor (q y_lo / (L : ℝ))
        have hsub_two : Fr ⊆ blockBm S L m₀ ∪ blockBm S L (m₀ + 1) := by
          intro y hy
          have hyS := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hsame_fl : Int.floor (y / (L : ℝ)) = Int.floor (q y / (L : ℝ)) := by
            have hblk := hk_block y hyS
            rcases hS_cases y hyS with hP | hM' | ⟨m, hm1, hm2, hm0, hmneg1, hBm⟩
            · have h1 := (Finset.mem_filter.mp hP).2
              have h2 := hblk.1 hP
              exact (floor_div_eq_zero_of_Ioo hLpos (by linarith [h1.1]) h1.2).trans
                (floor_div_eq_zero_of_Ioo hLpos h2.1.le h2.2).symm
            · have h1 := (Finset.mem_filter.mp hM').2
              have h2 := hblk.2.1 hM'
              exact (floor_div_eq_neg_one_of_Ico hLpos h1.1 (by linarith [h1.2])).trans
                (floor_div_eq_neg_one_of_Ico hLpos h2.1.le h2.2).symm
            · have h1 := (Finset.mem_filter.mp hBm).2
              have h2 := hblk.2.2 m hm1 hm2 hm0 hmneg1 hBm
              have hf1 : Int.floor (y / (L : ℝ)) = m :=
                Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h1.1, (div_lt_iff₀ hLpos).mpr h1.2⟩
              have hf2 : Int.floor (q y / (L : ℝ)) = m :=
                Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hLpos).mpr h2.1, (div_lt_iff₀ hLpos).mpr h2.2⟩
              exact hf1.trans hf2.symm
          have hq_ge : q y_lo ≤ q y := hy_lo_min y hy
          have hq_lt : q y < q y_lo + (L : ℝ) := by
            have h1 := (Finset.mem_filter.mp hy).2
            have h0 := (Finset.mem_filter.mp hy_lo).2
            have hjeq : jband y = jband y_lo := by
              have ha := hy_min y (Finset.mem_filter.mp hy).1
              have hb := hy_min y_lo (Finset.mem_filter.mp hy_lo).1
              dsimp [rband] at h1 h0; omega
            have hya : (jband y_lo : ℝ) * (L : ℝ) ≤ |x - q y| := by
              rw [← hjeq]; exact (le_div_iff₀ hLpos).mp (Nat.floor_le (by positivity))
            have hyb : |x - q y| < ((jband y_lo : ℝ) + 1) * (L : ℝ) := by
              rw [← hjeq]; exact (div_lt_iff₀ hLpos).mp (Nat.lt_floor_add_one _)
            have h0a : (jband y_lo : ℝ) * (L : ℝ) ≤ |x - q y_lo| :=
              (le_div_iff₀ hLpos).mp (Nat.floor_le (by positivity))
            have h0b : |x - q y_lo| < ((jband y_lo : ℝ) + 1) * (L : ℝ) :=
              (div_lt_iff₀ hLpos).mp (Nat.lt_floor_add_one _)
            have hy_loS := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_lo).1).1
            rcases hOneSide with hlt | hge
            · rw [abs_of_pos (sub_pos.mpr (hlt y hyS))] at hya hyb
              rw [abs_of_pos (sub_pos.mpr (hlt y_lo hy_loS))] at h0a h0b; linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr (hge y hyS))] at hya hyb
              rw [abs_of_nonpos (sub_nonpos.mpr (hge y_lo hy_loS))] at h0a h0b; linarith
          have hfl_ge : m₀ ≤ Int.floor (q y / (L : ℝ)) :=
            Int.floor_mono (div_le_div_of_nonneg_right hq_ge hLpos.le)
          have hfl_lt : Int.floor (q y / (L : ℝ)) < m₀ + 2 := by
            have h1 : q y / (L : ℝ) < (m₀ : ℝ) + 2 := by
              have h2 := (div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one (q y_lo / (L : ℝ)))
              rw [div_lt_iff₀ hLpos]; linarith
            have h2 : (Int.floor (q y / (L : ℝ)) : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by
              push_cast; exact (Int.floor_le _).trans_lt h1
            exact_mod_cast h2
          have hfl_cases : Int.floor (y / (L : ℝ)) = m₀ ∨ Int.floor (y / (L : ℝ)) = m₀ + 1 := by
            rw [hsame_fl]; omega
          rw [Finset.mem_union]
          rcases hfl_cases with hm | hm
          · left
            exact Finset.mem_filter.mpr ⟨hyS,
              (le_div_iff₀ hLpos).mp (hm ▸ Int.floor_le (y / (L : ℝ))),
              (div_lt_iff₀ hLpos).mp (hm ▸ Int.lt_floor_add_one (y / (L : ℝ)))⟩
          · right
            exact Finset.mem_filter.mpr ⟨hyS,
              (le_div_iff₀ hLpos).mp (hm ▸ Int.floor_le (y / (L : ℝ))),
              (div_lt_iff₀ hLpos).mp (hm ▸ Int.lt_floor_add_one (y / (L : ℝ)))⟩
        have hcard_each : ∀ m : ℤ, ((blockBm S L m).card : ℝ) ≤ (α + ε) * (L : ℝ) := by
          intro m
          by_cases hm : -(C₁ : ℤ) ≤ m ∧ m < (C₁ : ℤ)
          · exact hBm_card m hm.1 hm.2
          · have hemp_m : blockBm S L m = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro y hy
              have hyS := hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1
              have hyB := (Finset.mem_filter.mp hy).2
              have h1 : -(C₁ : ℤ) ≤ m := by
                have : -((C₁ : ℝ) * (L : ℝ)) < ((m : ℝ) + 1) * (L : ℝ) := lt_of_le_of_lt hyS.1.2.1 hyB.2
                have : -(C₁ : ℤ) < m + 1 := by exact_mod_cast (show -(C₁ : ℝ) < (m : ℝ) + 1 by nlinarith)
                omega
              have h2 : m < (C₁ : ℤ) := by
                have : (m : ℝ) * (L : ℝ) < (C₁ : ℝ) * (L : ℝ) := lt_of_le_of_lt hyB.1 hyS.1.2.2
                exact_mod_cast (show (m : ℝ) < (C₁ : ℝ) by nlinarith)
              exact hm ⟨h1, h2⟩
            rw [hemp_m, Finset.card_empty, Nat.cast_zero]; positivity
        have hnat : Fr.card ≤ (blockBm S L m₀).card + (blockBm S L (m₀ + 1)).card :=
          (Finset.card_le_card hsub_two).trans (Finset.card_union_le _ _)
        have hcast : (Fr.card : ℝ) ≤ ((blockBm S L m₀).card : ℝ) + ((blockBm S L (m₀ + 1)).card : ℝ) := by
          exact_mod_cast hnat
        linarith [hcard_each m₀, hcard_each (m₀ + 1)]
    have hTele_far : (∏ r ∈ Finset.range (2 * C₁ + 1), (1 + 1 / ((r : ℝ) + 2))) =
        ((2 * (C₁ : ℝ) + 3) / 2) := by
      have hind : ∀ N : ℕ, (∏ r ∈ Finset.range N, (1 + 1 / ((r : ℝ) + 2))) = ((N : ℝ) + 2) / 2 := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ih]
          have hn : (n : ℝ) + 2 ≠ 0 := by positivity
          push_cast; field_simp [hn]; ring
      have h1 := hind (2 * C₁ + 1)
      push_cast at h1; linarith
    have hpart_far : S_far = (Finset.range (2 * C₁ + 1)).biUnion (fun r => S_far.filter (fun y => rband y = r)) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hy => ⟨rband y, hrband_lt y hy, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
    have hprod_far_eq : (∏ y ∈ S_far, |(x - y) / (x - q y)|) =
        ∏ r ∈ Finset.range (2 * C₁ + 1), ∏ y ∈ S_far.filter (fun y => rband y = r), |(x - y) / (x - q y)| := by
      conv_lhs => rw [hpart_far]
      exact Finset.prod_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun y h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [hprod_far_eq]
    have hband_prod : ∀ r ∈ Finset.range (2 * C₁ + 1),
        (∏ y ∈ S_far.filter (fun y => rband y = r), |(x - y) / (x - q y)|) ≤
          (1 + 1 / ((r : ℝ) + 2)) ^ (2 * (α + ε) * (L : ℝ)) := by
      intro r hr
      have hbase_ge1 : 1 ≤ 1 + 1 / ((r : ℝ) + 2) := by
        linarith [show (0 : ℝ) ≤ 1 / ((r : ℝ) + 2) by positivity]
      calc (∏ y ∈ S_far.filter (fun y => rband y = r), |(x - y) / (x - q y)|)
          ≤ ∏ _y ∈ S_far.filter (fun y => rband y = r), (1 + 1 / ((r : ℝ) + 2)) := by
            refine finset_prod_le_prod_real (fun _ _ => abs_nonneg _) fun y hy => ?_
            have hyF := (Finset.mem_filter.mp hy).1
            have hyS := (Finset.mem_filter.mp hyF).1
            have hrb : rband y = r := (Finset.mem_filter.mp hy).2
            have hjb : r + 2 ≤ jband y := by
              have := hy_min y hyF; dsimp [rband] at hrb; omega
            have hden_ge : ((r : ℝ) + 2) * (L : ℝ) ≤ |x - q y| := by
              have h1 : (jband y : ℝ) * (L : ℝ) ≤ |x - q y| :=
                (le_div_iff₀ hLpos).mp (Nat.floor_le (by positivity))
              have h2 : (r : ℝ) + 2 ≤ (jband y : ℝ) := by exact_mod_cast hjb
              nlinarith
            have hpos_d : 0 < |x - q y| := lt_of_lt_of_le (by positivity) hden_ge
            have htri : |x - y| ≤ |x - q y| + |y - q y| := by
              have : x - y = (x - q y) - (y - q y) := by ring
              rw [this]; exact abs_sub _ _
            rw [abs_div]
            calc |x - y| / |x - q y|
                ≤ (|x - q y| + |y - q y|) / |x - q y| := div_le_div_of_nonneg_right htri hpos_d.le
              _ = 1 + |y - q y| / |x - q y| := by field_simp [hpos_d.ne']
              _ ≤ 1 + (L : ℝ) / (((r : ℝ) + 2) * (L : ℝ)) := by
                  gcongr; exact (hk_sign y hyS).2.1
              _ = 1 + 1 / ((r : ℝ) + 2) := by field_simp [hLpos.ne']
        _ = (1 + 1 / ((r : ℝ) + 2)) ^ (S_far.filter (fun y => rband y = r)).card := by simp
        _ ≤ (1 + 1 / ((r : ℝ) + 2)) ^ (2 * (α + ε) * (L : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 (hBand_card r hr)
    calc ∏ r ∈ Finset.range (2 * C₁ + 1), ∏ y ∈ S_far.filter (fun y => rband y = r), |(x - y) / (x - q y)|
        ≤ ∏ r ∈ Finset.range (2 * C₁ + 1), (1 + 1 / ((r : ℝ) + 2)) ^ (2 * (α + ε) * (L : ℝ)) :=
          finset_prod_le_prod_real (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) hband_prod
      _ = (∏ r ∈ Finset.range (2 * C₁ + 1), (1 + 1 / ((r : ℝ) + 2))) ^ (2 * (α + ε) * (L : ℝ)) :=
          Real.finsetProd_rpow (Finset.range (2 * C₁ + 1)) (fun r => 1 + 1 / ((r : ℝ) + 2))
            (fun r _ => by positivity) (2 * (α + ε) * (L : ℝ))
      _ = ((2 * (C₁ : ℝ) + 3) / 2) ^ (2 * (α + ε) * (L : ℝ)) := by rw [hTele_far]
      _ ≤ (2 * (C₁ : ℝ) + 1) ^ (2 * (α + ε) * (L : ℝ)) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          have : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
          linarith
      _ = Real.exp (2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * (C₁ : ℝ) + 1)]; congr 1; ring

/-! ### Main Block-Matching Theorem (`main.tex` L971–990) -/

/-- Block matching `k : S → ℤ \ {0}` on `S = (Λ ∩ [-C₁ L, C₁ L)) \ [-η₀, η₀]` (`main.tex` L971–979)
with exact lower bound at `0` (`eq:Ftilde-lower`) and upper bound for `|x| ≥ C₁ L` (`eq:Ftilde-upper`). -/
lemma exists_block_matching_and_bounds
    {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hD_eq : D = α + 2 * ε)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / (4 * D))
    {C₁ : ℕ} (hC₁ : 6 ≤ C₁) {L : ℕ} (hL_eps : 1 / ε ≤ (L : ℝ)) (hL_D : 1 / D ≤ (L : ℝ))
    (hBlock : ∀ s : ℝ, -((C₁ : ℝ) * (L : ℝ)) ≤ s → s + (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) →
      ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ)) :
    let S_set : Set ℝ := (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀
    ∃ (S : Finset ℝ) (k : ℝ → ℤ),
      (S : Set ℝ) = S_set ∧
      (∀ y ∈ S, k y ≠ 0) ∧
      Set.InjOn k (S : Set ℝ) ∧
      (∀ y ∈ S, 0 < y * ((k y : ℝ) / D)) ∧
      (∀ y ∈ S, ∀ x ∈ Icc (-η₀) η₀, 0 < (x - y) / (x - (k y : ℝ) / D)) ∧
      (let κ₀ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
       let κ₁ := min 1 (D / (2 * (M : ℝ) + 1))
       let A₁ := 2 * (α + ε) * Real.log (1 / κ₁)
       κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤
         ∏ y ∈ S, (0 - y) / (0 - (k y : ℝ) / D)) ∧
      (∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| → (∀ y ∈ S, x ≠ (k y : ℝ) / D) →
        |Real.sinc (Real.pi * D * x) * ∏ y ∈ S, (x - y) / (x - (k y : ℝ) / D)| ≤
          4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ) +
            2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1))) := by
  classical
  have hDpos : 0 < D := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith [show 0 < 1 / D by positivity]
  set S_set : Set ℝ := (Λ ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀
  have hS_fin : S_set.Finite :=
    (BoundedDensity1D.finite_Ico hM (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))).sdiff
  set S : Finset ℝ := hS_fin.toFinset
  have hS_coe : (S : Set ℝ) = S_set := hS_fin.coe_toFinset
  obtain ⟨hBm_card, hB0p_card, hB0m_card, hk_block, hS_cases⟩ :=
    blockK_card_and_location hM hα hε hD_eq hη₀_pos hC₁ hL_eps hL_D hBlock hS_coe
  obtain ⟨hk_sign, hk_ne_zero, hk_inj, hpos_core⟩ :=
    blockK_sign_inj_pos hα hε hD_eq hη₀_pos hη₀_le hC₁ hL_D hS_coe hk_block hS_cases
  refine ⟨S, blockK S D η₀ L, hS_coe, hk_ne_zero, hk_inj, fun y hy => (hk_sign y hy).1, hpos_core, ?_, ?_⟩
  · exact blockK_lower_bound_zero hM hDpos hη₀_pos hC₁ hLpos hS_coe
      hBm_card hB0p_card hB0m_card hk_block hS_cases
      (fun y hy => hpos_core y hy 0 ⟨by linarith, by linarith⟩)
  · intro x hx_ge hx_ne
    let q : ℝ → ℝ := fun y => (blockK S D η₀ L y : ℝ) / D
    set S_close : Finset ℝ := S.filter (fun y => |x - q y| < 1 / (2 * D))
    set S_near : Finset ℝ := S.filter (fun y => 1 / (2 * D) ≤ |x - q y| ∧ |x - q y| ≤ 2 * (L : ℝ))
    set S_far : Finset ℝ := S.filter (fun y => 2 * (L : ℝ) < |x - q y|)
    have hPart3 : S = S_close ∪ S_near ∪ S_far := by
      ext y
      simp only [S_close, S_near, S_far, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        by_cases h1 : |x - q y| < 1 / (2 * D)
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · push Not at h1
          by_cases h2 : |x - q y| ≤ 2 * (L : ℝ)
          · exact Or.inl (Or.inr ⟨hy, h1, h2⟩)
          · push Not at h2; exact Or.inr ⟨hy, h2⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hd12 : Disjoint S_close S_near := Finset.disjoint_left.mpr fun y h1 h2 =>
      by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
    have hd123 : Disjoint (S_close ∪ S_near) S_far := Finset.disjoint_left.mpr fun y h1 h2 => by
      have hfar := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hc | hn
      · have := (Finset.mem_filter.mp hc).2
        have : 1 / (2 * D) ≤ 1 / D := by rw [div_le_div_iff₀ (by positivity) hDpos]; linarith
        linarith
      · linarith [(Finset.mem_filter.mp hn).2.2]
    obtain ⟨hClose_bound, hNear_bound⟩ :=
      blockK_upper_close_and_near hDpos hC₁ hL_D hk_sign hk_inj hx_ge hx_ne
    have hFar_bound :=
      blockK_upper_far hα hε hη₀_pos hC₁ hLpos hS_coe hBm_card hk_block hS_cases hk_sign hx_ge
    have hProd3 : Real.sinc (Real.pi * D * x) * (∏ y ∈ S, (x - y) / (x - q y)) =
        (Real.sinc (Real.pi * D * x) * ∏ y ∈ S_close, (x - y) / (x - q y)) *
        (∏ y ∈ S_near, (x - y) / (x - q y)) * (∏ y ∈ S_far, (x - y) / (x - q y)) := by
      conv_lhs => rw [hPart3, Finset.prod_union hd123, Finset.prod_union hd12]
      ring
    rw [hProd3, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc _ ≤ 1 * (4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ))) *
            Real.exp (2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul hClose_bound hNear_bound (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one)
            hFar_bound (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) := by
          rw [one_mul, mul_assoc, ← Real.exp_add]

end KLLevelZero.Lane2
end
