/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import KLLevelZero.Proofs.Lane2.Basic

/-!
# Proof of Lemma 3.2 (Uniform-Density Block Extraction at Arbitrary Ratio `C`)

Unconditional pigeonhole proof of Lemma 3.2 (`main.tex` Appendix A.2): given a bounded-density
set `Λ ⊂ ℝ` with `α := D⁻(Λ) > 0`, `ε > 0`, `C ≥ 10`, and `Lmin ≥ 1`, produces `L ≥ max(Lmin, ⌈1/ε⌉, ⌈1/D⌉)`
and `y ∈ ℝ` such that every half-open subinterval `[s, s + L) ⊆ [y, y + C L)` satisfies
`(α / 2) L ≤ #(Λ ∩ [s, s + L)) ≤ (α + ε) L`.
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set

/-- Additivity of `.ncard` for `Λ ∩ [a, b)` split at `c ∈ [a, b]`. -/
lemma ncard_Ico_split {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (Λ ∩ Ico a b).ncard = (Λ ∩ Ico a c).ncard + (Λ ∩ Ico c b).ncard := by
  have hunion : Λ ∩ Ico a b = (Λ ∩ Ico a c) ∪ (Λ ∩ Ico c b) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico hac hcb]
  have hdisj : Disjoint (Λ ∩ Ico a c) (Λ ∩ Ico c b) := by
    rw [Set.disjoint_iff]
    intro z ⟨⟨_, _, hzc⟩, ⟨_, hcz, _⟩⟩
    linarith
  rw [hunion, Set.ncard_union_eq hdisj (BoundedDensity1D.finite_Ico hM a c)
    (BoundedDensity1D.finite_Ico hM c b)]

/-- Lower bound for `Λ ∩ [u, u + t)` valid for ALL `t ≥ 0` once `r ≥ r₀` satisfies the lower
density bound: `#(Λ ∩ [u, u + t)) ≥ (α - δ) t - α r₀`. -/
lemma ncard_Ico_ge_sub_margin {Λ : Set ℝ} {α δ r₀ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hr₀ : 0 ≤ r₀)
    (hlow : ∀ x r : ℝ, r₀ ≤ r → (α - δ) * r ≤ ((Λ ∩ Ico x (x + r)).ncard : ℝ))
    (u t : ℝ) (ht : 0 ≤ t) :
    (α - δ) * t - α * r₀ ≤ ((Λ ∩ Ico u (u + t)).ncard : ℝ) := by
  by_cases htr : r₀ ≤ t
  · have h1 := hlow u t htr
    have h2 : 0 ≤ α * r₀ := mul_nonneg hα.le hr₀
    linarith
  · push Not at htr
    have hnonneg : (0 : ℝ) ≤ ((Λ ∩ Ico u (u + t)).ncard : ℝ) := Nat.cast_nonneg _
    have h1 : (α - δ) * t ≤ α * r₀ := by
      calc (α - δ) * t ≤ α * t := mul_le_mul_of_nonneg_right (by linarith) ht
        _ ≤ α * r₀ := mul_le_mul_of_nonneg_left htr.le hα.le
    linarith

/-- Proof of Lemma 3.2 (`lem_3_2_block_extraction`). -/
theorem lem_3_2_block_extraction_proof
    (Λ : Set ℝ) (hBD : BoundedDensity1D Λ)
    (hPos : 0 < lowerBeurlingDensity1D Λ)
    (ε : ℝ) (hε : 0 < ε)
    (C : ℕ) (hC : 10 ≤ C) (Lmin : ℕ) (hLmin : 1 ≤ Lmin) :
    let α := lowerBeurlingDensity1D Λ
    let D := α + 2 * ε
    ∃ (L : ℕ) (y : ℝ),
      Lmin ≤ L ∧ 1 / ε ≤ (L : ℝ) ∧ 1 / D ≤ (L : ℝ) ∧
      ∀ s : ℝ, y ≤ s → s + (L : ℝ) ≤ y + (C : ℝ) * (L : ℝ) →
        (α / 2) * (L : ℝ) ≤ ((Λ ∩ Set.Ico s (s + (L : ℝ))).ncard : ℝ) ∧
        ((Λ ∩ Set.Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ) := by
  dsimp only
  set α := lowerBeurlingDensity1D Λ
  set D := α + 2 * ε
  rcases hBD with ⟨M, hM⟩
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hDpos : 0 < D := by linarith
  -- α ≤ M since beurlingSpectrum1D Λ is bounded above by M and nonempty
  have hα_le_M : α ≤ (M : ℝ) := by
    have hne := beurlingSpectrum1D_nonempty ⟨M, hM⟩
    obtain ⟨L₀, hL₀⟩ := hne
    have hbdd : BddBelow (beurlingSpectrum1D Λ) :=
      ⟨0, fun t ht => (beurlingSpectrum1D_mem_bounds hM ht).1⟩
    exact (csInf_le hbdd hL₀).trans (beurlingSpectrum1D_mem_bounds hM hL₀).2
  set δ := min (ε / (8 * (C : ℝ))) (α / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ_le_eps : δ ≤ ε / (8 * (C : ℝ)) := min_le_left _ _
  have hδ_le_half : δ ≤ α / 2 := min_le_right _ _
  obtain ⟨r₀, hr₀_ge1, hr₀⟩ := lowerBeurlingDensity1D_eventually_le ⟨M, hM⟩ hδ_pos
  set L : ℕ := max Lmin (Nat.ceil (max (4 * α / ε * r₀) (max (2 / α) (max (1 / ε) (max (1 / D) r₀)))))
  have hL_ge_Lmin : Lmin ≤ L := le_max_left _ _
  have hL_ge_ceil : (Nat.ceil (max (4 * α / ε * r₀) (max (2 / α) (max (1 / ε) (max (1 / D) r₀)))) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast le_max_right Lmin _
  have hL_ge_max := (Nat.le_ceil _).trans hL_ge_ceil
  have hL_ge_r0_scaled : 4 * α / ε * r₀ ≤ (L : ℝ) := (le_max_left _ _).trans hL_ge_max
  have hL_ge_2a : 2 / α ≤ (L : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_max
  have hL_ge_eps : 1 / ε ≤ (L : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge_max
  have hL_ge_D : 1 / D ≤ (L : ℝ) :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge_max
  have hL_ge_r0 : r₀ ≤ (L : ℝ) :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge_max
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  set W : ℝ := (C : ℝ) * (L : ℝ)
  have hW_pos : 0 < W := mul_pos hCpos hL_pos
  -- Lower bound on every subinterval of length L
  have hsub_low : ∀ s : ℝ, (α / 2) * (L : ℝ) ≤ ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ) := by
    intro s
    have h1 := hr₀ s (L : ℝ) hL_ge_r0
    have h2 : (α / 2) * (L : ℝ) ≤ (α - δ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    exact h2.trans h1
  -- Bad block lower bound
  have h2αr0 : 2 * α * r₀ ≤ (ε / 2) * (L : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hL_ge_r0_scaled hε.le
    have heq : ε * (4 * α / ε * r₀) = 4 * α * r₀ := by field_simp
    linarith
  have hbad_bound : ∀ u : ℝ,
      (∃ s : ℝ, u ≤ s ∧ s + (L : ℝ) ≤ u + W ∧ (α + ε) * (L : ℝ) < ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ)) →
      (α - δ) * W + (ε / 2) * (L : ℝ) ≤ ((Λ ∩ Ico u (u + W)).ncard : ℝ) := by
    rintro u ⟨s, hus, hsuW, hgt⟩
    have hsplit1 := ncard_Ico_split hM hus (by linarith : s ≤ u + W)
    have hsplit2 := ncard_Ico_split hM (by linarith : s ≤ s + (L : ℝ)) hsuW
    have htot : ((Λ ∩ Ico u (u + W)).ncard : ℝ) =
        ((Λ ∩ Ico u s).ncard : ℝ) + ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ) +
        ((Λ ∩ Ico (s + (L : ℝ)) (u + W)).ncard : ℝ) := by
      have : (Λ ∩ Ico u (u + W)).ncard =
          (Λ ∩ Ico u s).ncard + (Λ ∩ Ico s (s + (L : ℝ))).ncard +
          (Λ ∩ Ico (s + (L : ℝ)) (u + W)).ncard := by omega
      exact_mod_cast this
    have hA := ncard_Ico_ge_sub_margin hPos hδ_pos (by linarith) hr₀ u (s - u) (by linarith)
    have hB := ncard_Ico_ge_sub_margin hPos hδ_pos (by linarith) hr₀ (s + (L : ℝ)) (u + W - (s + (L : ℝ))) (by linarith)
    have heqA : u + (s - u) = s := by ring
    have heqB : s + (L : ℝ) + (u + W - (s + (L : ℝ))) = u + W := by ring
    rw [heqA] at hA
    rw [heqB] at hB
    rw [htot]
    have hring : (α - δ) * (s - u) + (α + ε) * (L : ℝ) + (α - δ) * (u + W - (s + (L : ℝ))) =
        (α - δ) * W + (ε + δ) * (L : ℝ) := by ring
    have hδL : 0 ≤ δ * (L : ℝ) := mul_nonneg hδ_pos.le hL_pos.le
    linarith
  have hgood_bound : ∀ u : ℝ, (α - δ) * W ≤ ((Λ ∩ Ico u (u + W)).ncard : ℝ) := by
    intro u
    refine hr₀ u W ?_
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
    calc r₀ ≤ (L : ℝ) := hL_ge_r0
      _ = 1 * (L : ℝ) := (one_mul _).symm
      _ ≤ (C : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hC1 hL_pos.le
  -- Extract long interval I' with average density ≤ α + ε / (16 C)
  set R₀ : ℝ := (32 * (C : ℝ) * (M : ℝ) / ε + 2) * W
  obtain ⟨x₀, R', hR'_ge, hR'_pos, hR'_card⟩ :=
    lowerBeurlingDensity1D_exists_le ⟨M, hM⟩ (show 0 < ε / (16 * (C : ℝ)) by positivity) R₀
  set N : ℕ := Nat.floor (R' / W)
  have hRW_ge : 32 * (C : ℝ) * (M : ℝ) / ε + 2 ≤ R' / W :=
    (le_div_iff₀ hW_pos).mpr hR'_ge
  have hN_ge_real : 32 * (C : ℝ) * (M : ℝ) / ε + 1 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (R' / W)
    linarith
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 0 ≤ 32 * (C : ℝ) * (M : ℝ) / ε := by positivity
      linarith
    exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hNW_le : (N : ℝ) * W ≤ R' :=
    (le_div_iff₀ hW_pos).mp (Nat.floor_le (by positivity))
  have hR'_lt : R' < ((N : ℝ) + 1) * W :=
    (div_lt_iff₀ hW_pos).mp (Nat.lt_floor_add_one (R' / W))
  -- Upper bound on I = [x₀, x₀ + N W)
  have hI_upper : ((Λ ∩ Ico x₀ (x₀ + (N : ℝ) * W)).ncard : ℝ) ≤
      (α + ε / (8 * (C : ℝ))) * ((N : ℝ) * W) := by
    have hsub : Λ ∩ Ico x₀ (x₀ + (N : ℝ) * W) ⊆ Λ ∩ Ico x₀ (x₀ + R') := by
      intro z ⟨hz1, hz2, hz3⟩; exact ⟨hz1, hz2, by linarith⟩
    have h1 : ((Λ ∩ Ico x₀ (x₀ + (N : ℝ) * W)).ncard : ℝ) ≤ ((Λ ∩ Ico x₀ (x₀ + R')).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (BoundedDensity1D.finite_Ico hM x₀ (x₀ + R'))
    have h2 : (α + ε / (16 * (C : ℝ))) * R' ≤ (α + ε / (16 * (C : ℝ))) * (((N : ℝ) + 1) * W) :=
      mul_le_mul_of_nonneg_left hR'_lt.le (by positivity)
    have h3 : (α + ε / (16 * (C : ℝ))) ≤ (ε / (16 * (C : ℝ))) * (N : ℝ) := by
      have hα_bound : α ≤ (ε / (32 * (C : ℝ))) * (N : ℝ) := by
        have hM_bound : (M : ℝ) ≤ (ε / (32 * (C : ℝ))) * (N : ℝ) := by
          have : 32 * (C : ℝ) * (M : ℝ) / ε ≤ (N : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ ε / (32 * (C : ℝ)) by positivity)
          have heq : (ε / (32 * (C : ℝ))) * (32 * (C : ℝ) * (M : ℝ) / ε) = (M : ℝ) := by field_simp
          linarith
        exact hα_le_M.trans hM_bound
      have hN_ge1 : (2 : ℝ) ≤ (N : ℝ) := by
        -- Wait: 32 * C * M / ε + 1 ≥ 1; could N = 1 if M = 0? No, α > 0 and α ≤ M forces M ≥ 1!
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
          have hM_pos : 0 < M := by
            by_contra h0
            have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
            subst hM0
            simp only [Nat.cast_zero] at hα_le_M
            linarith
          exact_mod_cast hM_pos
        have : 0 < 32 * (C : ℝ) * (M : ℝ) / ε := by positivity
        -- Actually N ≥ 2 since R'/W ≥ 32CM/ε + 2 > 2!
        have h2lt : (2 : ℝ) < R' / W := by linarith
        have h2le : 2 ≤ N := Nat.le_floor h2lt.le
        exact_mod_cast h2le
      have hhalf : ε / (16 * (C : ℝ)) ≤ (ε / (32 * (C : ℝ))) * (N : ℝ) := by
        have : (2 : ℝ) * (ε / (32 * (C : ℝ))) = ε / (16 * (C : ℝ)) := by ring
        nlinarith [show 0 < ε / (32 * (C : ℝ)) by positivity]
      have h2x : (ε / (32 * (C : ℝ))) * (N : ℝ) + (ε / (32 * (C : ℝ))) * (N : ℝ) =
          (ε / (16 * (C : ℝ))) * (N : ℝ) := by ring
      linarith
    have h4 : (α + ε / (16 * (C : ℝ))) * (((N : ℝ) + 1) * W) ≤
        (α + ε / (8 * (C : ℝ))) * ((N : ℝ) * W) := by
      have : (α + ε / (16 * (C : ℝ))) * (((N : ℝ) + 1) * W) =
          (α + ε / (16 * (C : ℝ))) * ((N : ℝ) * W) + (α + ε / (16 * (C : ℝ))) * W := by ring
      rw [this]
      have hadd : (α + ε / (16 * (C : ℝ))) * W ≤ (ε / (16 * (C : ℝ))) * (N : ℝ) * W :=
        mul_le_mul_of_nonneg_right h3 hW_pos.le
      have : (α + ε / (16 * (C : ℝ))) * ((N : ℝ) * W) + (ε / (16 * (C : ℝ))) * (N : ℝ) * W =
          (α + ε / (8 * (C : ℝ))) * ((N : ℝ) * W) := by ring
      linarith
    exact h1.trans (hR'_card.trans (h2.trans h4))
  -- Partition [x₀, x₀ + N W) into N blocks; by pigeonhole at least one block is good!
  have hsum_blocks : ((Λ ∩ Ico x₀ (x₀ + (N : ℝ) * W)).ncard : ℝ) =
      ∑ i ∈ Finset.range N, ((Λ ∩ Ico (x₀ + (i : ℝ) * W) (x₀ + ((i : ℝ) + 1) * W)).ncard : ℝ) := by
    have hnat : ∀ n : ℕ, (Λ ∩ Ico x₀ (x₀ + (n : ℝ) * W)).ncard =
        ∑ i ∈ Finset.range n, (Λ ∩ Ico (x₀ + (i : ℝ) * W) (x₀ + ((i : ℝ) + 1) * W)).ncard := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsplit := ncard_Ico_split hM (a := x₀) (c := x₀ + (k : ℝ) * W)
          (b := x₀ + ((k + 1 : ℕ) : ℝ) * W)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
          (by push_cast; nlinarith)
        rw [hsplit]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
    exact_mod_cast hnat N
  -- If all N blocks were bad, the sum would strictly exceed the upper bound!
  by_contra hall_bad
  push Not at hall_bad
  have hall_bad' : ∀ i ∈ Finset.range N,
      (α - δ) * W + (ε / 2) * (L : ℝ) ≤
        ((Λ ∩ Ico (x₀ + (i : ℝ) * W) (x₀ + ((i : ℝ) + 1) * W)).ncard : ℝ) := by
    intro i _
    obtain ⟨s, hs1, hs2, hbad⟩ := hall_bad L (x₀ + (i : ℝ) * W) hL_ge_Lmin hL_ge_eps hL_ge_D
    have hlow := hsub_low s
    have hgt : (α + ε) * (L : ℝ) < ((Λ ∩ Ico s (s + (L : ℝ))).ncard : ℝ) := hbad hlow
    have hW_eq : x₀ + (i : ℝ) * W + W = x₀ + ((i : ℝ) + 1) * W := by ring
    have hb := hbad_bound (x₀ + (i : ℝ) * W) ⟨s, hs1, by linarith, hgt⟩
    rwa [hW_eq] at hb
  have hsum_ge : (N : ℝ) * ((α - δ) * W + (ε / 2) * (L : ℝ)) ≤
      ((Λ ∩ Ico x₀ (x₀ + (N : ℝ) * W)).ncard : ℝ) := by
    rw [hsum_blocks]
    calc (N : ℝ) * ((α - δ) * W + (ε / 2) * (L : ℝ))
        = ∑ _i ∈ Finset.range N, ((α - δ) * W + (ε / 2) * (L : ℝ)) := by simp; ring
      _ ≤ ∑ i ∈ Finset.range N, ((Λ ∩ Ico (x₀ + (i : ℝ) * W) (x₀ + ((i : ℝ) + 1) * W)).ncard : ℝ) :=
          Finset.sum_le_sum hall_bad'
  have hcomb : (N : ℝ) * ((α - δ) * W + (ε / 2) * (L : ℝ)) ≤
      (N : ℝ) * ((α + ε / (8 * (C : ℝ))) * W) := by
    have h1 := hsum_ge.trans hI_upper
    have hring : (α + ε / (8 * (C : ℝ))) * ((N : ℝ) * W) = (N : ℝ) * ((α + ε / (8 * (C : ℝ))) * W) := by ring
    rwa [hring] at h1
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcancel : (α - δ) * W + (ε / 2) * (L : ℝ) ≤ (α + ε / (8 * (C : ℝ))) * W :=
    le_of_mul_le_mul_left hcomb hN_pos_real
  have hδW : δ * W ≤ (ε / (8 * (C : ℝ))) * W := mul_le_mul_of_nonneg_right hδ_le_eps hW_pos.le
  have hεW : (ε / (8 * (C : ℝ))) * W = (ε / 8) * (L : ℝ) := by
    dsimp [W]; field_simp
  have hcontra : (ε / 2) * (L : ℝ) ≤ (ε / 4) * (L : ℝ) := by
    have h1 : (α - δ) * W = α * W - δ * W := by ring
    have h2 : (α + ε / (8 * (C : ℝ))) * W = α * W + (ε / (8 * (C : ℝ))) * W := by ring
    rw [h1, h2, hεW] at hcancel
    rw [hεW] at hδW
    linarith
  have hpos_eL : 0 < ε * (L : ℝ) := mul_pos hε hL_pos
  linarith

end KLLevelZero.Lane2
end