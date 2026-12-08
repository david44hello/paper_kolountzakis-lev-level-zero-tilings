/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import KLLevelZero.Defs.DensityAndTiling

/-!
# Shared Analytic Utilities for Lane 2 (Density, Tail Decay, Fourier Pairing, Bump Functions)

Reusable Mathlib-only lemmas for Sections 1 (`Cor 1.2`), 3 (`Lem 3.1`, `Lem 3.2`, `Thm 2`,
`Prop 3.5`), and 4 (`Thm 3`).
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-! ### Bounded-Density Counting & `ℤ`-Fiber Decomposition -/

lemma BoundedDensity1D.finite_Ico {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (a b : ℝ) : (Λ ∩ Ico a b).Finite := by
  by_cases hab : a < b
  · have hsub : Λ ∩ Ico a b ⊆ ⋃ k ∈ Finset.range (Nat.ceil (b - a)),
        (Λ ∩ Ico (a + (k : ℝ)) (a + (k : ℝ) + 1)) := by
      intro y ⟨hyΛ, hya, hyb⟩
      simp only [mem_iUnion, Finset.mem_range]
      refine ⟨Nat.floor (y - a), ?_, hyΛ, ?_, ?_⟩
      · have h1 : (Nat.floor (y - a) : ℝ) ≤ y - a := Nat.floor_le (sub_nonneg.mpr hya)
        have h2 : y - a < b - a := by linarith
        have h3 : (Nat.floor (y - a) : ℝ) < (Nat.ceil (b - a) : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (Nat.le_ceil (b - a))
        exact_mod_cast h3
      · have h1 : (Nat.floor (y - a) : ℝ) ≤ y - a := Nat.floor_le (sub_nonneg.mpr hya)
        linarith
      · have h1 : y - a < (Nat.floor (y - a) : ℝ) + 1 := Nat.lt_floor_add_one (y - a)
        linarith
    exact ((Finset.range (Nat.ceil (b - a))).finite_toSet.biUnion
      (fun k _ => (hM (a + k)).1)).subset hsub
  · have : Ico a b = ∅ := Ico_eq_empty hab
    rw [this, inter_empty]
    exact finite_empty

lemma BoundedDensity1D.ncard_Ico_le_nat {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (x R : ℝ) :
    (Λ ∩ Ico x (x + R)).ncard ≤ M * Nat.ceil R := by
  have hsub : Λ ∩ Ico x (x + R) ⊆ ⋃ k ∈ Finset.range (Nat.ceil R),
      (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)) := by
    intro y ⟨hyΛ, hyx, hyR⟩
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨Nat.floor (y - x), ?_, hyΛ, ?_, ?_⟩
    · have h1 : (Nat.floor (y - x) : ℝ) ≤ y - x := Nat.floor_le (sub_nonneg.mpr hyx)
      have h2 : y - x < R := by linarith
      have h3 : (Nat.floor (y - x) : ℝ) < (Nat.ceil R : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (Nat.le_ceil R)
      exact_mod_cast h3
    · have h1 : (Nat.floor (y - x) : ℝ) ≤ y - x := Nat.floor_le (sub_nonneg.mpr hyx)
      linarith
    · have h1 : y - x < (Nat.floor (y - x) : ℝ) + 1 := Nat.lt_floor_add_one (y - x)
      linarith
  have hfin : (⋃ k ∈ Finset.range (Nat.ceil R),
      (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1))).Finite :=
    (Finset.range (Nat.ceil R)).finite_toSet.biUnion (fun k _ => (hM (x + k)).1)
  calc (Λ ∩ Ico x (x + R)).ncard
      ≤ (⋃ k ∈ Finset.range (Nat.ceil R),
          (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1))).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ k ∈ Finset.range (Nat.ceil R), (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1)).ncard := by
        induction (Finset.range (Nat.ceil R)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hset : (⋃ k ∈ insert a s, (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1))) =
              (Λ ∩ Ico (x + (a : ℝ)) (x + (a : ℝ) + 1)) ∪
              (⋃ k ∈ s, (Λ ∩ Ico (x + (k : ℝ)) (x + (k : ℝ) + 1))) := by
            ext z; simp
          rw [hset]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    _ ≤ ∑ _k ∈ Finset.range (Nat.ceil R), M :=
        Finset.sum_le_sum (fun k _ => (hM (x + k)).2)
    _ = M * Nat.ceil R := by simp [mul_comm]

lemma BoundedDensity1D.ncard_Ico_le_real {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (x R : ℝ) (hR : 0 ≤ R) :
    ((Λ ∩ Ico x (x + R)).ncard : ℝ) ≤ (M : ℝ) * (R + 1) := by
  have hnat := BoundedDensity1D.ncard_Ico_le_nat hM x R
  have h1 : ((Λ ∩ Ico x (x + R)).ncard : ℝ) ≤ (M : ℝ) * (Nat.ceil R : ℝ) := by
    exact_mod_cast hnat
  have h2 : (Nat.ceil R : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M))

lemma BoundedDensity1D.finite_Icc {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (a b : ℝ) : (Λ ∩ Icc a b).Finite := by
  have hsub : Λ ∩ Icc a b ⊆ Λ ∩ Ico a (b + 1) := by
    intro y ⟨hyΛ, hya, hyb⟩; exact ⟨hyΛ, hya, by linarith⟩
  exact (BoundedDensity1D.finite_Ico hM a (b + 1)).subset hsub

lemma BoundedDensity1D.ncard_Icc_le_real {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (a b : ℝ) (hab : a ≤ b) :
    ((Λ ∩ Icc a b).ncard : ℝ) ≤ (M : ℝ) * (b - a + 2) := by
  have hsub : Λ ∩ Icc a b ⊆ Λ ∩ Ico a (a + (b - a + 1)) := by
    intro y ⟨hyΛ, hya, hyb⟩; exact ⟨hyΛ, hya, by linarith⟩
  have hfin := BoundedDensity1D.finite_Ico hM a (a + (b - a + 1))
  have h1 : ((Λ ∩ Icc a b).ncard : ℝ) ≤ ((Λ ∩ Ico a (a + (b - a + 1))).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have h2 := BoundedDensity1D.ncard_Ico_le_real hM a (b - a + 1) (by linarith)
  linarith

lemma BoundedDensity1D.countable {Λ : Set ℝ} (hBD : BoundedDensity1D Λ) : Λ.Countable := by
  rcases hBD with ⟨M, hM⟩
  have hsub : Λ ⊆ ⋃ k : ℤ, (Λ ∩ Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    simp only [mem_iUnion]
    exact ⟨Int.floor x, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hunion : (⋃ k : ℤ, (Λ ∩ Ico (k : ℝ) ((k : ℝ) + 1))).Countable :=
    Set.countable_iUnion (fun k : ℤ => (hM k).1.countable)
  exact hunion.mono hsub

lemma BoundedDensity1D.translate {Λ : Set ℝ} (hBD : BoundedDensity1D Λ) (x₀ : ℝ) :
    BoundedDensity1D ((fun y => y - x₀) '' Λ) := by
  rcases hBD with ⟨M, hM⟩
  refine ⟨M, fun x => ?_⟩
  have heq : ((fun y => y - x₀) '' Λ) ∩ Ico x (x + 1) =
      (fun y => y - x₀) '' (Λ ∩ Ico (x + x₀) (x + x₀ + 1)) := by
    ext z
    constructor
    · rintro ⟨⟨y, hyΛ, rfl⟩, hzx, hzx1⟩
      exact ⟨y, ⟨hyΛ, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨hyΛ, hy1, hy2⟩, rfl⟩
      exact ⟨⟨y, hyΛ, rfl⟩, by linarith, by linarith⟩
  rw [heq]
  have hinj : Function.Injective (fun y : ℝ => y - x₀) := sub_left_injective
  refine ⟨(hM (x + x₀)).1.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj]
  exact (hM (x + x₀)).2

/-- Helper: `1 + |x - y| ≥ (1 + |j|) / 2` whenever `Int.floor (y - x) = j`. -/
lemma one_add_abs_ge_half_of_floor {x y : ℝ} {j : ℤ} (hj : Int.floor (y - x) = j) :
    (1 + |(j : ℝ)|) / 2 ≤ 1 + |x - y| := by
  have h1 : (j : ℝ) ≤ y - x := hj ▸ Int.floor_le (y - x)
  have h2 : y - x < (j : ℝ) + 1 := hj ▸ Int.lt_floor_add_one (y - x)
  have hxy : |x - y| = |y - x| := abs_sub_comm x y
  rw [hxy]
  by_cases hj0 : 0 ≤ j
  · have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
    rw [abs_of_nonneg hjr, abs_of_nonneg (hjr.trans h1)]
    linarith
  · push Not at hj0
    have hjle : j ≤ -1 := Int.le_sub_one_of_lt hj0
    have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hjle
    rw [abs_of_nonpos (by linarith : (j : ℝ) ≤ 0)]
    have hneg : |y - x| ≥ -(j : ℝ) - 1 := by
      have := neg_le_abs (y - x)
      linarith
    linarith

lemma summable_inv_one_add_abs_int_sq :
    Summable (fun j : ℤ => (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h0
    refine hshift.congr (fun n => ?_)
    push_cast; ring
  have hpos : Summable (fun n : ℕ => (1 : ℝ) / (1 + |((n : ℤ) : ℝ)|) ^ 2) := by
    refine hnat.congr (fun n => ?_)
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hneg : Summable (fun n : ℕ => (1 : ℝ) / (1 + |((-(n : ℤ) : ℤ) : ℝ)|) ^ 2) := by
    refine hnat.congr (fun n => ?_)
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

/-- For any bounded-density set `Λ` and any `g : ℝ → ℝ` satisfying `0 ≤ g t ≤ C / (1 + |t|)^2`,
the sum `∑' y : Λ, g (x - y)` is summable and uniformly bounded in `x`. -/
lemma BoundedDensity1D.summable_and_tsum_le_of_decay_sq {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {g : ℝ → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ t : ℝ, g t ≤ C / (1 + |t|) ^ 2)
    (x : ℝ) :
    Summable (fun y : Λ => g (x - (y : ℝ))) ∧
    (∑' y : Λ, g (x - (y : ℝ))) ≤
      (M : ℝ) * (4 * C) * (∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
  let f : Λ → ℤ := fun y => Int.floor ((y : ℝ) - x)
  have hfiber_fin : ∀ j : ℤ, Finite {y : Λ // f y = j} := by
    intro j
    have hfin := (hM (x + j)).1
    let emb : {y : Λ // f y = j} → (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) := fun ⟨y, hy⟩ =>
      ⟨y.1, y.2, by
        have h1 : (j : ℝ) ≤ (y : ℝ) - x := hy ▸ Int.floor_le ((y : ℝ) - x)
        have h2 : (y : ℝ) - x < (j : ℝ) + 1 := hy ▸ Int.lt_floor_add_one ((y : ℝ) - x)
        exact ⟨by linarith, by linarith⟩⟩
    have hinj : Function.Injective emb := by
      intro a b hab
      have hval : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun p : (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) => (p : ℝ)) hab
      exact Subtype.ext (Subtype.ext hval)
    have : Finite (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) := hfin.to_subtype
    exact Finite.of_injective emb hinj
  have hfiber_sum : ∀ j : ℤ,
      (∑' y : {z : Λ // f z = j}, g (x - (y.1 : ℝ))) ≤
        (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
    intro j
    let : Fintype {z : Λ // f z = j} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hpt : ∀ y : {z : Λ // f z = j},
        g (x - (y.1 : ℝ)) ≤ (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
      intro y
      have hge := one_add_abs_ge_half_of_floor y.2
      have hpos : 0 < (1 + |(j : ℝ)|) / 2 := by positivity
      have hsq : ((1 + |(j : ℝ)|) / 2) ^ 2 ≤ (1 + |x - (y.1 : ℝ)|) ^ 2 :=
        pow_le_pow_left₀ hpos.le hge 2
      calc g (x - (y.1 : ℝ))
          ≤ C / (1 + |x - (y.1 : ℝ)|) ^ 2 := hg_bound _
        _ ≤ C / ((1 + |(j : ℝ)|) / 2) ^ 2 :=
            div_le_div_of_nonneg_left hC (pow_pos hpos 2) hsq
        _ = (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
            have hne : (1 + |(j : ℝ)|) ≠ 0 := by positivity
            field_simp [hne]; ring
    have hcard : Fintype.card {z : Λ // f z = j} ≤ M := by
      let emb : {z : Λ // f z = j} → (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) := fun ⟨y, hy⟩ =>
        ⟨y.1, y.2, by
          have h1 : (j : ℝ) ≤ (y : ℝ) - x := hy ▸ Int.floor_le ((y : ℝ) - x)
          have h2 : (y : ℝ) - x < (j : ℝ) + 1 := hy ▸ Int.lt_floor_add_one ((y : ℝ) - x)
          exact ⟨by linarith, by linarith⟩⟩
      have hinj : Function.Injective emb := by
        intro a b hab
        have hval : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun p : (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) => (p : ℝ)) hab
        exact Subtype.ext (Subtype.ext hval)
      let : Fintype (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) := (hM (x + j)).1.fintype
      calc Fintype.card {z : Λ // f z = j}
          ≤ Fintype.card (Λ ∩ Ico (x + j) (x + j + 1) : Set ℝ) :=
            Fintype.card_le_of_injective emb hinj
        _ = (Λ ∩ Ico (x + j) (x + j + 1)).ncard := by
            rw [Set.ncard_eq_toFinset_card _ (hM (x + j)).1]
            exact (Set.Finite.card_toFinset _).symm
        _ ≤ M := (hM (x + j)).2
    calc ∑ y : {z : Λ // f z = j}, g (x - (y.1 : ℝ))
        ≤ ∑ _y : {z : Λ // f z = j}, (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) :=
          Finset.sum_le_sum (fun y _ => hpt y)
      _ = (Fintype.card {z : Λ // f z = j} : ℝ) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) := by
          simp
      _ ≤ (M : ℝ) * ((4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hcard
          · positivity
      _ = (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by ring
  have hsum_j : Summable (fun j : ℤ => ∑' y : {z : Λ // f z = j}, g (x - (y.1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun y => hg_nonneg _)) hfiber_sum ?_
    exact summable_inv_one_add_abs_int_sq.mul_left ((M : ℝ) * (4 * C))
  have hsum_sigma : Summable (fun p : (j : ℤ) × {z : Λ // f z = j} => g (x - (p.2.1 : ℝ))) := by
    refine (summable_sigma_of_nonneg (fun p => hg_nonneg _)).mpr ⟨?_, hsum_j⟩
    intro j
    have := hfiber_fin j
    exact Summable.of_finite
  have hsum_Λ : Summable (fun y : Λ => g (x - (y : ℝ))) :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mp hsum_sigma
  refine ⟨hsum_Λ, ?_⟩
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq (fun y : Λ => g (x - (y : ℝ)))]
  have heq_sigma : (fun c : (j : ℤ) × {z : Λ // f z = j} =>
      g (x - ((Equiv.sigmaFiberEquiv f c : Λ) : ℝ))) =
      (fun p : (j : ℤ) × {z : Λ // f z = j} => g (x - (p.2.1 : ℝ))) := rfl
  rw [heq_sigma, hsum_sigma.tsum_sigma']
  · calc (∑' j : ℤ, ∑' y : {z : Λ // f z = j}, g (x - (y.1 : ℝ)))
        ≤ ∑' j : ℤ, (M : ℝ) * (4 * C) * ((1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) :=
          hsum_j.tsum_le_tsum hfiber_sum (summable_inv_one_add_abs_int_sq.mul_left _)
      _ = (M : ℝ) * (4 * C) * (∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := tsum_mul_left
  · intro j
    have := hfiber_fin j
    exact Summable.of_finite

/-- Uniform centered tail decay for any `g : ℝ → ℝ` with `0 ≤ g t ≤ C / (1 + |t|)^3`. -/
lemma BoundedDensity1D.tsum_tail_le_of_decay_cube {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {g : ℝ → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ t : ℝ, g t ≤ C / (1 + |t|) ^ 3)
    (T : ℝ) (hT : 0 ≤ T) (x : ℝ) :
    (∑' y : {z : Λ // T < |(z : ℝ) - x|}, g (x - (y.1 : ℝ))) ≤
      (M : ℝ) * (4 * (C / (1 + T))) * (∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
  let gT : ℝ → ℝ := fun t => if T < |t| then g t else 0
  have hgT_nonneg : ∀ t, 0 ≤ gT t := fun t => by
    dsimp [gT]; split_ifs; exact hg_nonneg t; exact le_rfl
  have hgT_bound : ∀ t, gT t ≤ (C / (1 + T)) / (1 + |t|) ^ 2 := by
    intro t
    dsimp [gT]
    split_ifs with ht
    · have h1 : 1 + T ≤ 1 + |t| := by linarith
      have hpos1 : 0 < 1 + T := by linarith
      have hpos2 : 0 < 1 + |t| := by positivity
      calc g t ≤ C / (1 + |t|) ^ 3 := hg_bound t
        _ = (C / (1 + |t|)) / (1 + |t|) ^ 2 := by field_simp
        _ ≤ (C / (1 + T)) / (1 + |t|) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_left hC hpos1 h1
    · positivity
  have hmain := BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM hgT_nonneg
    (by positivity : 0 ≤ C / (1 + T)) hgT_bound x
  have heq : (∑' y : {z : Λ // T < |(z : ℝ) - x|}, g (x - (y.1 : ℝ))) =
      ∑' y : Λ, gT (x - (y : ℝ)) := by
    have hsub := tsum_subtype (s := {z : Λ | T < |(z : ℝ) - x|}) (f := fun z : Λ => g (x - (z : ℝ)))
    change (∑' y : ({z : Λ | T < |(z : ℝ) - x|} : Set Λ), g (x - (y.1 : ℝ))) = _
    rw [hsub]
    congr 1
    ext z
    simp [Set.indicator, gT, abs_sub_comm]
  rw [heq]
  exact hmain.2

/-- Any Schwartz function `f : 𝓢(ℝ, ℂ)` satisfies `‖f t‖ ≤ C / (1 + |t|)^3` for some `C ≥ 0`. -/
lemma schwartz_decay_cube (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖f t‖ ≤ C / (1 + |t|) ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  obtain ⟨C₃, hC₃⟩ := f.decay' 3 0
  set B₀ : ℝ := max 0 C₀
  set B₃ : ℝ := max 0 C₃
  refine ⟨8 * (B₀ + B₃), by positivity, fun t => ?_⟩
  have h0 : ‖f t‖ ≤ B₀ :=
    (show ‖f.toFun t‖ ≤ C₀ by simpa using hC₀ t).trans (le_max_right 0 C₀)
  have h3 : |t| ^ 3 * ‖f t‖ ≤ B₃ :=
    (show |t| ^ 3 * ‖f.toFun t‖ ≤ C₃ by simpa [Real.norm_eq_abs] using hC₃ t).trans (le_max_right 0 C₃)
  have hpow : (1 + |t|) ^ 3 ≤ 8 * (1 + |t| ^ 3) := by
    have ht : 0 ≤ |t| := abs_nonneg t
    nlinarith [sq_nonneg (|t| - 1)]
  have hprod : (1 + |t|) ^ 3 * ‖f t‖ ≤ 8 * (B₀ + B₃) :=
    calc (1 + |t|) ^ 3 * ‖f t‖
        ≤ 8 * (1 + |t| ^ 3) * ‖f t‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 8 * (‖f t‖ + |t| ^ 3 * ‖f t‖) := by ring
      _ ≤ 8 * (B₀ + B₃) := by linarith
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Any Schwartz function `f : 𝓢(ℝ, ℂ)` with pointwise sum `∑' y : Λ, f (x - y) = w` over a
bounded-density set `Λ` automatically satisfies `TilesEverywhereWithTail1D`. -/
lemma BoundedDensity1D.tilesEverywhereWithTail_of_schwartz {Λ : Set ℝ}
    (hBD : BoundedDensity1D Λ) (f : 𝓢(ℝ, ℂ)) (w : ℂ)
    (hsum : ∀ x : ℝ, (∑' y : Λ, f (x - (y : ℝ))) = w) :
    TilesEverywhereWithTail1D (fun x => f x) Λ w := by
  rcases hBD with ⟨M, hM⟩
  obtain ⟨C, hC, hdecay3⟩ := schwartz_decay_cube f
  have hdecay2 : ∀ t : ℝ, ‖f t‖ ≤ C / (1 + |t|) ^ 2 := fun t => by
    have h1 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by
      have ht : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      nlinarith
    exact (hdecay3 t).trans (div_le_div_of_nonneg_left hC (by positivity) h1)
  set S₂ : ℝ := ∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg (fun _ => by positivity)
  refine ⟨fun x => ⟨(BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
      (fun _ => norm_nonneg _) hC hdecay2 x).1, hsum x⟩, ?_, ?_⟩
  · intro ε hε
    set A : ℝ := (M : ℝ) * (4 * C) * S₂
    have hA : 0 ≤ A := by positivity
    refine ⟨max 1 (A / ε), by positivity, fun x => ?_⟩
    have hTpos : 0 ≤ max 1 (A / ε) := by positivity
    have htail := BoundedDensity1D.tsum_tail_le_of_decay_cube hM
      (fun _ => norm_nonneg _) hC hdecay3 (max 1 (A / ε)) hTpos x
    have hbound : (M : ℝ) * (4 * (C / (1 + max 1 (A / ε)))) * S₂ = A / (1 + max 1 (A / ε)) := by
      dsimp [A]; ring
    rw [hbound] at htail
    have hden : A / ε < 1 + max 1 (A / ε) := by linarith [le_max_right 1 (A / ε)]
    have hlt : A / (1 + max 1 (A / ε)) < ε := by
      rw [div_lt_iff₀ (by linarith [le_max_left 1 (A / ε)])]
      have := (div_lt_iff₀ hε).mp hden
      linarith
    exact lt_of_le_of_lt htail hlt
  · intro K hK ε hε
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set B₀ : ℝ := max 0 B
    set A : ℝ := (M : ℝ) * (4 * C) * S₂
    have hA : 0 ≤ A := by positivity
    set T : ℝ := max 1 (A / ε)
    refine ⟨B₀ + T, by positivity, fun x hxK => ?_⟩
    have hxB : |x| ≤ B₀ := by
      have hx' : dist x 0 ≤ B := by simpa using hB hxK
      rw [Real.dist_eq, sub_zero] at hx'
      exact hx'.trans (le_max_right 0 B)
    have hsub : {z : Λ | B₀ + T < |(z : ℝ)|} ⊆ {z : Λ | T < |(z : ℝ) - x|} := by
      intro z hz
      have hz' : B₀ + T < |(z : ℝ)| := hz
      have htri : |(z : ℝ)| ≤ |(z : ℝ) - x| + |x| := by
        simpa [sub_add_cancel] using abs_add_le ((z : ℝ) - x) x
      show T < |(z : ℝ) - x|
      linarith
    have hsum_all := (BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
      (fun _ => norm_nonneg _) hC hdecay2 x).1
    have hle : (∑' y : {z : Λ // B₀ + T < |(z : ℝ)|}, ‖f (x - (y.1 : ℝ))‖) ≤
        (∑' y : {z : Λ // T < |(z : ℝ) - x|}, ‖f (x - (y.1 : ℝ))‖) := by
      have h1 := tsum_subtype (s := {z : Λ | B₀ + T < |(z : ℝ)|}) (f := fun z : Λ => ‖f (x - (z : ℝ))‖)
      have h2 := tsum_subtype (s := {z : Λ | T < |(z : ℝ) - x|}) (f := fun z : Λ => ‖f (x - (z : ℝ))‖)
      change (∑' y : ({z : Λ | B₀ + T < |(z : ℝ)|} : Set Λ), ‖f (x - (y.1 : ℝ))‖) ≤
        (∑' y : ({z : Λ | T < |(z : ℝ) - x|} : Set Λ), ‖f (x - (y.1 : ℝ))‖)
      rw [h1, h2]
      refine (hsum_all.indicator _).tsum_le_tsum ?_ (hsum_all.indicator _)
      intro z
      exact Set.indicator_le_indicator_of_subset hsub (fun _ => norm_nonneg _) z
    have htail := BoundedDensity1D.tsum_tail_le_of_decay_cube hM
      (fun _ => norm_nonneg _) hC hdecay3 T (by positivity) x
    have hbound : (M : ℝ) * (4 * (C / (1 + T))) * S₂ = A / (1 + T) := by
      dsimp [A]; ring
    rw [hbound] at htail
    have hden : A / ε < 1 + T := by linarith [le_max_right 1 (A / ε)]
    have hlt : A / (1 + T) < ε := by
      rw [div_lt_iff₀ (by linarith [le_max_left 1 (A / ε)])]
      have := (div_lt_iff₀ hε).mp hden
      linarith
    exact lt_of_le_of_lt (hle.trans htail) hlt

/-! ### Beurling Density Spectrum Properties -/

lemma beurlingSpectrum1D_mem_bounds {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {L : ℝ} (hL : L ∈ beurlingSpectrum1D Λ) :
    0 ≤ L ∧ L ≤ (M : ℝ) := by
  rcases hL with ⟨x, R, hR, hlim⟩
  have hge0 : ∀ᶠ m in atTop, (0 : ℝ) ≤ ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m := by
    filter_upwards [hR.eventually_ge_atTop (1 : ℝ)] with m hm
    positivity
  have hleM : ∀ᶠ m in atTop,
      ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m ≤ (M : ℝ) + (M : ℝ) / R m := by
    filter_upwards [hR.eventually_ge_atTop (1 : ℝ)] with m hm
    have hpos : 0 < R m := by linarith
    have hnc := BoundedDensity1D.ncard_Ico_le_real hM (x m) (R m) hpos.le
    calc ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m
        ≤ ((M : ℝ) * (R m + 1)) / R m := div_le_div_of_nonneg_right hnc hpos.le
      _ = (M : ℝ) + (M : ℝ) / R m := by field_simp
  have hlim_rhs : Tendsto (fun m => (M : ℝ) + (M : ℝ) / R m) atTop (nhds ((M : ℝ) + 0)) := by
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hR)
  rw [add_zero] at hlim_rhs
  exact ⟨ge_of_tendsto hlim hge0, le_of_tendsto_of_tendsto hlim hlim_rhs hleM⟩

lemma beurlingSpectrum1D_nonempty {Λ : Set ℝ} (hBD : BoundedDensity1D Λ) :
    (beurlingSpectrum1D Λ).Nonempty := by
  rcases hBD with ⟨M, hM⟩
  let a : ℕ → ℝ := fun m => ((Λ ∩ Ico (0 : ℝ) ((m : ℝ) + 1)).ncard : ℝ) / ((m : ℝ) + 1)
  have ha_mem : ∀ m : ℕ, a m ∈ Icc (0 : ℝ) (2 * (M : ℝ)) := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨by positivity, ?_⟩
    have hnc := BoundedDensity1D.ncard_Ico_le_real hM 0 ((m : ℝ) + 1) hpos.le
    rw [zero_add] at hnc
    have h1 : a m ≤ (M : ℝ) * ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right hnc hpos.le
    have h2 : (m : ℝ) + 1 + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    calc a m ≤ (M : ℝ) * ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) := h1
      _ ≤ (M : ℝ) * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)) hpos.le
      _ = 2 * (M : ℝ) := by field_simp
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  refine ⟨L, fun _ => 0, fun m => ((φ m : ℝ) + 1), ?_, ?_⟩
  · have hnat : Tendsto (fun m => (φ m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    exact Filter.tendsto_atTop_add_const_right atTop 1 hnat
  · simpa only [a, Function.comp_def, zero_add] using hφ_lim

lemma hasUniformDensity1D_beurlingSpectrum_eq {Λ : Set ℝ} {D : ℝ}
    (hU : HasUniformDensity1D Λ D) :
    beurlingSpectrum1D Λ = {D} := by
  ext L
  constructor
  · rintro ⟨x, R, hR, hlim⟩
    rw [mem_singleton_iff]
    refine tendsto_nhds_unique hlim ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, _, hR₀⟩ := hU ε hε
    obtain ⟨N, hN⟩ := (hR.eventually_ge_atTop R₀).exists_forall_of_atTop
    exact ⟨N, fun m hm => by simpa [Real.dist_eq] using hR₀ (R m) (hN m hm) (x m)⟩
  · rintro rfl
    refine ⟨fun _ => 0, fun m => (m : ℝ) + 1,
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, _, hR₀⟩ := hU ε hε
    refine ⟨Nat.ceil R₀, fun m hm => ?_⟩
    have hm' : R₀ ≤ (m : ℝ) + 1 := by
      have : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
      have : (Nat.ceil R₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    simpa [Real.dist_eq, zero_add] using hR₀ ((m : ℝ) + 1) hm' 0

lemma hasUniformDensity1D_lower_and_upper_eq {Λ : Set ℝ} {D : ℝ}
    (hU : HasUniformDensity1D Λ D) :
    lowerBeurlingDensity1D Λ = D ∧ upperBeurlingDensity1D Λ = D := by
  have h := hasUniformDensity1D_beurlingSpectrum_eq hU
  simp [lowerBeurlingDensity1D, upperBeurlingDensity1D, h]

lemma lowerBeurlingDensity1D_eventually_le {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ x : ℝ, ∀ r : ℝ, r₀ ≤ r →
      (lowerBeurlingDensity1D Λ - δ) * r ≤ ((Λ ∩ Ico x (x + r)).ncard : ℝ) := by
  rcases hBD with ⟨M, hM⟩
  by_contra hcontra
  push Not at hcontra
  have hex : ∀ m : ℕ, ∃ x r : ℝ, ((m : ℝ) + 1) ≤ r ∧
      ((Λ ∩ Ico x (x + r)).ncard : ℝ) < (lowerBeurlingDensity1D Λ - δ) * r := by
    intro m
    obtain ⟨x, r, hr, hlt⟩ := hcontra ((m : ℝ) + 1) (by linarith)
    exact ⟨x, r, hr, hlt⟩
  choose x R hR_ge hlt using hex
  let a : ℕ → ℝ := fun m => ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m
  have ha_mem : ∀ m : ℕ, a m ∈ Icc (0 : ℝ) (2 * (M : ℝ)) := by
    intro m
    have hRpos : 1 ≤ R m := by linarith [hR_ge m]
    refine ⟨by positivity, ?_⟩
    have hnc := BoundedDensity1D.ncard_Ico_le_real hM (x m) (R m) (by linarith)
    calc a m ≤ (M : ℝ) * (R m + 1) / R m := div_le_div_of_nonneg_right hnc (by linarith)
      _ ≤ (M : ℝ) * (2 * R m) / R m := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
      _ = 2 * (M : ℝ) := by field_simp
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hR_top : Tendsto (R ∘ φ) atTop atTop := by
    refine tendsto_atTop_mono (fun m => hR_ge (φ m)) ?_
    exact Filter.tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hL_mem : L ∈ beurlingSpectrum1D Λ := ⟨x ∘ φ, R ∘ φ, hR_top, hφ_lim⟩
  have hL_le : L ≤ lowerBeurlingDensity1D Λ - δ := by
    refine le_of_tendsto hφ_lim (Eventually.of_forall fun m => ?_)
    have hRpos : 0 < R (φ m) := by linarith [hR_ge (φ m)]
    exact ((div_lt_iff₀ hRpos).mpr (hlt (φ m))).le
  have hbdd : BddBelow (beurlingSpectrum1D Λ) :=
    ⟨0, fun t ht => (beurlingSpectrum1D_mem_bounds hM ht).1⟩
  have hge : lowerBeurlingDensity1D Λ ≤ L := csInf_le hbdd hL_mem
  linarith

lemma lowerBeurlingDensity1D_exists_le {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {δ : ℝ} (hδ : 0 < δ) (R₀ : ℝ) :
    ∃ (x R : ℝ), R₀ ≤ R ∧ 0 < R ∧
      ((Λ ∩ Ico x (x + R)).ncard : ℝ) ≤ (lowerBeurlingDensity1D Λ + δ) * R := by
  have hne := beurlingSpectrum1D_nonempty hBD
  obtain ⟨L, hL_mem, hL_lt⟩ := exists_lt_of_csInf_lt hne
    (by linarith : lowerBeurlingDensity1D Λ < lowerBeurlingDensity1D Λ + δ / 2)
  rcases hL_mem with ⟨x, R, hR, hlim⟩
  have hev1 : ∀ᶠ m in atTop, max R₀ 1 ≤ R m := hR.eventually_ge_atTop (max R₀ 1)
  have hev2 : ∀ᶠ m in atTop, ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m < L + δ / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  have hRpos : 0 < R m := by linarith [le_max_right R₀ 1]
  refine ⟨x m, R m, (le_max_left R₀ 1).trans hm1, hRpos, ?_⟩
  have h1 : ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m ≤ lowerBeurlingDensity1D Λ + δ := by
    linarith
  exact (div_le_iff₀ hRpos).mp h1

lemma beurlingSpectrum1D_translate (Λ : Set ℝ) (x₀ : ℝ) :
    beurlingSpectrum1D ((fun y => y - x₀) '' Λ) = beurlingSpectrum1D Λ := by
  ext L
  have hcard : ∀ x R : ℝ,
      (((fun y => y - x₀) '' Λ) ∩ Ico x (x + R)).ncard = (Λ ∩ Ico (x + x₀) (x + x₀ + R)).ncard := by
    intro x R
    have heq : ((fun y => y - x₀) '' Λ) ∩ Ico x (x + R) =
        (fun y => y - x₀) '' (Λ ∩ Ico (x + x₀) (x + x₀ + R)) := by
      ext z
      constructor
      · rintro ⟨⟨y, hyΛ, rfl⟩, h1, h2⟩; exact ⟨y, ⟨hyΛ, by linarith, by linarith⟩, rfl⟩
      · rintro ⟨y, ⟨hyΛ, h1, h2⟩, rfl⟩; exact ⟨⟨y, hyΛ, rfl⟩, by linarith, by linarith⟩
    rw [heq, Set.ncard_image_of_injective _ sub_left_injective]
  constructor
  · rintro ⟨x, R, hR, hlim⟩
    exact ⟨fun m => x m + x₀, R, hR, by simpa [hcard] using hlim⟩
  · rintro ⟨x, R, hR, hlim⟩
    refine ⟨fun m => x m - x₀, R, hR, ?_⟩
    simpa [hcard, sub_add_cancel] using hlim

lemma lowerBeurlingDensity1D_translate (Λ : Set ℝ) (x₀ : ℝ) :
    lowerBeurlingDensity1D ((fun y => y - x₀) '' Λ) = lowerBeurlingDensity1D Λ := by
  simp [lowerBeurlingDensity1D, beurlingSpectrum1D_translate]

/-! ### Smooth Compactly Supported Functions, `deltaHatEval1D`, and Order-2 Bound -/

lemma fourier_eq_integral_cexp (φ : ℝ → ℂ) (t : ℝ) :
    𝓕 φ t = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * φ ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext ξ
  rw [smul_eq_mul]
  congr 2; push_cast; ring

/-- For any `φ ∈ L¹(ℝ)`, `‖𝓕 φ t‖ ≤ ∫ ‖φ‖`. -/
lemma norm_fourierIntegral_le_integral_norm {φ : ℝ → ℂ} (t : ℝ) :
    ‖𝓕 φ t‖ ≤ ∫ ξ : ℝ, ‖φ ξ‖ := by
  rw [fourier_eq_integral_cexp]
  calc ‖∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * φ ξ‖
      ≤ ∫ ξ : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * φ ξ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖φ ξ‖ := by
        congr 1; ext ξ
        rw [norm_mul]
        have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) =
            ((-2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `HasCompactSupport` is preserved by `iteratedDeriv`. -/
lemma hasCompactSupport_iteratedDeriv {φ : ℝ → ℂ} (hsupp : HasCompactSupport φ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using hsupp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Order-`≤ 2` IBP bound on `𝓕 φ t` for `φ ∈ C_c^∞(ℝ)`. -/
lemma norm_fourierIntegral_le_deriv2 {φ : ℝ → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (t : ℝ) :
    (2 * Real.pi * |t|) ^ 2 * ‖𝓕 φ t‖ ≤ ∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖ := by
  have hint : ∀ k : ℕ, Integrable (iteratedDeriv k φ) := fun k =>
    ((hdiff.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hsupp k))
  have hF2 := Real.fourier_iteratedDeriv (f := φ) (N := (⊤ : ℕ∞)) (n := 2) hdiff
    (fun k _ => hint k) (by simp)
  have hpt := congrFun hF2 t
  have hnorm : ‖𝓕 (iteratedDeriv 2 φ) t‖ = (2 * Real.pi * |t|) ^ 2 * ‖𝓕 φ t‖ := by
    rw [hpt]
    simp [norm_pow, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  rw [← hnorm]
  exact norm_fourierIntegral_le_integral_norm t

/-- Combined `O(1 / (1 + |t|)^2)` bound for `𝓕 φ t` when `φ ∈ C_c^∞(ℝ)`. -/
lemma norm_fourierIntegral_le_inv_sq {φ : ℝ → ℂ}
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (t : ℝ) :
    ‖𝓕 φ t‖ ≤ (2 * (∫ ξ : ℝ, ‖φ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖)) /
      (1 + |t|) ^ 2 := by
  have h0 : ‖𝓕 φ t‖ ≤ ∫ ξ : ℝ, ‖φ ξ‖ := norm_fourierIntegral_le_integral_norm t
  have h2 := norm_fourierIntegral_le_deriv2 hdiff hsupp t
  have hpi : (2 * Real.pi * |t|) ^ 2 = (4 * Real.pi ^ 2) * |t| ^ 2 := by ring
  rw [hpi] at h2
  have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + |t| ^ 2) := by nlinarith [sq_nonneg (|t| - 1)]
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  have h2' : |t| ^ 2 * ‖𝓕 φ t‖ ≤ (1 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖) := by
    rw [one_div_mul_eq_div, le_div_iff₀ h4pi]
    linarith
  have hprod : (1 + |t|) ^ 2 * ‖𝓕 φ t‖ ≤
      2 * (∫ ξ : ℝ, ‖φ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖) := by
    calc (1 + |t|) ^ 2 * ‖𝓕 φ t‖
        ≤ 2 * (1 + |t| ^ 2) * ‖𝓕 φ t‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _ = 2 * ‖𝓕 φ t‖ + 2 * (|t| ^ 2 * ‖𝓕 φ t‖) := by ring
      _ ≤ 2 * (∫ ξ : ℝ, ‖φ ξ‖) + 2 * ((1 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖)) := by
          linarith
      _ = 2 * (∫ ξ : ℝ, ‖φ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖) := by
          ring
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Summability and explicit `W^{2,1}` bound on `deltaHatEval1D Λ φ` for `φ ∈ C_c^∞(ℝ)`. -/
lemma BoundedDensity1D.summable_and_norm_deltaHatEval1D_le {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    Summable (fun y : Λ => ‖𝓕 φ (y : ℝ)‖) ∧
    ‖deltaHatEval1D Λ φ‖ ≤
      (M : ℝ) * (4 * (2 * (∫ ξ : ℝ, ‖φ ξ‖) +
        (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖))) *
      (∑' j : ℤ, (1 : ℝ) / (1 + |(j : ℝ)|) ^ 2) := by
  set C : ℝ := 2 * (∫ ξ : ℝ, ‖φ ξ‖) + (2 / (4 * Real.pi ^ 2)) * (∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖)
  have hC : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ ∫ ξ : ℝ, ‖φ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
    have h2 : 0 ≤ ∫ ξ : ℝ, ‖iteratedDeriv 2 φ ξ‖ := integral_nonneg (fun _ => norm_nonneg _)
    positivity
  have hdecay : ∀ t : ℝ, ‖𝓕 φ (-t)‖ ≤ C / (1 + |t|) ^ 2 := fun t => by
    simpa [abs_neg] using norm_fourierIntegral_le_inv_sq hdiff hsupp (-t)
  have hmain := BoundedDensity1D.summable_and_tsum_le_of_decay_sq hM
    (g := fun t => ‖𝓕 φ (-t)‖) (fun _ => norm_nonneg _) hC hdecay 0
  have hfun : (fun y : Λ => ‖𝓕 φ (-(0 - (y : ℝ)))‖) = (fun y : Λ => ‖𝓕 φ (y : ℝ)‖) := by
    ext y; simp
  rw [hfun] at hmain
  refine ⟨hmain.1, ?_⟩
  exact (norm_tsum_le_tsum_norm hmain.1).trans hmain.2

lemma summable_fourier_of_smoothCompact {Λ : Set ℝ}
    (hBD : BoundedDensity1D Λ) {U : Set ℝ} {φ : ℝ → ℂ} (hφ : IsSmoothCompactSupportIn U φ) :
    Summable (fun y : Λ => 𝓕 φ (y : ℝ)) := by
  rcases hBD with ⟨M, hM⟩
  exact (BoundedDensity1D.summable_and_norm_deltaHatEval1D_le hM hφ.1 hφ.2.1).1.of_norm

lemma fourier_add_apply {φ ψ : ℝ → ℂ} (hφ : Integrable φ) (hψ : Integrable ψ) (y : ℝ) :
    𝓕 (fun ξ => φ ξ + ψ ξ) y = 𝓕 φ y + 𝓕 ψ y := by
  rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp, fourier_eq_integral_cexp]
  have heq : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * (φ ξ + ψ ξ)) =
      (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * φ ξ +
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * ψ ξ) := by
    ext ξ; ring
  rw [heq]
  have hmul : ∀ f : ℝ → ℂ, Integrable f →
      Integrable (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) * f ξ) := by
    intro f hf
    refine Integrable.mono' hf.norm ?_ (Eventually.of_forall fun ξ => ?_)
    · refine (Continuous.aestronglyMeasurable ?_).mul hf.aestronglyMeasurable
      exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    · rw [norm_mul]
      have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ) =
          ((-2 * Real.pi * ξ * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact integral_add (hmul φ hφ) (hmul ψ hψ)

lemma fourier_const_mul_apply (c : ℂ) (φ : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun ξ => c * φ ξ) y = c * 𝓕 φ y := by
  rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_const_mul]
  congr 1; ext ξ; ring

lemma deltaHatEval1D_add {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {U : Set ℝ} {φ ψ : ℝ → ℂ}
    (hφ : IsSmoothCompactSupportIn U φ) (hψ : IsSmoothCompactSupportIn U ψ) :
    deltaHatEval1D Λ (fun ξ => φ ξ + ψ ξ) = deltaHatEval1D Λ φ + deltaHatEval1D Λ ψ := by
  have hint1 : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hint2 : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  simp only [deltaHatEval1D, fourier_add_apply hint1 hint2]
  exact (summable_fourier_of_smoothCompact hBD hφ).tsum_add
    (summable_fourier_of_smoothCompact hBD hψ)

lemma deltaHatEval1D_smul {Λ : Set ℝ} (c : ℂ) (φ : ℝ → ℂ) :
    deltaHatEval1D Λ (fun ξ => c * φ ξ) = c * deltaHatEval1D Λ φ := by
  simp only [deltaHatEval1D, fourier_const_mul_apply, tsum_mul_left]

lemma deltaHatEval1D_sub {Λ : Set ℝ} (hBD : BoundedDensity1D Λ)
    {U : Set ℝ} {φ ψ : ℝ → ℂ}
    (hφ : IsSmoothCompactSupportIn U φ) (hψ : IsSmoothCompactSupportIn U ψ) :
    deltaHatEval1D Λ (fun ξ => φ ξ - ψ ξ) = deltaHatEval1D Λ φ - deltaHatEval1D Λ ψ := by
  have hneg : IsSmoothCompactSupportIn U (fun ξ => (-1 : ℂ) * ψ ξ) := by
    refine ⟨contDiff_const.mul hψ.1, hψ.2.1.mul_left, ?_⟩
    exact Subset.trans (tsupport_mul_subset_right (f := fun _ => (-1 : ℂ)) (g := ψ)) hψ.2.2
  have heq : (fun ξ => φ ξ - ψ ξ) = (fun ξ => φ ξ + (-1 : ℂ) * ψ ξ) := by ext ξ; ring
  rw [heq, deltaHatEval1D_add hBD hφ hneg, deltaHatEval1D_smul]
  ring

/-- Translation invariance of `FourierVanishesOn1D`. -/
lemma fourierVanishesOn1D_translate {Λ : Set ℝ} {U : Set ℝ} (x₀ : ℝ)
    (hV : FourierVanishesOn1D Λ U) :
    FourierVanishesOn1D ((fun y => y - x₀) '' Λ) U := by
  intro φ hφ
  let ψ : ℝ → ℂ := fun ξ => φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    refine hφ.1.mul (Complex.contDiff_exp.comp ?_)
    exact contDiff_const.mul Complex.ofRealCLM.contDiff
  have hψ_supp : HasCompactSupport ψ := hφ.2.1.mul_right
  have hψ_tsupp : tsupport ψ ⊆ U :=
    Subset.trans (tsupport_mul_subset_left (f := φ) (g := _)) hφ.2.2
  have hF : ∀ y : ℝ, 𝓕 φ (y - x₀) = 𝓕 ψ y := fun y => by
    rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp]
    congr 1; ext ξ
    dsimp [ψ]
    calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((y - x₀ : ℝ) : ℂ)) * φ ξ
        = (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))) * φ ξ := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) *
            (φ ξ * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (ξ : ℂ))) := by ring
  have hbi : deltaHatEval1D ((fun y => y - x₀) '' Λ) φ = deltaHatEval1D Λ ψ := by
    let e : Λ ≃ ((fun y => y - x₀) '' Λ : Set ℝ) :=
      Equiv.Set.image (fun y => y - x₀) Λ sub_left_injective
    unfold deltaHatEval1D
    rw [← e.tsum_eq]
    congr 1; ext y
    exact hF y.1
  rw [hbi]
  exact hV ψ ⟨hψ_smooth, hψ_supp, hψ_tsupp⟩

/-! ### Explicit Smooth Bump & Cutoff Constructors -/

/-- Smooth real even nonnegative bump supported in `(-r, r)` with integral `1`. -/
lemma exists_smooth_even_bump {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo (-r) r ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ (-x) = ρ x) ∧ (∫ x : ℝ, ρ x) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  have hpos : 0 < ∫ x : ℝ, b x := b.integral_pos
  refine ⟨fun x => (∫ y : ℝ, b y)⁻¹ * b x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul b.contDiff
  · exact b.hasCompactSupport.mul_left
  · refine Subset.trans (tsupport_mul_subset_right (f := fun _ => (∫ y : ℝ, b y)⁻¹) (g := b)) ?_
    rw [b.tsupport_eq]
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    have hbr : b.rOut = 3 * r / 4 := rfl
    rw [hbr] at hx
    exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  · intro x; exact mul_nonneg (inv_nonneg.mpr hpos.le) b.nonneg
  · intro x
    exact congrArg ((∫ y : ℝ, b y)⁻¹ * ·) (by simpa using b.sub x)
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Smooth real cutoff `χ ∈ C_c^∞((-r, r))` with `χ ≡ 1` on `[-r/2, r/2]` and `0 ≤ χ ≤ 1`. -/
lemma exists_smooth_cutoff_origin {r : ℝ} (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo (-r) r ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, |x| ≤ r / 2 → χ x = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  refine ⟨fun x => b x, b.contDiff, b.hasCompactSupport, ?_,
    fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => b.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)⟩
  rw [b.tsupport_eq]
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  have hbr : b.rOut = 3 * r / 4 := rfl
  rw [hbr] at hx
  exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩

end KLLevelZero.Lane2
end