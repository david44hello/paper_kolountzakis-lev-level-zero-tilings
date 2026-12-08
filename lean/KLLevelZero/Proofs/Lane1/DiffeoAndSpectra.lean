/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.IntermediateValue
public import KLLevelZero.Proofs.Lane1.BumpAndCycle

/-!
# Density Spectra, Perturbation Invariance, and Proof of Lemma 2.1

Proves the bi-Lipschitz gap bounds, exact Beurling density spectrum `𝒜_Beur(Λ) = [Dmin, Dmax]`,
exact symmetric density spectrum `𝒜_sym(Λ) = [dmin, dmax]`, and perturbation invariance for
`‖α‖_∞ ≤ δ < 1 / (4 Dmax)`, assembling the 100%-unconditional proof `lem_2_1_diffeo_proof`.
-/

@[expose] public section

namespace KLLevelZero

namespace Lane1

open MeasureTheory Filter Topology Set

/-! ### Part 1: Bi-Lipschitz Bounds, Surjectivity, and Interval Counting for `cyclePhi` -/

lemma cyclePhi_sub_bounds {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax)
    {x y : ℝ} (hxy : x ≤ y) :
    umin * (y - x) ≤
      cyclePhi umin vmin vplus umax C₀ hC₀ y - cyclePhi umin vmin vplus umax C₀ hC₀ x ∧
    cyclePhi umin vmin vplus umax C₀ hC₀ y - cyclePhi umin vmin vplus umax C₀ hC₀ x ≤
      umax * (y - x) := by
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) 0 x)
    (hCont.intervalIntegrable (μ := volume) x y)
  have hDiff : cyclePhi umin vmin vplus umax C₀ hC₀ y - cyclePhi umin vmin vplus umax C₀ hC₀ x =
      ∫ τ in x..y, cyclePsi umin vmin vplus umax C₀ hC₀ τ := by
    unfold cyclePhi; linarith
  rw [hDiff]
  constructor
  · have hLow := intervalIntegral.integral_mono_on hxy
      intervalIntegrable_const (hCont.intervalIntegrable (μ := volume) x y)
      (fun τ _ => (cyclePsi_bounds hC₀ h1 h2 h3 τ).1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hLow
  · have hHi := intervalIntegral.integral_mono_on hxy
      (hCont.intervalIntegrable (μ := volume) x y) intervalIntegrable_const
      (fun τ _ => (cyclePsi_bounds hC₀ h1 h2 h3 τ).2)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hHi

lemma cyclePhi_surjective {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (humin : 0 < umin) (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    Function.Surjective (cyclePhi umin vmin vplus umax C₀ hC₀) := by
  intro y
  have hCont := (contDiff_cyclePhi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  set M : ℝ := (|y| + 1) / umin
  have hMpos : 0 < M := by positivity
  have hHi : y ≤ cyclePhi umin vmin vplus umax C₀ hC₀ M := by
    have hb := (cyclePhi_sub_bounds hC₀ h1 h2 h3 (le_of_lt hMpos)).1
    rw [cyclePhi_zero, sub_zero, sub_zero] at hb
    have hEq : umin * M = |y| + 1 := mul_div_cancel₀ _ (ne_of_gt humin)
    linarith [le_abs_self y]
  have hLo : cyclePhi umin vmin vplus umax C₀ hC₀ (-M) ≤ y := by
    rw [cyclePhi_odd]
    have hb := (cyclePhi_sub_bounds hC₀ h1 h2 h3 (le_of_lt hMpos)).1
    rw [cyclePhi_zero, sub_zero, sub_zero] at hb
    have hEq : umin * M = |y| + 1 := mul_div_cancel₀ _ (ne_of_gt humin)
    linarith [neg_abs_le y]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hCont.continuousOn ⟨hLo, hHi⟩
  exact ⟨t, ht⟩

lemma cyclePhi_tendsto_atTop {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (humin : 0 < umin) (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    Tendsto (cyclePhi umin vmin vplus umax C₀ hC₀) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B => ⟨max 0 (B / umin), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have hb := (cyclePhi_sub_bounds hC₀ h1 h2 h3 ht0).1
  rw [cyclePhi_zero, sub_zero, sub_zero] at hb
  have hB : B ≤ umin * t := by
    have := le_trans (le_max_right 0 (B / umin)) ht
    rwa [div_le_iff₀' humin] at this
  linarith

/-- Integer count in `[t₁, t₂)`: `t₂ - t₁ - 1 ≤ #{n : ℤ | t₁ ≤ n < t₂} ≤ t₂ - t₁ + 1`. -/
lemma int_Ico_card_bounds {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    let S : Set ℤ := {n : ℤ | t₁ ≤ (n : ℝ) ∧ (n : ℝ) < t₂}
    S.Finite ∧
    t₂ - t₁ - 1 ≤ (S.ncard : ℝ) ∧
    (S.ncard : ℝ) ≤ t₂ - t₁ + 1 := by
  intro S
  set a : ℤ := ⌈t₁⌉
  set b : ℤ := ⌈t₂⌉
  have ha_le : t₁ ≤ (a : ℝ) := Int.le_ceil t₁
  have ha_lt : (a : ℝ) < t₁ + 1 := Int.ceil_lt_add_one t₁
  have hb_le : t₂ ≤ (b : ℝ) := Int.le_ceil t₂
  have hb_lt : (b : ℝ) < t₂ + 1 := Int.ceil_lt_add_one t₂
  have hab : a ≤ b := Int.ceil_mono h
  have hEq : S = (Finset.Ico a b : Set ℤ) := by
    ext n
    simp only [S, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨Int.ceil_le.mpr h1, Int.lt_ceil.mpr h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨le_trans ha_le (Int.cast_le.mpr h1), Int.lt_ceil.mp h2⟩
  have hFin : S.Finite := by rw [hEq]; exact (Finset.Ico a b).finite_toSet
  have hCard : S.ncard = (b - a).toNat := by
    rw [hEq, Set.ncard_coe_finset, Int.card_Ico]
  have hCardReal : (S.ncard : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [hCard]
    have hnn : 0 ≤ b - a := sub_nonneg.mpr hab
    have : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hnn
    exact_mod_cast this
  refine ⟨hFin, ?_, ?_⟩ <;> linarith

/-- Exact integer count in `[-T, T]` for `T ≥ 0`: `2 * ⌊T⌋ + 1`. -/
lemma int_Icc_symm_card {T : ℝ} (hT : 0 ≤ T) :
    let S : Set ℤ := {n : ℤ | -T ≤ (n : ℝ) ∧ (n : ℝ) ≤ T}
    S.Finite ∧ (S.ncard : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by
  intro S
  set m : ℤ := ⌊T⌋
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hT
  have hEq : S = (Finset.Icc (-m) m : Set ℤ) := by
    ext n
    simp only [S, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, Int.le_floor.mpr h2⟩
      have hneg : (-n : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; linarith)
      omega
    · intro ⟨h1, h2⟩
      have hfm : (m : ℝ) ≤ T := Int.floor_le T
      have h1' : -(m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have h2' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
  have hFin : S.Finite := by rw [hEq]; exact (Finset.Icc (-m) m).finite_toSet
  have hCard : S.ncard = (m + 1 - (-m)).toNat := by
    rw [hEq, Set.ncard_coe_finset, Int.card_Icc]
  have hCardReal : (S.ncard : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [hCard]
    have hnn : 0 ≤ m + 1 - (-m) := by omega
    have hEqInt : ((m + 1 - (-m)).toNat : ℤ) = 2 * m + 1 := by
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast hEqInt
  exact ⟨hFin, hCardReal⟩

/-- Counting points of `range φ` inside `[φ t₁, φ t₂)` equals counting `n : ℤ` in `[t₁, t₂)`. -/
lemma range_strictMono_Ico_ncard {φ : ℝ → ℝ} (hMono : StrictMono φ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    (Set.range (fun n : ℤ => φ n) ∩ Ico (φ t₁) (φ t₂)).Finite ∧
    t₂ - t₁ - 1 ≤ ((Set.range (fun n : ℤ => φ n) ∩ Ico (φ t₁) (φ t₂)).ncard : ℝ) ∧
    ((Set.range (fun n : ℤ => φ n) ∩ Ico (φ t₁) (φ t₂)).ncard : ℝ) ≤ t₂ - t₁ + 1 := by
  let S : Set ℤ := {n : ℤ | t₁ ≤ (n : ℝ) ∧ (n : ℝ) < t₂}
  have hEq : Set.range (fun n : ℤ => φ n) ∩ Ico (φ t₁) (φ t₂) = (fun n : ℤ => φ n) '' S := by
    ext y
    simp only [mem_inter_iff, mem_range, mem_Ico, mem_image, S, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, rfl⟩, h1, h2⟩
      exact ⟨n, ⟨hMono.le_iff_le.mp h1, hMono.lt_iff_lt.mp h2⟩, rfl⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨n, rfl⟩, hMono.monotone h1, hMono h2⟩
  have hInj : Function.Injective (fun n : ℤ => φ n) :=
    fun a b hab => Int.cast_injective (hMono.injective hab)
  obtain ⟨hFin, hLo, hHi⟩ := int_Ico_card_bounds h
  rw [hEq, Set.ncard_image_of_injective _ hInj]
  exact ⟨hFin.image _, hLo, hHi⟩

/-- Universal interval count bounds for `Λ₀ = cyclePhi(ℤ)` on any `[x, x + R)` (`R ≥ 0`). -/
lemma cyclePhi_Ico_card_bounds {Dmin dmin dmax Dmax C₀ : ℝ}
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax) (hC₀ : 1 ≤ C₀)
    (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    let φ := cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
    let Λ₀ := Set.range (fun n : ℤ => φ n)
    (Λ₀ ∩ Ico x (x + R)).Finite ∧
    Dmin * R - 1 ≤ ((Λ₀ ∩ Ico x (x + R)).ncard : ℝ) ∧
    ((Λ₀ ∩ Ico x (x + R)).ncard : ℝ) ≤ Dmax * R + 1 := by
  intro φ Λ₀
  have hDmax : 0 < Dmax := by linarith
  have humin : 0 < 1 / Dmax := by positivity
  have h1 : 1 / Dmax ≤ 1 / dmax := one_div_le_one_div_of_le (by linarith) hd₃
  have h2 : 1 / dmax ≤ 1 / dmin := one_div_le_one_div_of_le (by linarith) hd₂
  have h3 : 1 / dmin ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin hd₁
  have hMono := cyclePhi_strictMono hC₀ humin h1 h2 h3
  have hSurj := cyclePhi_surjective hC₀ humin h1 h2 h3
  obtain ⟨t₁, ht₁⟩ := hSurj x
  obtain ⟨t₂, ht₂⟩ := hSurj (x + R)
  have ht12 : t₁ ≤ t₂ := hMono.le_iff_le.mp (by rw [ht₁, ht₂]; linarith)
  have hb := cyclePhi_sub_bounds hC₀ h1 h2 h3 ht12
  rw [ht₁, ht₂] at hb
  have hDiff : x + R - x = R := by ring
  rw [hDiff] at hb
  have htLo : Dmin * R ≤ t₂ - t₁ := by
    have := hb.2
    rw [one_div_mul_eq_div, le_div_iff₀ hDmin] at this
    linarith
  have htHi : t₂ - t₁ ≤ Dmax * R := by
    have := hb.1
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : 0 < Dmax)] at this
    linarith
  obtain ⟨hFin, hLo, hHi⟩ := range_strictMono_Ico_ncard hMono ht12
  rw [ht₁, ht₂] at hFin hLo hHi
  exact ⟨hFin, by linarith, by linarith⟩

/-! ### Part 2: Discrete Step IVT and Exact Beurling Density Spectrum `𝒜_Beur(Λ₀) = [Dmin, Dmax]` -/

/-- Discrete IVT on `0..M`: if `|f (i+1) - f i| ≤ 1` and `target` lies between `f M` and `f 0`,
some `m ≤ M` satisfies `|f m - target| ≤ 1`. -/
lemma discrete_ivt_nat {f : ℕ → ℝ} {M : ℕ} {target : ℝ}
    (hStep : ∀ i < M, |f (i + 1) - f i| ≤ 1)
    (hLo : f M - 1 ≤ target) (hHi : target ≤ f 0 + 1) :
    ∃ m ≤ M, |f m - target| ≤ 1 := by
  induction M with
  | zero =>
    exact ⟨0, le_rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  | succ k ih =>
    rcases le_or_gt (f k - 1) target with hge | hlt
    · obtain ⟨m, hm, hres⟩ := ih (fun i hi => hStep i (Nat.lt_succ_of_lt hi)) hge
      exact ⟨m, Nat.le_succ_of_le hm, hres⟩
    · have hS := abs_le.mp (hStep k (Nat.lt_succ_self k))
      exact ⟨k + 1, le_rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Every narrow half-open interval `[a, b)` of length `< 1 / Dmax` contains at most `1` point of `Λ₀`. -/
lemma narrow_Ico_ncard_le_one {φ : ℝ → ℝ} (hMono : StrictMono φ) {umin : ℝ} (_humin : 0 < umin)
    (hGap : ∀ n : ℤ, umin ≤ φ (n + 1) - φ n) {a b : ℝ} (hab : b - a < umin) :
    (Set.range (fun n : ℤ => φ n) ∩ Ico a b).ncard ≤ 1 := by
  have hSub : (Set.range (fun n : ℤ => φ n) ∩ Ico a b).Subsingleton := by
    rintro x ⟨⟨m, rfl⟩, hxa, hxb⟩ y ⟨⟨n, rfl⟩, hya, hyb⟩
    by_contra hne
    have hmn : m ≠ n := fun h => hne (congrArg (fun k : ℤ => φ k) h)
    have hSep : ∀ p q : ℤ, p < q → umin ≤ φ q - φ p := by
      intro p q hpq
      have h1 : p + 1 ≤ q := by omega
      have h2 := hMono.monotone (show ((p + 1 : ℤ) : ℝ) ≤ (q : ℝ) by exact_mod_cast h1)
      have h3 := hGap p
      push_cast at h2
      linarith
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have := hSep m n hlt; linarith
    · have := hSep n m hgt; linarith
  rcases hSub.eq_empty_or_singleton with h | ⟨x, h⟩
  · simp [h]
  · simp [h]

/-- Step-change bound: shifting `[x, x + ℓ)` by `0 ≤ h < umin` changes `ncard` by at most `1`. -/
lemma shift_Ico_ncard_diff_le_one {φ : ℝ → ℝ} (hMono : StrictMono φ) {umin : ℝ} (humin : 0 < umin)
    (hGap : ∀ n : ℤ, umin ≤ φ (n + 1) - φ n)
    (hFin : ∀ a b : ℝ, (Set.range (fun n : ℤ => φ n) ∩ Ico a b).Finite)
    {x y ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hxy : x ≤ y) (hstep : y - x < umin) :
    |((Set.range (fun n : ℤ => φ n) ∩ Ico y (y + ℓ)).ncard : ℝ) -
      ((Set.range (fun n : ℤ => φ n) ∩ Ico x (x + ℓ)).ncard : ℝ)| ≤ 1 := by
  set Λ₀ := Set.range (fun n : ℤ => φ n)
  have hLeft : (Λ₀ ∩ Ico x y).ncard ≤ 1 := narrow_Ico_ncard_le_one hMono humin hGap hstep
  have hRight : (Λ₀ ∩ Ico (x + ℓ) (y + ℓ)).ncard ≤ 1 :=
    narrow_Ico_ncard_le_one hMono humin hGap (by linarith)
  have hU1 : Λ₀ ∩ Ico x (y + ℓ) = (Λ₀ ∩ Ico x (x + ℓ)) ∪ (Λ₀ ∩ Ico (x + ℓ) (y + ℓ)) := by
    ext z; simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hz, h1, h2⟩
      rcases lt_or_ge z (x + ℓ) with hlt | hge
      · exact Or.inl ⟨hz, h1, hlt⟩
      · exact Or.inr ⟨hz, hge, h2⟩
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
      · exact ⟨hz, h1, by linarith⟩
      · exact ⟨hz, by linarith, h2⟩
  have hU2 : Λ₀ ∩ Ico x (y + ℓ) = (Λ₀ ∩ Ico x y) ∪ (Λ₀ ∩ Ico y (y + ℓ)) := by
    ext z; simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hz, h1, h2⟩
      rcases lt_or_ge z y with hlt | hge
      · exact Or.inl ⟨hz, h1, hlt⟩
      · exact Or.inr ⟨hz, hge, h2⟩
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
      · exact ⟨hz, h1, by linarith⟩
      · exact ⟨hz, by linarith, h2⟩
  have hD1 : Disjoint (Λ₀ ∩ Ico x (x + ℓ)) (Λ₀ ∩ Ico (x + ℓ) (y + ℓ)) := by
    rw [Set.disjoint_left]; intro z h1 h2; linarith [h1.2.2, h2.2.1]
  have hD2 : Disjoint (Λ₀ ∩ Ico x y) (Λ₀ ∩ Ico y (y + ℓ)) := by
    rw [Set.disjoint_left]; intro z h1 h2; linarith [h1.2.2, h2.2.1]
  have hC1 : (Λ₀ ∩ Ico x (y + ℓ)).ncard =
      (Λ₀ ∩ Ico x (x + ℓ)).ncard + (Λ₀ ∩ Ico (x + ℓ) (y + ℓ)).ncard := by
    rw [hU1, Set.ncard_union_eq hD1 (hFin x (x + ℓ)) (hFin (x + ℓ) (y + ℓ))]
  have hC2 : (Λ₀ ∩ Ico x (y + ℓ)).ncard =
      (Λ₀ ∩ Ico x y).ncard + (Λ₀ ∩ Ico y (y + ℓ)).ncard := by
    rw [hU2, Set.ncard_union_eq hD2 (hFin x y) (hFin y (y + ℓ))]
  have hEq : ((Λ₀ ∩ Ico x (x + ℓ)).ncard : ℝ) + ((Λ₀ ∩ Ico (x + ℓ) (y + ℓ)).ncard : ℝ) =
      ((Λ₀ ∩ Ico x y).ncard : ℝ) + ((Λ₀ ∩ Ico y (y + ℓ)).ncard : ℝ) := by
    exact_mod_cast hC1.symm.trans hC2
  have hL' : ((Λ₀ ∩ Ico x y).ncard : ℝ) ≤ 1 := by exact_mod_cast hLeft
  have hR' : ((Λ₀ ∩ Ico (x + ℓ) (y + ℓ)).ncard : ℝ) ≤ 1 := by exact_mod_cast hRight
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Λ₀ ∩ Ico x y).ncard,
    Nat.cast_nonneg (α := ℝ) (Λ₀ ∩ Ico (x + ℓ) (y + ℓ)).ncard]

/-- Exact affine identity on extreme plateaus `I_k^- = [bp0 k, bp1 k]` and `I_k^+ = [bp2 k, bp3 k]`. -/
lemma cyclePhi_on_extreme_min {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : bp0 C₀ k ≤ t) (ht2 : t ≤ bp1 C₀ k) :
    cyclePhi umin vmin vplus umax C₀ hC₀ t - cyclePhi umin vmin vplus umax C₀ hC₀ (bp0 C₀ k) =
      umin * (t - bp0 C₀ k) := by
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) 0 (bp0 C₀ k))
    (hCont.intervalIntegrable (μ := volume) (bp0 C₀ k) t)
  have hDiff : cyclePhi umin vmin vplus umax C₀ hC₀ t -
      cyclePhi umin vmin vplus umax C₀ hC₀ (bp0 C₀ k) =
      ∫ τ in (bp0 C₀ k)..t, cyclePsi umin vmin vplus umax C₀ hC₀ τ := by
    unfold cyclePhi; linarith
  rw [hDiff]
  have hEqOn : EqOn (cyclePsi umin vmin vplus umax C₀ hC₀) (fun _ => umin) (uIoo (bp0 C₀ k) t) := by
    intro τ hτ
    rw [uIoo_of_le ht1] at hτ
    have hw1 := rampW_pos hC₀ (3 * k - 2)
    have hP := plateauP_pos hC₀ hk
    have hTprev : cycleT C₀ (k - 1) < τ := by unfold bp0 at hτ; linarith [hτ.1]
    have hTle : τ ≤ cycleT C₀ k := by
      rw [cycleT_eq_T'_add_L (C₀ := C₀) hk, ← bp3_add_rampW]; unfold bp3 bp2
      have := rampW_pos hC₀ (3 * k - 1); have := rampW_pos hC₀ (3 * k); have := cycleL_pos hC₀ hk
      linarith [hτ.2]
    rw [cyclePsi_eq_cycleProfile hC₀ hk hTprev hTle]
    unfold cycleProfile
    simp [not_le.mpr hτ.1, le_trans (le_of_lt hτ.2) ht2]
  rw [intervalIntegral.integral_congr_ae (by
    filter_upwards [ae_iff.mpr (by
      have hsub : {τ | ¬ (τ ∈ uIoc (bp0 C₀ k) t →
          cyclePsi umin vmin vplus umax C₀ hC₀ τ = umin)} ⊆ {t} := by
        intro τ hτ
        simp only [mem_ofPred_eq, not_imp] at hτ
        rw [uIoc_of_le ht1] at hτ
        by_contra hne
        have hlt : τ < t := lt_of_le_of_ne hτ.1.2 hne
        exact hτ.2 (hEqOn (by rw [uIoo_of_le ht1]; exact ⟨hτ.1.1, hlt⟩))
      exact measure_mono_null hsub (measure_singleton t))] with τ hτ
    exact hτ)]
  simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma cyclePhi_on_extreme_max {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : bp2 C₀ k ≤ t) (ht2 : t ≤ bp3 C₀ k) :
    cyclePhi umin vmin vplus umax C₀ hC₀ t - cyclePhi umin vmin vplus umax C₀ hC₀ (bp2 C₀ k) =
      umax * (t - bp2 C₀ k) := by
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) 0 (bp2 C₀ k))
    (hCont.intervalIntegrable (μ := volume) (bp2 C₀ k) t)
  have hDiff : cyclePhi umin vmin vplus umax C₀ hC₀ t -
      cyclePhi umin vmin vplus umax C₀ hC₀ (bp2 C₀ k) =
      ∫ τ in (bp2 C₀ k)..t, cyclePsi umin vmin vplus umax C₀ hC₀ τ := by
    unfold cyclePhi; linarith
  rw [hDiff]
  have hEqOn : EqOn (cyclePsi umin vmin vplus umax C₀ hC₀) (fun _ => umax) (uIoo (bp2 C₀ k) t) := by
    intro τ hτ
    rw [uIoo_of_le ht1] at hτ
    have hw1 := rampW_pos hC₀ (3 * k - 2)
    have hw2 := rampW_pos hC₀ (3 * k - 1)
    have hw3 := rampW_pos hC₀ (3 * k)
    have hP := plateauP_pos hC₀ hk
    have hTprev : cycleT C₀ (k - 1) < τ := by unfold bp2 bp1 bp0 at hτ; linarith [hτ.1]
    have hTle : τ ≤ cycleT C₀ k := by
      rw [cycleT_eq_T'_add_L (C₀ := C₀) hk, ← bp3_add_rampW]; have := cycleL_pos hC₀ hk
      linarith [hτ.2]
    rw [cyclePsi_eq_cycleProfile hC₀ hk hTprev hTle]
    unfold cycleProfile
    have hnot0 : ¬ (τ ≤ bp0 C₀ k) := by unfold bp2 bp1 at hτ; linarith [hτ.1]
    have hnot1 : ¬ (τ ≤ bp1 C₀ k) := by unfold bp2 at hτ; linarith [hτ.1]
    simp [hnot0, hnot1, not_le.mpr hτ.1, le_trans (le_of_lt hτ.2) ht2]
  rw [intervalIntegral.integral_congr_ae (by
    filter_upwards [ae_iff.mpr (by
      have hsub : {τ | ¬ (τ ∈ uIoc (bp2 C₀ k) t →
          cyclePsi umin vmin vplus umax C₀ hC₀ τ = umax)} ⊆ {t} := by
        intro τ hτ
        simp only [mem_ofPred_eq, not_imp] at hτ
        rw [uIoc_of_le ht1] at hτ
        by_contra hne
        have hlt : τ < t := lt_of_le_of_ne hτ.1.2 hne
        exact hτ.2 (hEqOn (by rw [uIoo_of_le ht1]; exact ⟨hτ.1.1, hlt⟩))
      exact measure_mono_null hsub (measure_singleton t))] with τ hτ
    exact hτ)]
  simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma beurlingSpectrum_cyclePhi {Dmin dmin dmax Dmax C₀ : ℝ}
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax) (hC₀ : 1 ≤ C₀) :
    beurlingSpectrum1D (Set.range (fun n : ℤ =>
      cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ n)) = Set.Icc Dmin Dmax := by
  set φ := cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
  set Λ₀ := Set.range (fun n : ℤ => φ n)
  have hDmax : 0 < Dmax := by linarith
  have humin : 0 < 1 / Dmax := by positivity
  have h1 : 1 / Dmax ≤ 1 / dmax := one_div_le_one_div_of_le (by linarith) hd₃
  have h2 : 1 / dmax ≤ 1 / dmin := one_div_le_one_div_of_le (by linarith) hd₂
  have h3 : 1 / dmin ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin hd₁
  have hMono := cyclePhi_strictMono hC₀ humin h1 h2 h3
  have hGap : ∀ n : ℤ, 1 / Dmax ≤ φ (n + 1) - φ n := fun n => by
    have := (cyclePhi_sub_bounds hC₀ h1 h2 h3 (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)).1
    linarith
  ext D
  constructor
  · rintro ⟨x, R, hRtop, hLim⟩
    have hEvPos : ∀ᶠ m in atTop, (0 : ℝ) < R m := hRtop.eventually (eventually_gt_atTop 0)
    have hLo : ∀ᶠ m in atTop, Dmin - 1 / R m ≤ ((Λ₀ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m := by
      filter_upwards [hEvPos] with m hm
      have hb := (cyclePhi_Ico_card_bounds hDmin hd₁ hd₂ hd₃ hC₀ (x m) (le_of_lt hm)).2.1
      rw [le_div_iff₀ hm]; field_simp [ne_of_gt hm]; linarith
    have hHi : ∀ᶠ m in atTop, ((Λ₀ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m ≤ Dmax + 1 / R m := by
      filter_upwards [hEvPos] with m hm
      have hb := (cyclePhi_Ico_card_bounds hDmin hd₁ hd₂ hd₃ hC₀ (x m) (le_of_lt hm)).2.2
      rw [div_le_iff₀ hm]; field_simp [ne_of_gt hm]; linarith
    have hInv0 : Tendsto (fun m => 1 / R m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hRtop
    have hLoLim : Tendsto (fun m => Dmin - 1 / R m) atTop (𝓝 Dmin) := by
      simpa [sub_zero] using tendsto_const_nhds.sub hInv0
    have hHiLim : Tendsto (fun m => Dmax + 1 / R m) atTop (𝓝 Dmax) := by
      simpa [add_zero] using tendsto_const_nhds.add hInv0
    exact ⟨le_of_tendsto_of_tendsto hLoLim hLim hLo, le_of_tendsto_of_tendsto hLim hHiLim hHi⟩
  · rintro ⟨hDlo, hDhi⟩
    let ℓ : ℕ → ℝ := fun m => (1 / 2) * (1 / Dmax) * plateauP C₀ (m + 1)
    have hℓ_pos : ∀ m : ℕ, 0 < ℓ m := fun m => by
      dsimp only [ℓ]; have := plateauP_pos hC₀ (Nat.succ_pos m); positivity
    have hℓ_top : Tendsto ℓ atTop atTop := by
      have hge : ∀ m : ℕ, (1 / 2) * (1 / Dmax) * ((m : ℝ) + 1) ≤ ℓ m := fun m => by
        dsimp only [ℓ, plateauP]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (m + 1)) := one_le_pow₀ (by norm_num)
        have h1' : (1 : ℝ) ≤ C₀ * (2 : ℝ) ^ (3 * (m + 1)) := by nlinarith
        have hpos : (0 : ℝ) < (1 / 2) * (1 / Dmax) := by positivity
        have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        have hProd : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) * C₀ * (2 : ℝ) ^ (3 * (m + 1)) := by
          have : ((m : ℝ) + 1) * 1 ≤ ((m : ℝ) + 1) * (C₀ * (2 : ℝ) ^ (3 * (m + 1))) :=
            mul_le_mul_of_nonneg_left h1' hm1
          linarith
        push_cast
        have hM := mul_le_mul_of_nonneg_left hProd (le_of_lt hpos)
        linarith
      exact tendsto_atTop_mono hge
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
    -- For each `m`, find `x m` with `|N(x m, ℓ m) - D * ℓ m| ≤ 1`:
    have hExists : ∀ m : ℕ, ∃ xm : ℝ,
        |((Λ₀ ∩ Ico xm (xm + ℓ m)).ncard : ℝ) - D * ℓ m| ≤ 1 := by
      intro m
      set k := m + 1
      have hk : 1 ≤ k := Nat.succ_pos m
      set ak := φ (bp0 C₀ k)
      set bk := φ (bp2 C₀ k)
      have hab : ak ≤ bk := by
        apply hMono.monotone
        unfold bp2 bp1
        have := plateauP_pos hC₀ hk; have := rampW_pos hC₀ (3 * k - 1); linarith
      -- Lower bound at `ak`: `[ak, ak + ℓ m) = φ([bp0 k, bp0 k + (1/2) P k))`:
      have hAtA : Dmax * ℓ m - 1 ≤ ((Λ₀ ∩ Ico ak (ak + ℓ m)).ncard : ℝ) := by
        have ht2 : bp0 C₀ k + (1 / 2) * plateauP C₀ k ≤ bp1 C₀ k := by
          unfold bp1; have := plateauP_pos hC₀ hk; linarith
        have hPhiEnd := cyclePhi_on_extreme_min (umin := 1 / Dmax) (vmin := 1 / dmax)
          (vplus := 1 / dmin) (umax := 1 / Dmin) hC₀ hk
          (by have := plateauP_pos hC₀ hk; linarith) ht2
        have hEndEq : cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
            (bp0 C₀ k + (1 / 2) * plateauP C₀ k) = ak + ℓ m := by
          dsimp only [ak, ℓ, φ]; linarith
        have hCnt := (range_strictMono_Ico_ncard hMono (t₁ := bp0 C₀ k)
          (t₂ := bp0 C₀ k + (1 / 2) * plateauP C₀ k) (by have := plateauP_pos hC₀ hk; linarith)).2.1
        rw [hEndEq] at hCnt
        have hLen : bp0 C₀ k + (1 / 2) * plateauP C₀ k - bp0 C₀ k = Dmax * ℓ m := by
          dsimp only [ℓ, k]; field_simp [ne_of_gt hDmax]; ring
        linarith
      -- Upper bound at `bk`: `[bk, bk + ℓ m) = φ([bp2 k, bp2 k + (Dmin / (2 Dmax)) P k))`:
      have hAtB : ((Λ₀ ∩ Ico bk (bk + ℓ m)).ncard : ℝ) ≤ Dmin * ℓ m + 1 := by
        have hRatio : Dmin / Dmax ≤ 1 := (div_le_one hDmax).mpr (by linarith)
        have hStepPos : 0 ≤ Dmin * ℓ m := by have := hℓ_pos m; positivity
        have ht2 : bp2 C₀ k + Dmin * ℓ m ≤ bp3 C₀ k := by
          unfold bp3
          have hP := plateauP_pos hC₀ hk
          have hMul : Dmin * ℓ m = (1 / 2) * (Dmin / Dmax) * plateauP C₀ k := by
            dsimp only [ℓ]; ring
          rw [hMul]; nlinarith
        have hPhiEnd := cyclePhi_on_extreme_max (umin := 1 / Dmax) (vmin := 1 / dmax)
          (vplus := 1 / dmin) (umax := 1 / Dmin) hC₀ hk (by linarith) ht2
        have hEndEq : cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
            (bp2 C₀ k + Dmin * ℓ m) = bk + ℓ m := by
          dsimp only [bk, φ]
          have h1' : (1 / Dmin) * (bp2 C₀ k + Dmin * ℓ m - bp2 C₀ k) = ℓ m := by
            field_simp [ne_of_gt hDmin]; ring
          linarith
        have hCnt := (range_strictMono_Ico_ncard hMono (t₁ := bp2 C₀ k)
          (t₂ := bp2 C₀ k + Dmin * ℓ m) (by linarith)).2.2
        rw [hEndEq] at hCnt
        linarith
      -- Apply discrete IVT along steps of size `h = 1 / (2 Dmax) < 1 / Dmax`:
      set h : ℝ := 1 / (2 * Dmax)
      have hh_pos : 0 < h := by positivity
      have hh_lt : h < 1 / Dmax := by
        dsimp only [h]; rw [one_div_lt_one_div (by positivity) hDmax]; linarith
      set M : ℕ := Nat.ceil ((bk - ak) / h)
      let xseq : ℕ → ℝ := fun i => min bk (ak + (i : ℝ) * h)
      let fseq : ℕ → ℝ := fun i => ((Λ₀ ∩ Ico (xseq i) (xseq i + ℓ m)).ncard : ℝ)
      have hx0 : xseq 0 = ak := by simp [xseq, hab]
      have hxM : xseq M = bk := by
        dsimp only [xseq]
        apply min_eq_left
        have hle : (bk - ak) / h ≤ (M : ℝ) := Nat.le_ceil _
        rw [div_le_iff₀ hh_pos] at hle
        linarith
      have hFinAll : ∀ a b : ℝ, (Λ₀ ∩ Ico a b).Finite := fun a b => by
        rcases le_or_gt a b with hle | hgt
        · have h1' := (cyclePhi_Ico_card_bounds hDmin hd₁ hd₂ hd₃ hC₀ a (show 0 ≤ b - a by linarith)).1
          have : a + (b - a) = b := by ring
          rwa [this] at h1'
        · have : Ico a b = ∅ := Set.Ico_eq_empty (not_lt.mpr (le_of_lt hgt))
          simp [this]
      have hStep : ∀ i < M, |fseq (i + 1) - fseq i| ≤ 1 := fun i _ => by
        dsimp only [fseq]
        have hxy : xseq i ≤ xseq (i + 1) := by
          dsimp only [xseq]; apply min_le_min le_rfl; push_cast; linarith
        have hdx : xseq (i + 1) - xseq i < 1 / Dmax := by
          have hle : xseq (i + 1) - xseq i ≤ h := by
            dsimp only [xseq]
            rcases le_total bk (ak + (i : ℝ) * h) with h1' | h1'
            · rw [min_eq_left h1', min_eq_left (by push_cast; linarith)]; linarith
            · rw [min_eq_right h1']
              exact le_trans (sub_le_sub_right (min_le_right _ _) _) (by push_cast; linarith)
          exact lt_of_le_of_lt hle hh_lt
        exact shift_Ico_ncard_diff_le_one hMono humin hGap hFinAll (le_of_lt (hℓ_pos m)) hxy hdx
      have hLoT : fseq M - 1 ≤ D * ℓ m := by
        dsimp only [fseq]; rw [hxM]
        have : Dmin * ℓ m ≤ D * ℓ m := mul_le_mul_of_nonneg_right hDlo (le_of_lt (hℓ_pos m))
        linarith
      have hHiT : D * ℓ m ≤ fseq 0 + 1 := by
        dsimp only [fseq]; rw [hx0]
        have : D * ℓ m ≤ Dmax * ℓ m := mul_le_mul_of_nonneg_right hDhi (le_of_lt (hℓ_pos m))
        linarith
      obtain ⟨idx, _, hres⟩ := discrete_ivt_nat hStep hLoT hHiT
      exact ⟨xseq idx, hres⟩
    choose x hx using hExists
    refine ⟨x, ℓ, hℓ_top, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hℓ_top) (2 / ε)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have hℓm : 2 / ε ≤ ℓ m := hN m hm
    have hpos := hℓ_pos m
    have hEq : ((Λ₀ ∩ Ico (x m) (x m + ℓ m)).ncard : ℝ) / ℓ m - D =
        (((Λ₀ ∩ Ico (x m) (x m + ℓ m)).ncard : ℝ) - D * ℓ m) / ℓ m := by
      field_simp [ne_of_gt hpos]
    rw [hEq, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    have h1' : 2 ≤ ε * ℓ m := by rwa [div_le_iff₀' hε] at hℓm
    linarith [hx m]

/-! ### Part 3: Exact Symmetric Density Spectrum `𝒜_sym(Λ₀) = [dmin, dmax]` -/

/-- Exact main-plateau integral increment on `[cycleT' k, t]` (`t ∈ [cycleT' k, cycleT k]`). -/
lemma cyclePhi_on_main_plateau {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht1 : cycleT' C₀ k ≤ t) (ht2 : t ≤ cycleT C₀ k) :
    cyclePhi umin vmin vplus umax C₀ hC₀ t -
      cyclePhi umin vmin vplus umax C₀ hC₀ (cycleT' C₀ k) =
      cycleV vmin vplus k * (t - cycleT' C₀ k) := by
  have hCont := (contDiff_cyclePsi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) 0 (cycleT' C₀ k))
    (hCont.intervalIntegrable (μ := volume) (cycleT' C₀ k) t)
  have hDiff : cyclePhi umin vmin vplus umax C₀ hC₀ t -
      cyclePhi umin vmin vplus umax C₀ hC₀ (cycleT' C₀ k) =
      ∫ τ in (cycleT' C₀ k)..t, cyclePsi umin vmin vplus umax C₀ hC₀ τ := by
    unfold cyclePhi; linarith
  have hEqInt : ∫ τ in (cycleT' C₀ k)..t, cyclePsi umin vmin vplus umax C₀ hC₀ τ =
      ∫ _ in (cycleT' C₀ k)..t, cycleV vmin vplus k := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht1] at hτ
    exact cyclePsi_eq_main_on hC₀ hk hτ.1 (le_trans hτ.2 ht2)
  rw [hDiff, hEqInt, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Average slope `s(T) = φ(T) / T` on `[T_{k-1}, T_k]` (`k ≥ 2`) stays within `2Δ / k²` of `[vmin, vplus]`,
and `|s(T_k) - v_k| ≤ Δ / (k + 1)²` for all `k ≥ 1`. -/
lemma cyclePhi_avg_slope_bounds {umin vmin vplus umax C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (h1 : umin ≤ vmin) (h2 : vmin ≤ vplus) (h3 : vplus ≤ umax) :
    let φ := cyclePhi umin vmin vplus umax C₀ hC₀
    let Δ := umax - umin
    (∀ k : ℕ, 1 ≤ k → |φ (cycleT C₀ k) / cycleT C₀ k - cycleV vmin vplus k| ≤ Δ / ((k : ℝ) + 1) ^ 2) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, cycleT C₀ (k - 1) ≤ t → t ≤ cycleT C₀ k →
      vmin - 2 * Δ / (k : ℝ) ^ 2 ≤ φ t / t ∧ φ t / t ≤ vplus + 2 * Δ / (k : ℝ) ^ 2) := by
  intro φ Δ
  have hΔ : 0 ≤ Δ := by linarith
  have hTkBound : ∀ k : ℕ, 1 ≤ k →
      |φ (cycleT C₀ k) / cycleT C₀ k - cycleV vmin vplus k| ≤ Δ / ((k : ℝ) + 1) ^ 2 := by
    intro k hk
    have hTpos := cycleT_pos hC₀ k
    have hT'pos : 0 < cycleT' C₀ k := by
      unfold cycleT'; linarith [cycleT_pos hC₀ (k - 1), excursionE_pos hC₀ hk]
    have hTkEq := cycleT_eq_T'_add_L (C₀ := C₀) hk
    have hT'le : cycleT' C₀ k ≤ cycleT C₀ k := by linarith [cycleL_pos hC₀ hk]
    have hMain := cyclePhi_on_main_plateau (umin := umin) (vmin := vmin) (vplus := vplus)
      (umax := umax) hC₀ hk hT'le le_rfl
    have hB0 := cyclePhi_sub_bounds hC₀ h1 h2 h3 (le_of_lt hT'pos)
    rw [cyclePhi_zero, sub_zero, sub_zero] at hB0
    have hvB := cycleV_bounds h1 h2 h3 k
    have hDiff : |φ (cycleT C₀ k) - cycleV vmin vplus k * cycleT C₀ k| ≤ Δ * cycleT' C₀ k := by
      have hId : φ (cycleT C₀ k) - cycleV vmin vplus k * cycleT C₀ k =
          φ (cycleT' C₀ k) - cycleV vmin vplus k * cycleT' C₀ k := by
        dsimp only [φ] at hMain ⊢; linarith
      rw [hId, abs_le]
      constructor <;> nlinarith [hB0.1, hB0.2, hvB.1, hvB.2]
    have hRatio : cycleT' C₀ k / cycleT C₀ k ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have hLge : ((k : ℝ) + 1) ^ 2 * cycleT' C₀ k ≤ cycleL C₀ k := by
        unfold cycleL cycleT'
        have hE1 := excursionE_pos hC₀ (show 1 ≤ k + 1 by omega)
        have hsq : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        nlinarith
      linarith
    have hEq : φ (cycleT C₀ k) / cycleT C₀ k - cycleV vmin vplus k =
        (φ (cycleT C₀ k) - cycleV vmin vplus k * cycleT C₀ k) / cycleT C₀ k := by
      field_simp [ne_of_gt hTpos]
    rw [hEq, abs_div, abs_of_pos hTpos]
    calc |φ (cycleT C₀ k) - cycleV vmin vplus k * cycleT C₀ k| / cycleT C₀ k
        ≤ (Δ * cycleT' C₀ k) / cycleT C₀ k := div_le_div_of_nonneg_right hDiff (le_of_lt hTpos)
      _ = Δ * (cycleT' C₀ k / cycleT C₀ k) := by ring
      _ ≤ Δ * (1 / ((k : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hRatio hΔ
      _ = Δ / ((k : ℝ) + 1) ^ 2 := by ring
  refine ⟨hTkBound, ?_⟩
  intro k hk t ht1 ht2
  have hk1 : 1 ≤ k := by omega
  have hkprev : 1 ≤ k - 1 := by omega
  have hTprev_pos := cycleT_pos hC₀ (k - 1)
  have htpos : 0 < t := lt_of_lt_of_le hTprev_pos ht1
  have hPrevB := hTkBound (k - 1) hkprev
  have hkCast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; ring
  rw [hkCast] at hPrevB
  -- Step A: For any `u ∈ [T_{k-1}, T'_k]`, `|φ u / u - v_{k-1}| ≤ 2 Δ / k²`:
  have hExcBound : ∀ u : ℝ, cycleT C₀ (k - 1) ≤ u → u ≤ cycleT' C₀ k →
      |φ u / u - cycleV vmin vplus (k - 1)| ≤ 2 * Δ / (k : ℝ) ^ 2 := by
    intro u hu1 hu2
    have hupos : 0 < u := lt_of_lt_of_le hTprev_pos hu1
    have hB := cyclePhi_sub_bounds hC₀ h1 h2 h3 hu1
    have hvB := cycleV_bounds h1 h2 h3 (k - 1)
    have hLprev : (k : ℝ) ^ 2 * excursionE C₀ k ≤ cycleT C₀ (k - 1) := by
      have hEq := cycleT_eq_T'_add_L (C₀ := C₀) hkprev
      have hT'p : 0 < cycleT' C₀ (k - 1) := by
        unfold cycleT'; linarith [cycleT_pos hC₀ (k - 1 - 1), excursionE_pos hC₀ hkprev]
      have hLge : (k : ℝ) ^ 2 * excursionE C₀ k ≤ cycleL C₀ (k - 1) := by
        unfold cycleL
        have hksub : k - 1 + 1 = k := by omega
        rw [hksub, hkCast]
        have hTpp := cycleT_pos hC₀ (k - 1 - 1)
        have hEp := excursionE_pos hC₀ hkprev
        have hsq : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    have hDiff1 : |φ u - φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * (u - cycleT C₀ (k - 1))| ≤
        Δ * (u - cycleT C₀ (k - 1)) := by
      rw [abs_le]; constructor <;> nlinarith [hB.1, hB.2, hvB.1, hvB.2]
    have hDiff2 : |φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * cycleT C₀ (k - 1)| ≤
        (Δ / (k : ℝ) ^ 2) * cycleT C₀ (k - 1) := by
      have hEq' : φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * cycleT C₀ (k - 1) =
          (φ (cycleT C₀ (k - 1)) / cycleT C₀ (k - 1) - cycleV vmin vplus (k - 1)) * cycleT C₀ (k - 1) := by
        field_simp [ne_of_gt hTprev_pos]
      rw [hEq', abs_mul, abs_of_pos hTprev_pos]
      exact mul_le_mul_of_nonneg_right hPrevB (le_of_lt hTprev_pos)
    have hTotal : |φ u - cycleV vmin vplus (k - 1) * u| ≤ (2 * Δ / (k : ℝ) ^ 2) * u := by
      have hSplit : φ u - cycleV vmin vplus (k - 1) * u =
          (φ u - φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * (u - cycleT C₀ (k - 1))) +
          (φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * cycleT C₀ (k - 1)) := by ring
      have huSub : u - cycleT C₀ (k - 1) ≤ excursionE C₀ k := by unfold cycleT' at hu2; linarith
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have hTerm1 : Δ * (u - cycleT C₀ (k - 1)) ≤ (Δ / (k : ℝ) ^ 2) * u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
        have h1' : (u - cycleT C₀ (k - 1)) * (k : ℝ) ^ 2 ≤ u := by nlinarith
        nlinarith
      have hTerm2 : (Δ / (k : ℝ) ^ 2) * cycleT C₀ (k - 1) ≤ (Δ / (k : ℝ) ^ 2) * u :=
        mul_le_mul_of_nonneg_left hu1 (by positivity)
      calc |φ u - cycleV vmin vplus (k - 1) * u|
          ≤ |φ u - φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * (u - cycleT C₀ (k - 1))| +
            |φ (cycleT C₀ (k - 1)) - cycleV vmin vplus (k - 1) * cycleT C₀ (k - 1)| := by
            rw [hSplit]; exact abs_add_le _ _
        _ ≤ Δ * (u - cycleT C₀ (k - 1)) + (Δ / (k : ℝ) ^ 2) * cycleT C₀ (k - 1) :=
            add_le_add hDiff1 hDiff2
        _ ≤ (Δ / (k : ℝ) ^ 2) * u + (Δ / (k : ℝ) ^ 2) * u := add_le_add hTerm1 hTerm2
        _ = (2 * Δ / (k : ℝ) ^ 2) * u := by ring
    have hEq' : φ u / u - cycleV vmin vplus (k - 1) = (φ u - cycleV vmin vplus (k - 1) * u) / u := by
      field_simp [ne_of_gt hupos]
    rw [hEq', abs_div, abs_of_pos hupos, div_le_iff₀ hupos]
    exact hTotal
  have hvRange : ∀ j : ℕ, vmin ≤ cycleV vmin vplus j ∧ cycleV vmin vplus j ≤ vplus := fun j => by
    unfold cycleV; split_ifs <;> exact ⟨by linarith, by linarith⟩
  rcases le_or_gt t (cycleT' C₀ k) with hle | hgt
  · have hB := hExcBound t ht1 hle
    rw [abs_le] at hB
    obtain ⟨hvl, hvu⟩ := hvRange (k - 1)
    exact ⟨by linarith, by linarith⟩
  · have hT'ge : cycleT C₀ (k - 1) ≤ cycleT' C₀ k := by
      unfold cycleT'; linarith [excursionE_pos hC₀ hk1]
    have hT'B := hExcBound (cycleT' C₀ k) hT'ge le_rfl
    rw [abs_le] at hT'B
    have hMain := cyclePhi_on_main_plateau (umin := umin) (vmin := vmin) (vplus := vplus)
      (umax := umax) hC₀ hk1 (le_of_lt hgt) ht2
    have hT'pos : 0 < cycleT' C₀ k := lt_of_lt_of_le hTprev_pos hT'ge
    -- Convex combination: `φ t / t = (T'_k / t) * (φ(T'_k) / T'_k) + (1 - T'_k / t) * v_k`:
    have hConv : φ t / t = (cycleT' C₀ k / t) * (φ (cycleT' C₀ k) / cycleT' C₀ k) +
        (1 - cycleT' C₀ k / t) * cycleV vmin vplus k := by
      have h1' : φ t = φ (cycleT' C₀ k) + cycleV vmin vplus k * (t - cycleT' C₀ k) := by
        dsimp only [φ] at hMain ⊢; linarith
      rw [h1']; field_simp [ne_of_gt htpos, ne_of_gt hT'pos]
    have hα0 : 0 ≤ cycleT' C₀ k / t := div_nonneg (le_of_lt hT'pos) (le_of_lt htpos)
    have hα1 : cycleT' C₀ k / t ≤ 1 := (div_le_one htpos).mpr (le_of_lt hgt)
    obtain ⟨hvl1, hvu1⟩ := hvRange (k - 1)
    obtain ⟨hvl2, hvu2⟩ := hvRange k
    have hErr0 : 0 ≤ 2 * Δ / (k : ℝ) ^ 2 := by positivity
    rw [hConv]
    constructor <;> nlinarith

lemma symSpectrum_cyclePhi {Dmin dmin dmax Dmax C₀ : ℝ}
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax) (hC₀ : 1 ≤ C₀) :
    symSpectrum1D (Set.range (fun n : ℤ =>
      cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ n)) = Set.Icc dmin dmax := by
  set umin := 1 / Dmax
  set vmin := 1 / dmax
  set vplus := 1 / dmin
  set umax := 1 / Dmin
  set φ := cyclePhi umin vmin vplus umax C₀ hC₀
  set Λ₀ := Set.range (fun n : ℤ => φ n)
  have hDmax : 0 < Dmax := by linarith
  have hdmax : 0 < dmax := by linarith
  have hdmin : 0 < dmin := by linarith
  have humin : 0 < umin := by positivity
  have hvmin : 0 < vmin := by positivity
  have hvplus : 0 < vplus := by positivity
  have h1 : umin ≤ vmin := one_div_le_one_div_of_le (by linarith) hd₃
  have h2 : vmin ≤ vplus := one_div_le_one_div_of_le (by linarith) hd₂
  have h3 : vplus ≤ umax := one_div_le_one_div_of_le hDmin hd₁
  have hMono := cyclePhi_strictMono hC₀ humin h1 h2 h3
  have hSurj := cyclePhi_surjective hC₀ humin h1 h2 h3
  have hOdd := cyclePhi_odd umin vmin vplus umax C₀ hC₀
  have hCont := (contDiff_cyclePhi (umin := umin) (vmin := vmin) (vplus := vplus) (umax := umax) hC₀).continuous
  obtain ⟨hTkAvg, hIntAvg⟩ := cyclePhi_avg_slope_bounds hC₀ h1 h2 h3
  -- Exact symmetric count at `R = φ T` (`T > 0`):
  have hSymCount : ∀ T : ℝ, 0 < T →
      ((Λ₀ ∩ Icc (-φ T) (φ T)).ncard : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by
    intro T hT
    let S : Set ℤ := {n : ℤ | -T ≤ (n : ℝ) ∧ (n : ℝ) ≤ T}
    have hEq : Λ₀ ∩ Icc (-φ T) (φ T) = (fun n : ℤ => φ n) '' S := by
      ext y
      simp only [mem_inter_iff, mem_range, mem_Icc, mem_image, S, mem_ofPred_eq, Λ₀]
      constructor
      · rintro ⟨⟨n, rfl⟩, hL, hU⟩
        rw [← hOdd T] at hL
        exact ⟨n, ⟨hMono.le_iff_le.mp hL, hMono.le_iff_le.mp hU⟩, rfl⟩
      · rintro ⟨n, ⟨hL, hU⟩, rfl⟩
        exact ⟨⟨n, rfl⟩, by rw [← hOdd T]; exact hMono.monotone hL, hMono.monotone hU⟩
    have hInj : Function.Injective (fun n : ℤ => φ n) :=
      fun a b hab => Int.cast_injective (hMono.injective hab)
    rw [hEq, Set.ncard_image_of_injective _ hInj]
    exact (int_Icc_symm_card (le_of_lt hT)).2
  -- Ratio formula: `|(Λ₀ ∩ [-φ T, φ T]).ncard / (2 φ T) - T / φ T| ≤ 1 / φ T`:
  have hSymRatio : ∀ T : ℝ, 0 < T →
      |((Λ₀ ∩ Icc (-φ T) (φ T)).ncard : ℝ) / (2 * φ T) - 1 / (φ T / T)| ≤ 1 / φ T := by
    intro T hT
    have hφpos : 0 < φ T := by rw [← cyclePhi_zero umin vmin vplus umax C₀ hC₀]; exact hMono hT
    rw [hSymCount T hT]
    have hEq : (2 * (⌊T⌋ : ℝ) + 1) / (2 * φ T) - 1 / (φ T / T) =
        (2 * ((⌊T⌋ : ℝ) - T) + 1) / (2 * φ T) := by
      field_simp [ne_of_gt hT, ne_of_gt hφpos]
      ring
    rw [hEq, abs_div, abs_of_pos (by linarith : 0 < 2 * φ T)]
    have hf1 : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
    have hf2 : T - 1 < (⌊T⌋ : ℝ) := Int.sub_one_lt_floor T
    have hNum : |2 * ((⌊T⌋ : ℝ) - T) + 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |2 * ((⌊T⌋ : ℝ) - T) + 1| / (2 * φ T)
        ≤ 1 / (2 * φ T) := div_le_div_of_nonneg_right hNum (by linarith)
      _ ≤ 1 / φ T := div_le_div_of_nonneg_left (by norm_num) hφpos (by linarith)
  ext d
  constructor
  · rintro ⟨R, hRtop, hLim⟩
    -- Extract `T m` with `φ (T m) = R m`; then `T m → ∞`:
    have hExT : ∀ m : ℕ, ∃ t : ℝ, φ t = R m := fun m => hSurj (R m)
    choose T hT using hExT
    have hTtop : Tendsto T atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hRtop (φ (max B 1))
      refine ⟨N, fun m hm => ?_⟩
      have hle : φ (max B 1) ≤ φ (T m) := by rw [hT m]; exact hN m hm
      exact le_trans (le_max_left B 1) (hMono.le_iff_le.mp hle)
    -- Show `∀ ε > 0, dmin - ε ≤ d ∧ d ≤ dmax + ε`:
    have hBound : ∀ ε > 0, dmin - ε ≤ d ∧ d ≤ dmax + ε := by
      intro ε hε
      set Δ := umax - umin
      have hΔ : 0 ≤ Δ := by linarith
      obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (max (4 * Δ / vmin) (8 * Δ * dmax ^ 2 / ε)))
      have hK2 : 2 ≤ K := by
        have : (2 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
        exact_mod_cast le_of_lt this
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      have hKerr1 : 2 * Δ / (K : ℝ) ^ 2 ≤ vmin / 2 := by
        have h1' : 4 * Δ / vmin < (K : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
        have h2' : 4 * Δ < (K : ℝ) * vmin := (div_lt_iff₀ hvmin).mp h1'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hKerr2 : 2 * Δ / (K : ℝ) ^ 2 ≤ ε / (4 * dmax ^ 2) := by
        have h1' : 8 * Δ * dmax ^ 2 / ε < (K : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
        have h2' : 8 * Δ * dmax ^ 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp h1'
        have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        have h3' : 8 * Δ * dmax ^ 2 ≤ (K : ℝ) ^ 2 * ε :=
          le_trans (le_of_lt h2') (mul_le_mul_of_nonneg_right hKK (le_of_lt hε))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hEv : ∀ᶠ m in atTop,
          dmin - ε ≤ ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m) ∧
          ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m) ≤ dmax + ε := by
        filter_upwards [hTtop.eventually (eventually_gt_atTop (cycleT C₀ (K - 1))),
          hRtop.eventually (eventually_gt_atTop (2 / ε))] with m hmT hmR
        have hTm_pos : 0 < T m := lt_trans (cycleT_pos hC₀ (K - 1)) hmT
        have hRm_pos : 0 < R m := by rw [← hT m, ← cyclePhi_zero umin vmin vplus umax C₀ hC₀]; exact hMono hTm_pos
        set k := cycleIdx C₀ hC₀ (T m)
        have hkGe : K ≤ k := by
          by_contra hlt; push Not at hlt
          have hle : k ≤ K - 1 := by omega
          have h1' := le_cycleT_cycleIdx hC₀ (T m)
          have h2' := (cycleT_strictMono hC₀).monotone hle
          linarith
        have hk2 : 2 ≤ k := le_trans hK2 hkGe
        have hk1 : 1 ≤ k := by omega
        have hTlt := cycleT_pred_lt_of_pos hC₀ hk1
        have hTle := le_cycleT_cycleIdx hC₀ (T m)
        obtain ⟨hsLo, hsHi⟩ := hIntAvg k hk2 (T m) (le_of_lt hTlt) hTle
        have hkSq : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkGe) 2
        have hErrLe : 2 * Δ / (k : ℝ) ^ 2 ≤ 2 * Δ / (K : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hkSq
        set s := φ (T m) / T m
        set η := 2 * Δ / (K : ℝ) ^ 2
        have hη0 : 0 ≤ η := by positivity
        have hsLo' : vmin / 2 ≤ s := by linarith
        have hsPos : 0 < s := by linarith
        have h2η : 2 * dmax ^ 2 * η ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left hKerr2 (show 0 ≤ 2 * dmax ^ 2 by positivity)
          have hEq' : 2 * dmax ^ 2 * (ε / (4 * dmax ^ 2)) = ε / 2 := by field_simp [ne_of_gt hdmax]; norm_num
          linarith
        have hInvHi : 1 / s ≤ dmax + ε / 2 := by
          have h1' : 1 / s - dmax = (vmin - s) * dmax / s := by
            dsimp only [vmin]; field_simp [ne_of_gt hsPos, ne_of_gt hdmax]
          have h2' : (vmin - s) * dmax / s ≤ η * dmax / (vmin / 2) := by
            rcases le_or_gt (vmin - s) 0 with hneg | hpos
            · exact le_trans (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hdmax)) (le_of_lt hsPos)) (by positivity)
            · calc (vmin - s) * dmax / s
                  ≤ η * dmax / s := div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hsPos)
                _ ≤ η * dmax / (vmin / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) hsLo'
          have h3' : η * dmax / (vmin / 2) = 2 * dmax ^ 2 * η := by
            dsimp only [vmin]; field_simp [ne_of_gt hdmax]
          linarith
        have hInvLo : dmin - ε / 2 ≤ 1 / s := by
          have h1' : dmin - 1 / s = (s - vplus) * dmin / s := by
            dsimp only [vplus]; field_simp [ne_of_gt hsPos, ne_of_gt hdmin]
          have h2' : (s - vplus) * dmin / s ≤ η * dmax / (vmin / 2) := by
            rcases le_or_gt (s - vplus) 0 with hneg | hpos
            · exact le_trans (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hdmin)) (le_of_lt hsPos)) (by positivity)
            · calc (s - vplus) * dmin / s
                  ≤ η * dmax / s := div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hsPos)
                _ ≤ η * dmax / (vmin / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) hsLo'
          have h3' : η * dmax / (vmin / 2) = 2 * dmax ^ 2 * η := by
            dsimp only [vmin]; field_simp [ne_of_gt hdmax]
          linarith
        have hInvR : 1 / R m < ε / 2 := by
          rw [div_lt_iff₀ hRm_pos]
          have : 2 < ε * R m := (div_lt_iff₀' hε).mp hmR
          linarith
        have hRat' : |((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m) - 1 / s| ≤ 1 / R m := by
          simpa [hT m, s] using hSymRatio (T m) hTm_pos
        rw [abs_le] at hRat'
        exact ⟨by linarith, by linarith⟩
      exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hLim (hEv.mono fun _ h => h.1),
             le_of_tendsto_of_tendsto hLim tendsto_const_nhds (hEv.mono fun _ h => h.2)⟩
    exact ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(hBound ε hε).1],
           le_of_forall_pos_le_add fun ε hε => (hBound ε hε).2⟩
  · rintro ⟨hdLo, hdHi⟩
    -- Target slope `w = 1 / d ∈ [vmin, vplus]`. Use IVT between `T_{2j+1}` and `T_{2j+2}`:
    have hdPos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le hDmin hd₁) hdLo
    set w : ℝ := 1 / d
    have hwLo : vmin ≤ w := one_div_le_one_div_of_le hdPos hdHi
    have hwHi : w ≤ vplus := one_div_le_one_div_of_le (by linarith) hdLo
    have hExU : ∀ j : ℕ, ∃ u ∈ Icc (cycleT C₀ (2 * j + 1)) (cycleT C₀ (2 * j + 2)),
        |φ u / u - w| ≤ (umax - umin) / ((2 * j + 2 : ℝ)) ^ 2 := by
      intro j
      set a := cycleT C₀ (2 * j + 1)
      set b := cycleT C₀ (2 * j + 2)
      have hab : a ≤ b := (cycleT_strictMono hC₀).monotone (by omega)
      have ha_pos : 0 < a := cycleT_pos hC₀ (2 * j + 1)
      have hvOdd : cycleV vmin vplus (2 * j + 1) = vmin := by
        unfold cycleV; exact ite_eq_left_iff.mpr fun h => (h (Or.inr (by omega))).elim
      have hvEven : cycleV vmin vplus (2 * j + 2) = vplus := by
        unfold cycleV; exact ite_eq_right_iff.mpr fun h => by omega
      have hBa := hTkAvg (2 * j + 1) (by omega)
      rw [hvOdd] at hBa
      have hBb := hTkAvg (2 * j + 2) (by omega)
      rw [hvEven] at hBb
      have hCastA : ((2 * j + 1 : ℕ) : ℝ) + 1 = (2 * j + 2 : ℝ) := by push_cast; ring
      have hCastB : ((2 * j + 2 : ℕ) : ℝ) + 1 = (2 * j + 3 : ℝ) := by push_cast; ring
      rw [hCastA] at hBa
      rw [hCastB] at hBb
      have hErrMono : (umax - umin) / (2 * j + 3 : ℝ) ^ 2 ≤ (umax - umin) / (2 * j + 2 : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hBb' : |φ b / b - vplus| ≤ (umax - umin) / (2 * j + 2 : ℝ) ^ 2 := le_trans hBb hErrMono
      by_cases hLoW : w ≤ φ a / a
      · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
        rw [abs_le] at hBa ⊢; constructor <;> linarith
      · by_cases hHiW : φ b / b ≤ w
        · refine ⟨b, ⟨hab, le_rfl⟩, ?_⟩
          rw [abs_le] at hBb' ⊢; constructor <;> linarith
        · push Not at hLoW hHiW
          have hContS : ContinuousOn (fun u => φ u / u) (Icc a b) :=
            hCont.continuousOn.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le ha_pos hu.1))
          obtain ⟨u, hu, hEq⟩ := intermediate_value_Icc hab hContS ⟨le_of_lt hLoW, le_of_lt hHiW⟩
          dsimp only at hEq
          exact ⟨u, hu, by rw [hEq, sub_self, abs_zero]; exact div_nonneg (by linarith) (by positivity)⟩
    choose U hUmem hUerr using hExU
    refine ⟨fun j => φ (U j), ?_, ?_⟩
    · have hUtop : Tendsto U atTop atTop :=
        tendsto_atTop_mono (fun j => (hUmem j).1)
          ((tendsto_cycleT hC₀).comp (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2 * j + 1 by omega) tendsto_id))
      exact (cyclePhi_tendsto_atTop hC₀ humin h1 h2 h3).comp hUtop
    · have hSconv : Tendsto (fun j => φ (U j) / U j) atTop (𝓝 w) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hErr0 : Tendsto (fun j : ℕ => (umax - umin) / (2 * (j : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
          have hDen : Tendsto (fun j : ℕ => (2 * (j : ℝ) + 2) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
          exact tendsto_const_nhds.div_atTop hDen
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hErr0) ε hε
        refine ⟨N, fun j hj => ?_⟩
        rw [Real.dist_eq]
        have h1' := hN j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by positivity))] at h1'
        exact lt_of_le_of_lt (hUerr j) h1'
      have hInvConv : Tendsto (fun j => 1 / (φ (U j) / U j)) atTop (𝓝 d) := by
        have h : Tendsto (fun j => (1 : ℝ) / (φ (U j) / U j)) atTop (𝓝 ((1 : ℝ) / w)) :=
          tendsto_const_nhds.div hSconv (ne_of_gt (by positivity : 0 < w))
        have hdw : (1 : ℝ) / w = d := by dsimp only [w]; field_simp [ne_of_gt hdPos]
        rwa [hdw] at h
      have hRtop : Tendsto (fun j => φ (U j)) atTop atTop := by
        have hUtop : Tendsto U atTop atTop :=
          tendsto_atTop_mono (fun j => (hUmem j).1)
            ((tendsto_cycleT hC₀).comp (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2 * j + 1 by omega) tendsto_id))
        exact (cyclePhi_tendsto_atTop hC₀ humin h1 h2 h3).comp hUtop
      have hDiff0 : Tendsto (fun j => ((Λ₀ ∩ Icc (-φ (U j)) (φ (U j))).ncard : ℝ) / (2 * φ (U j)) -
          1 / (φ (U j) / U j)) atTop (𝓝 0) := by
        have hInvR0 : Tendsto (fun j => (1 : ℝ) / φ (U j)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hRtop
        refine squeeze_zero_norm' ?_ hInvR0
        filter_upwards with j
        have hUj : 0 < U j := lt_of_lt_of_le (cycleT_pos hC₀ (2 * j + 1)) (hUmem j).1
        simpa [Real.norm_eq_abs] using hSymRatio (U j) hUj
      have hSum := hDiff0.add hInvConv
      simpa [zero_add] using hSum

/-! ### Part 4: Perturbation Invariance and Assembly of `lem_2_1_diffeo_proof` -/

lemma perturbation_ncard_Ico_diff {φ : ℝ → ℝ} (hMono : StrictMono φ) {umin : ℝ} (humin : 0 < umin)
    (hGap : ∀ n : ℤ, umin ≤ φ (n + 1) - φ n)
    (hFin : ∀ a b : ℝ, (Set.range (fun n : ℤ => φ n) ∩ Ico a b).Finite)
    {α : ℤ → ℝ} {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : 4 * δ < umin) (hα : ∀ n : ℤ, |α n| ≤ δ)
    (a b : ℝ) :
    let Λ₀ := Set.range (fun n : ℤ => φ n)
    let Λ := Set.range (fun n : ℤ => φ n + α n)
    |((Λ ∩ Ico a b).ncard : ℝ) - ((Λ₀ ∩ Ico a b).ncard : ℝ)| ≤ 2 := by
  intro Λ₀ Λ
  have hPertMono : StrictMono (fun n : ℤ => φ n + α n) := by
    refine strictMono_int_of_lt_succ fun n => ?_
    have h1 := hGap n
    have h2 := abs_le.mp (hα n)
    have h3 := abs_le.mp (hα (n + 1))
    push_cast
    linarith
  have hInj0 : Function.Injective (fun n : ℤ => φ n) :=
    fun m n h => Int.cast_injective (hMono.injective h)
  have hInjP : Function.Injective (fun n : ℤ => φ n + α n) := hPertMono.injective
  let S₀ : Set ℤ := {n : ℤ | φ n ∈ Ico a b}
  let SP : Set ℤ := {n : ℤ | φ n + α n ∈ Ico a b}
  let SL : Set ℤ := {n : ℤ | φ n ∈ Ico (a - δ) (a + δ)}
  let SR : Set ℤ := {n : ℤ | φ n ∈ Ico (b - δ) (b + δ)}
  have hEq0 : Λ₀ ∩ Ico a b = (fun n : ℤ => φ n) '' S₀ := by
    ext y; simp only [Λ₀, S₀, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqP : Λ ∩ Ico a b = (fun n : ℤ => φ n + α n) '' SP := by
    ext y; simp only [Λ, SP, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqL : Λ₀ ∩ Ico (a - δ) (a + δ) = (fun n : ℤ => φ n) '' SL := by
    ext y; simp only [Λ₀, SL, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqR : Λ₀ ∩ Ico (b - δ) (b + δ) = (fun n : ℤ => φ n) '' SR := by
    ext y; simp only [Λ₀, SR, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hFin0 : S₀.Finite := Set.Finite.of_finite_image (hEq0 ▸ hFin a b) hInj0.injOn
  have hFinL : SL.Finite := Set.Finite.of_finite_image (hEqL ▸ hFin (a - δ) (a + δ)) hInj0.injOn
  have hFinR : SR.Finite := Set.Finite.of_finite_image (hEqR ▸ hFin (b - δ) (b + δ)) hInj0.injOn
  have hCardL : SL.ncard ≤ 1 := by
    have := narrow_Ico_ncard_le_one hMono humin hGap (a := a - δ) (b := a + δ) (by linarith)
    rwa [hEqL, Set.ncard_image_of_injective _ hInj0] at this
  have hCardR : SR.ncard ≤ 1 := by
    have := narrow_Ico_ncard_le_one hMono humin hGap (a := b - δ) (b := b + δ) (by linarith)
    rwa [hEqR, Set.ncard_image_of_injective _ hInj0] at this
  -- `SP ⊆ S₀ ∪ SL ∪ SR` and `S₀ ⊆ SP ∪ SL ∪ SR`:
  have hSub1 : SP ⊆ S₀ ∪ (SL ∪ SR) := by
    intro n hn
    simp only [SP, S₀, SL, SR, mem_union, mem_ofPred_eq, mem_Ico] at hn ⊢
    have hαn := abs_le.mp (hα n)
    by_cases hL : φ n < a
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push Not at hL
      by_cases hR : φ n < b
      · exact Or.inl ⟨hL, hR⟩
      · push Not at hR
        -- Wait: `φ n + α n < b` and `φ n ≥ b`, so `b ≤ φ n < b + δ`, Wait: `b - δ ≤ b ≤ φ n < b + δ`!
        -- Need `φ n < b + δ`, which follows from `φ n + α n < b` and `-δ ≤ α n`!
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hSub2 : S₀ ⊆ SP ∪ (SL ∪ SR) := by
    intro n hn
    simp only [SP, S₀, SL, SR, mem_union, mem_ofPred_eq, mem_Ico] at hn ⊢
    have hαn := abs_le.mp (hα n)
    by_cases hL : φ n + α n < a
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push Not at hL
      by_cases hR : φ n + α n < b
      · exact Or.inl ⟨hL, hR⟩
      · push Not at hR
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hFinP : SP.Finite := (hFin0.union (hFinL.union hFinR)).subset hSub1
  have hLe1 : SP.ncard ≤ S₀.ncard + 2 := by
    calc SP.ncard ≤ (S₀ ∪ (SL ∪ SR)).ncard := Set.ncard_le_ncard hSub1 (hFin0.union (hFinL.union hFinR))
      _ ≤ S₀.ncard + (SL ∪ SR).ncard := Set.ncard_union_le S₀ (SL ∪ SR)
      _ ≤ S₀.ncard + (SL.ncard + SR.ncard) := Nat.add_le_add_left (Set.ncard_union_le SL SR) _
      _ ≤ S₀.ncard + 2 := by omega
  have hLe2 : S₀.ncard ≤ SP.ncard + 2 := by
    calc S₀.ncard ≤ (SP ∪ (SL ∪ SR)).ncard := Set.ncard_le_ncard hSub2 (hFinP.union (hFinL.union hFinR))
      _ ≤ SP.ncard + (SL ∪ SR).ncard := Set.ncard_union_le SP (SL ∪ SR)
      _ ≤ SP.ncard + (SL.ncard + SR.ncard) := Nat.add_le_add_left (Set.ncard_union_le SL SR) _
      _ ≤ SP.ncard + 2 := by omega
  rw [hEq0, hEqP, Set.ncard_image_of_injective _ hInj0, Set.ncard_image_of_injective _ hInjP]
  have h1' : (SP.ncard : ℝ) ≤ (S₀.ncard : ℝ) + 2 := by exact_mod_cast hLe1
  have h2' : (S₀.ncard : ℝ) ≤ (SP.ncard : ℝ) + 2 := by exact_mod_cast hLe2
  rw [abs_le]; constructor <;> linarith

lemma perturbation_ncard_Icc_diff {φ : ℝ → ℝ} (hMono : StrictMono φ) {umin : ℝ} (humin : 0 < umin)
    (hGap : ∀ n : ℤ, umin ≤ φ (n + 1) - φ n)
    (hFin : ∀ a b : ℝ, (Set.range (fun n : ℤ => φ n) ∩ Ico a b).Finite)
    {α : ℤ → ℝ} {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : 4 * δ < umin) (hα : ∀ n : ℤ, |α n| ≤ δ)
    (a b : ℝ) :
    let Λ₀ := Set.range (fun n : ℤ => φ n)
    let Λ := Set.range (fun n : ℤ => φ n + α n)
    |((Λ ∩ Icc a b).ncard : ℝ) - ((Λ₀ ∩ Icc a b).ncard : ℝ)| ≤ 2 := by
  intro Λ₀ Λ
  have hPertMono : StrictMono (fun n : ℤ => φ n + α n) := by
    refine strictMono_int_of_lt_succ fun n => ?_
    have h1 := hGap n; have h2 := abs_le.mp (hα n); have h3 := abs_le.mp (hα (n + 1)); push_cast; linarith
  have hInj0 : Function.Injective (fun n : ℤ => φ n) :=
    fun m n h => Int.cast_injective (hMono.injective h)
  have hInjP : Function.Injective (fun n : ℤ => φ n + α n) := hPertMono.injective
  let S₀ : Set ℤ := {n : ℤ | φ n ∈ Icc a b}
  let SP : Set ℤ := {n : ℤ | φ n + α n ∈ Icc a b}
  let SL : Set ℤ := {n : ℤ | φ n ∈ Ico (a - δ) (a + δ + (umin - 4 * δ) / 2)}
  let SR : Set ℤ := {n : ℤ | φ n ∈ Ico (b - δ) (b + δ + (umin - 4 * δ) / 2)}
  have hEq0 : Λ₀ ∩ Icc a b = (fun n : ℤ => φ n) '' S₀ := by
    ext y; simp only [Λ₀, S₀, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqP : Λ ∩ Icc a b = (fun n : ℤ => φ n + α n) '' SP := by
    ext y; simp only [Λ, SP, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqL : Λ₀ ∩ Ico (a - δ) (a + δ + (umin - 4 * δ) / 2) = (fun n : ℤ => φ n) '' SL := by
    ext y; simp only [Λ₀, SL, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hEqR : Λ₀ ∩ Ico (b - δ) (b + δ + (umin - 4 * δ) / 2) = (fun n : ℤ => φ n) '' SR := by
    ext y; simp only [Λ₀, SR, mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hy⟩ => ⟨n, hn ▸ hy, hn⟩, fun ⟨n, hn, hy⟩ => ⟨⟨n, hy⟩, hy ▸ hn⟩⟩
  have hFin0 : S₀.Finite := by
    have hsub : Λ₀ ∩ Icc a b ⊆ Λ₀ ∩ Ico a (b + 1) :=
      inter_subset_inter_right _ fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    exact Set.Finite.of_finite_image ((hFin a (b + 1)).subset hsub |> fun h => hEq0 ▸ h) hInj0.injOn
  have hFinL : SL.Finite := Set.Finite.of_finite_image (hEqL ▸ hFin _ _) hInj0.injOn
  have hFinR : SR.Finite := Set.Finite.of_finite_image (hEqR ▸ hFin _ _) hInj0.injOn
  have hCardL : SL.ncard ≤ 1 := by
    have := narrow_Ico_ncard_le_one hMono humin hGap (a := a - δ)
      (b := a + δ + (umin - 4 * δ) / 2) (by linarith)
    rwa [hEqL, Set.ncard_image_of_injective _ hInj0] at this
  have hCardR : SR.ncard ≤ 1 := by
    have := narrow_Ico_ncard_le_one hMono humin hGap (a := b - δ)
      (b := b + δ + (umin - 4 * δ) / 2) (by linarith)
    rwa [hEqR, Set.ncard_image_of_injective _ hInj0] at this
  have hSub1 : SP ⊆ S₀ ∪ (SL ∪ SR) := by
    intro n hn
    simp only [SP, S₀, SL, SR, mem_union, mem_ofPred_eq, mem_Icc, mem_Ico] at hn ⊢
    have hαn := abs_le.mp (hα n)
    by_cases hL : φ n < a
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push Not at hL
      by_cases hR : φ n ≤ b
      · exact Or.inl ⟨hL, hR⟩
      · push Not at hR
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hSub2 : S₀ ⊆ SP ∪ (SL ∪ SR) := by
    intro n hn
    simp only [SP, S₀, SL, SR, mem_union, mem_ofPred_eq, mem_Icc, mem_Ico] at hn ⊢
    have hαn := abs_le.mp (hα n)
    by_cases hL : φ n + α n < a
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push Not at hL
      by_cases hR : φ n + α n ≤ b
      · exact Or.inl ⟨hL, hR⟩
      · push Not at hR
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hFinP : SP.Finite := (hFin0.union (hFinL.union hFinR)).subset hSub1
  have hLe1 : SP.ncard ≤ S₀.ncard + 2 := by
    calc SP.ncard ≤ (S₀ ∪ (SL ∪ SR)).ncard := Set.ncard_le_ncard hSub1 (hFin0.union (hFinL.union hFinR))
      _ ≤ S₀.ncard + (SL ∪ SR).ncard := Set.ncard_union_le S₀ (SL ∪ SR)
      _ ≤ S₀.ncard + (SL.ncard + SR.ncard) := Nat.add_le_add_left (Set.ncard_union_le SL SR) _
      _ ≤ S₀.ncard + 2 := by omega
  have hLe2 : S₀.ncard ≤ SP.ncard + 2 := by
    calc S₀.ncard ≤ (SP ∪ (SL ∪ SR)).ncard := Set.ncard_le_ncard hSub2 (hFinP.union (hFinL.union hFinR))
      _ ≤ SP.ncard + (SL ∪ SR).ncard := Set.ncard_union_le SP (SL ∪ SR)
      _ ≤ SP.ncard + (SL.ncard + SR.ncard) := Nat.add_le_add_left (Set.ncard_union_le SL SR) _
      _ ≤ SP.ncard + 2 := by omega
  rw [hEq0, hEqP, Set.ncard_image_of_injective _ hInj0, Set.ncard_image_of_injective _ hInjP]
  have h1' : (SP.ncard : ℝ) ≤ (S₀.ncard : ℝ) + 2 := by exact_mod_cast hLe1
  have h2' : (S₀.ncard : ℝ) ≤ (SP.ncard : ℝ) + 2 := by exact_mod_cast hLe2
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 2.1 (Explicit `cyclePhi` Witness):** Constructs `SmoothCycleDiffeo Dmin dmin dmax Dmax C₀`
with underlying map `φ.φ = cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀`. -/
theorem lem_2_1_diffeo_cyclePhi
    (Dmin dmin dmax Dmax C₀ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hC₀ : 1 ≤ C₀) :
    ∃ φ : SmoothCycleDiffeo Dmin dmin dmax Dmax C₀,
      φ.φ = cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ := by
  have hDmax : 0 < Dmax := by linarith
  have hDmax : 0 < Dmax := by linarith
  have humin : 0 < 1 / Dmax := by positivity
  have h1 : 1 / Dmax ≤ 1 / dmax := one_div_le_one_div_of_le (by linarith) hd₃
  have h2 : 1 / dmax ≤ 1 / dmin := one_div_le_one_div_of_le (by linarith) hd₂
  have h3 : 1 / dmin ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin hd₁
  let φ := cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
  have hMono := cyclePhi_strictMono hC₀ humin h1 h2 h3
  have hGaps : ∀ n : ℤ, 1 / Dmax ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ 1 / Dmin := fun n => by
    have hb := cyclePhi_sub_bounds hC₀ h1 h2 h3 (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hFinAll : ∀ a b : ℝ, (Set.range (fun n : ℤ => φ n) ∩ Ico a b).Finite := fun a b => by
    rcases le_or_gt a b with hle | hgt
    · have h1' := (cyclePhi_Ico_card_bounds hDmin hd₁ hd₂ hd₃ hC₀ a (show 0 ≤ b - a by linarith)).1
      have : a + (b - a) = b := by ring
      rwa [this] at h1'
    · have : Ico a b = ∅ := Set.Ico_eq_empty (not_lt.mpr (le_of_lt hgt))
      simp [this]
  refine ⟨{
    φ := φ
    smooth := contDiff_cyclePhi hC₀
    odd := cyclePhi_odd _ _ _ _ C₀ hC₀
    strictMono := hMono
    zero_eq := cyclePhi_zero _ _ _ _ C₀ hC₀
    deriv_bounds := fun t => by
      rw [deriv_cyclePhi]; exact cyclePsi_bounds hC₀ h1 h2 h3 t
    higher_deriv_bounds := fun r hr t => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [iteratedDeriv_cyclePhi_succ hC₀ m t, Nat.succ_sub_one]
      exact abs_iteratedDeriv_cyclePsi_le hC₀ h1 h2 h3 (by omega) t
    midpoint_seq := ⟨midpointSeq C₀, midpointSeq_props hC₀⟩
    int_deriv3 := cyclePhi_int_deriv3 hC₀ h1 h2 h3
    int_deriv2_sq := cyclePhi_int_deriv2_sq hC₀ h1 h2 h3
    base_gaps := hGaps
    perturbed_spectra := fun α δ hδ0 hδ hα => by
      dsimp only
      set Λ₀ : Set ℝ := Set.range (fun n : ℤ => φ n)
      set Λ : Set ℝ := Set.range (fun n : ℤ => φ n + α n)
      have h4δ : 4 * δ < 1 / Dmax := by
        have := mul_lt_mul_of_pos_left hδ (by norm_num : (0 : ℝ) < 4)
        have hEq : 4 * (1 / (4 * Dmax)) = 1 / Dmax := by field_simp [ne_of_gt hDmax]
        linarith
      have hPertGaps : ∀ n : ℤ,
          1 / (2 * Dmax) ≤ (φ (n + 1) + α (n + 1)) - (φ n + α n) ∧
          (φ (n + 1) + α (n + 1)) - (φ n + α n) ≤ 1 / Dmin + 1 / (2 * Dmax) := fun n => by
        obtain ⟨hgl, hgu⟩ := hGaps n
        have hα1 := abs_le.mp (hα n)
        have hα2 := abs_le.mp (hα (n + 1))
        have h2δ : 2 * δ ≤ 1 / (2 * Dmax) := by
          have : 2 * δ < 1 / (2 * Dmax) := by
            have hEq : (1 / Dmax) / 2 = 1 / (2 * Dmax) := by ring
            linarith
          exact le_of_lt this
        exact ⟨by linarith [show 1 / Dmax - 1 / (2 * Dmax) = 1 / (2 * Dmax) by ring],
               by linarith⟩
      have hPertMono : StrictMono (fun n : ℤ => φ n + α n) :=
        strictMono_int_of_lt_succ fun n => by
          have := (hPertGaps n).1
          have : (0 : ℝ) < 1 / (2 * Dmax) := by positivity
          push_cast
          linarith
      have hUD : UniformlyDiscrete1D Λ := by
        refine ⟨1 / (2 * Dmax), by positivity, ?_⟩
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
        have hmn : m ≠ n := fun h => hne (congrArg (fun k : ℤ => φ k + α k) h)
        have hSep : ∀ p q : ℤ, p < q → 1 / (2 * Dmax) ≤ (φ q + α q) - (φ p + α p) := by
          intro p q hpq
          have hle : p + 1 ≤ q := by omega
          have h1' := hPertMono.monotone hle
          have h2' := (hPertGaps p).1
          push_cast at h1'
          linarith
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hPertMono hlt))]; exact hSep m n hlt
        · rw [abs_of_pos (sub_pos.mpr (hPertMono hgt))]; exact hSep n m hgt
      have hBeurEq : beurlingSpectrum1D Λ = beurlingSpectrum1D Λ₀ := by
        ext L
        constructor
        · rintro ⟨x, R, hRtop, hLim⟩
          refine ⟨x, R, hRtop, ?_⟩
          have hDiff0 : Tendsto (fun m =>
              ((Λ₀ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m -
              ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m) atTop (𝓝 0) := by
            refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hRtop (a := (2 : ℝ)))
            filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with m hm
            rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hm, abs_sub_comm]
            exact div_le_div_of_nonneg_right
              (perturbation_ncard_Ico_diff hMono humin (fun n => (hGaps n).1) hFinAll hδ0 h4δ hα _ _)
              (le_of_lt hm)
          simpa [zero_add] using hDiff0.add hLim
        · rintro ⟨x, R, hRtop, hLim⟩
          refine ⟨x, R, hRtop, ?_⟩
          have hDiff0 : Tendsto (fun m =>
              ((Λ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m -
              ((Λ₀ ∩ Ico (x m) (x m + R m)).ncard : ℝ) / R m) atTop (𝓝 0) := by
            refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hRtop (a := (2 : ℝ)))
            filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with m hm
            rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hm]
            exact div_le_div_of_nonneg_right
              (perturbation_ncard_Ico_diff hMono humin (fun n => (hGaps n).1) hFinAll hδ0 h4δ hα _ _)
              (le_of_lt hm)
          simpa [zero_add] using hDiff0.add hLim
      have hSymEq : symSpectrum1D Λ = symSpectrum1D Λ₀ := by
        ext L
        constructor
        · rintro ⟨R, hRtop, hLim⟩
          refine ⟨R, hRtop, ?_⟩
          have hDiff0 : Tendsto (fun m =>
              ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m) -
              ((Λ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m)) atTop (𝓝 0) := by
            refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hRtop (a := (1 : ℝ)))
            filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with m hm
            rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < 2 * R m), abs_sub_comm]
            calc |((Λ ∩ Icc (-R m) (R m)).ncard : ℝ) - ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ)| / (2 * R m)
                ≤ 2 / (2 * R m) := div_le_div_of_nonneg_right
                  (perturbation_ncard_Icc_diff hMono humin (fun n => (hGaps n).1) hFinAll hδ0 h4δ hα _ _)
                  (by linarith)
              _ = 1 / R m := by field_simp [ne_of_gt hm]
          simpa [zero_add] using hDiff0.add hLim
        · rintro ⟨R, hRtop, hLim⟩
          refine ⟨R, hRtop, ?_⟩
          have hDiff0 : Tendsto (fun m =>
              ((Λ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m) -
              ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ) / (2 * R m)) atTop (𝓝 0) := by
            refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hRtop (a := (1 : ℝ)))
            filter_upwards [hRtop.eventually (eventually_gt_atTop 0)] with m hm
            rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < 2 * R m)]
            calc |((Λ ∩ Icc (-R m) (R m)).ncard : ℝ) - ((Λ₀ ∩ Icc (-R m) (R m)).ncard : ℝ)| / (2 * R m)
                ≤ 2 / (2 * R m) := div_le_div_of_nonneg_right
                  (perturbation_ncard_Icc_diff hMono humin (fun n => (hGaps n).1) hFinAll hδ0 h4δ hα _ _)
                  (by linarith)
              _ = 1 / R m := by field_simp [ne_of_gt hm]
          simpa [zero_add] using hDiff0.add hLim
      exact ⟨hUD, hPertGaps, hBeurEq.trans (beurlingSpectrum_cyclePhi hDmin hd₁ hd₂ hd₃ hC₀),
        hSymEq.trans (symSpectrum_cyclePhi hDmin hd₁ hd₂ hd₃ hC₀)⟩
  }, rfl⟩

/-- **Lemma 2.1 (100% Unconditional Proof):** Constructs `SmoothCycleDiffeo Dmin dmin dmax Dmax C₀`. -/
theorem lem_2_1_diffeo_proof
    (Dmin dmin dmax Dmax C₀ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hC₀ : 1 ≤ C₀) :
    Nonempty (SmoothCycleDiffeo Dmin dmin dmax Dmax C₀) :=
  let ⟨φ, _⟩ := lem_2_1_diffeo_cyclePhi Dmin dmin dmax Dmax C₀ hDmin hd₁ hd₂ hd₃ hC₀
  ⟨φ⟩

end Lane1
end KLLevelZero
end
