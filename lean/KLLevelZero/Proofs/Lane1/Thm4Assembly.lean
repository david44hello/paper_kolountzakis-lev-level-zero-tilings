/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import KLLevelZero.Proofs.Lane1.ContractionAndThm1
public import KLLevelZero.Proofs.Lane1.HigherDimProduct
public import KLLevelZero.Proofs.Lane1.HigherDimIrreducible

/-!
# Theorem 4 Assembly — Higher-Dimensional Product and Irreducible Level-Zero Tilings

Combines:
- `thm_1_level_zero_spectra_small` (`ContractionAndThm1.lean`, with explicit `cyclePhi` proximity),
- `symWitness_of_plateau_seq`, `prodPoint_spectra_cube_and_ball`, `prodPoint_fourierVanishesOnRd`,
  `prodPoint_fourierVanishesOn_axisSlab`, `prodPoint_no_nonzero_tiling`, `perturbed_prod_spectra_eq`
  (`HigherDimProduct.lean`), and
- `banach_contraction_Rd`, `fourierVanishes_perturbed_Rd`, `tiles_everywhere_Rd_of_vanishes`,
  `zeroParallelogram_consequences` (`HigherDimIrreducible.lean`)
to prove `thm_4_higher_dim_irreducible_proof` matching `KLLevelZero/Paper/Statements.lean` verbatim.
-/

@[expose] public section

namespace KLLevelZero.Lane1

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-- Ratio `cycleT' C₀ m / cycleT C₀ m → 0` along any sequence `idx : ℕ → ℕ` with `idx k → ∞` and `1 ≤ idx k`. -/
private lemma tendsto_cycleT'_div_cycleT {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (idx : ℕ → ℕ) (hPos : ∀ k, 1 ≤ idx k) (hTop : Tendsto idx atTop atTop) :
    Tendsto (fun k => cycleT' C₀ (idx k) / cycleT C₀ (idx k)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun k => 1 / ((idx k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have h1 : Tendsto (fun k => (idx k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hTop).atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hInv
  · have hT' : 0 ≤ cycleT' C₀ (idx k) := by
      unfold cycleT'
      linarith [cycleT_pos hC₀ (idx k - 1), excursionE_pos hC₀ (hPos k)]
    exact div_nonneg hT' (cycleT_pos hC₀ (idx k)).le
  · have hm : 1 ≤ idx k := hPos k
    have hT'_pos : 0 < cycleT' C₀ (idx k) := by
      unfold cycleT'
      linarith [cycleT_pos hC₀ (idx k - 1), excursionE_pos hC₀ hm]
    have hE1 : 0 < excursionE C₀ (idx k + 1) := excursionE_pos hC₀ (by omega)
    have hSqPos : (0 : ℝ) < ((idx k : ℝ) + 1) ^ 2 := by positivity
    have hT_ge : ((idx k : ℝ) + 1) ^ 2 * cycleT' C₀ (idx k) ≤ cycleT C₀ (idx k) := by
      rw [cycleT_eq_T'_add_L hm]
      have hL_ge : ((idx k : ℝ) + 1) ^ 2 * cycleT' C₀ (idx k) ≤ cycleL C₀ (idx k) := by
        unfold cycleL cycleT'
        nlinarith
      linarith
    have hT_pos : 0 < cycleT C₀ (idx k) := cycleT_pos hC₀ (idx k)
    rw [div_le_div_iff₀ hT_pos hSqPos, one_mul]
    linarith

/-- Symmetric plateau witness for `lam₁` near `cyclePhi` at both endpoints `{dmin, dmax}`. -/
private lemma symWitness_of_cyclePhi_pert
    {Dmin dmin dmax Dmax C₀ g_min : ℝ} (hC₀ : 1 ≤ C₀)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (hg_min : 0 < g_min) {lam₁ : ℤ → ℝ}
    (hGap : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k)
    (hPert : ∀ n : ℤ,
      |lam₁ n - cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀ (n : ℝ)| ≤ 1 / (8 * Dmax)) :
    ∀ L ∈ ({dmin, dmax} : Set ℝ), ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun k => ((Set.range lam₁ ∩ Icc (-(s * R k)) (s * R k)).ncard : ℝ) /
          (2 * s * R k)) atTop (𝓝 L) := by
  have hDmax : 0 < Dmax := by linarith
  have hdmin_pos : 0 < dmin := by linarith
  have hdmax_pos : 0 < dmax := by linarith
  have humin : 0 < 1 / Dmax := by positivity
  have h1 : 1 / Dmax ≤ 1 / dmax := one_div_le_one_div_of_le hdmax_pos hd₃
  have h2 : 1 / dmax ≤ 1 / dmin := one_div_le_one_div_of_le hdmin_pos hd₂
  have h3 : 1 / dmin ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin hd₁
  let φ := cyclePhi (1 / Dmax) (1 / dmax) (1 / dmin) (1 / Dmin) C₀ hC₀
  have hLip : ∀ x y : ℝ, x ≤ y →
      (1 / Dmax) * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ (1 / Dmin) * (y - x) :=
    fun x y hxy => cyclePhi_sub_bounds hC₀ h1 h2 h3 hxy
  intro L hL
  rcases hL with rfl | rfl
  · -- L = dmin: even main plateaus idx k = 2 * (k + 1)
    let idx : ℕ → ℕ := fun k => 2 * (k + 1)
    have hIdxPos : ∀ k, 1 ≤ idx k := fun k => by dsimp only [idx]; omega
    have hIdxTop : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun k => by change k ≤ 2 * (k + 1); omega) tendsto_id
    refine symWitness_of_plateau_seq (φ := φ) hg_min hGap humin (by positivity) hdmin_pos
      (cyclePhi_odd _ _ _ _ C₀ hC₀) (cyclePhi_zero _ _ _ _ C₀ hC₀) hLip hPert
      (fun k => cycleT' C₀ (idx k)) (fun k => cycleT C₀ (idx k))
      (fun k => by unfold cycleT'; linarith [cycleT_pos hC₀ (idx k - 1), excursionE_pos hC₀ (hIdxPos k)])
      (fun k => by rw [cycleT_eq_T'_add_L (hIdxPos k)]; linarith [cycleL_pos hC₀ (hIdxPos k)])
      ((tendsto_cycleT hC₀).comp hIdxTop)
      (tendsto_cycleT'_div_cycleT hC₀ idx hIdxPos hIdxTop)
      (fun k t ht => by
        have hPl := cyclePhi_on_main_plateau (umin := 1 / Dmax) (vmin := 1 / dmax) (vplus := 1 / L)
          (umax := 1 / Dmin) hC₀ (hIdxPos k) ht.1 ht.2
        have hV : cycleV (1 / dmax) (1 / L) (idx k) = 1 / L := by
          unfold cycleV; dsimp only [idx]
          have hne : ¬ (2 * (k + 1) = 0 ∨ 2 * (k + 1) % 2 = 1) := by omega
          simp only [hne, ↓reduceIte]
        rw [hV, one_div_mul_eq_div] at hPl
        exact hPl)
  · -- L = dmax: odd main plateaus idx k = 2 * k + 1
    let idx : ℕ → ℕ := fun k => 2 * k + 1
    have hIdxPos : ∀ k, 1 ≤ idx k := fun k => by dsimp only [idx]; omega
    have hIdxTop : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
    refine symWitness_of_plateau_seq (φ := φ) hg_min hGap humin (by positivity) hdmax_pos
      (cyclePhi_odd _ _ _ _ C₀ hC₀) (cyclePhi_zero _ _ _ _ C₀ hC₀) hLip hPert
      (fun k => cycleT' C₀ (idx k)) (fun k => cycleT C₀ (idx k))
      (fun k => by unfold cycleT'; linarith [cycleT_pos hC₀ (idx k - 1), excursionE_pos hC₀ (hIdxPos k)])
      (fun k => by rw [cycleT_eq_T'_add_L (hIdxPos k)]; linarith [cycleL_pos hC₀ (hIdxPos k)])
      ((tendsto_cycleT hC₀).comp hIdxTop)
      (tendsto_cycleT'_div_cycleT hC₀ idx hIdxPos hIdxTop)
      (fun k t ht => by
        have hPl := cyclePhi_on_main_plateau (umin := 1 / Dmax) (vmin := 1 / L) (vplus := 1 / dmin)
          (umax := 1 / Dmin) hC₀ (hIdxPos k) ht.1 ht.2
        have hV : cycleV (1 / L) (1 / dmin) (idx k) = 1 / L := by
          unfold cycleV; dsimp only [idx]
          have hodd : 2 * k + 1 = 0 ∨ (2 * k + 1) % 2 = 1 := Or.inr (by omega)
          simp only [hodd, ↓reduceIte]
        rw [hV, one_div_mul_eq_div] at hPl
        exact hPl)

/-- **Theorem 4 (100% Unconditional Proof):** Higher-dimensional (`d ≥ 2`) product and
zero-parallelogram totally irreducible level-zero Schwartz tilings realizing arbitrary cube
and Euclidean-ball density spectra. -/
theorem thm_4_higher_dim_irreducible_proof
    (d : ℕ) (hd : 2 ≤ d)
    (Dmin dmin dmax Dmax a₁ b₁ : ℝ)
    (hDmin : 0 < Dmin) (hd₁ : Dmin ≤ dmin) (hd₂ : dmin ≤ dmax) (hd₃ : dmax ≤ Dmax)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < Dmin / 2) :
    (∃ (lam₁ : ℤ → ℝ),
      let Λprod : Set (Euc d) := Set.range (prodPoint d lam₁)
      UniformlyDiscreteRd d Λprod ∧
      RelativelyDenseRd d Λprod ∧
      BoundedDensityRd d Λprod ∧
      FourierVanishesOnRd d Λprod
        {ξ : Euc d | a₁ < |ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩| ∧
          |ξ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩| < b₁} ∧
      (∀ K : WindowShape,
        beurlingSpectrumRd d K Λprod = Set.Icc Dmin Dmax ∧
        symSpectrumRd d K Λprod = Set.Icc dmin dmax) ∧
      (Dmin < Dmax → ∀ (g : Euc d → ℂ) (w : ℂ), Integrable g → w ≠ 0 →
        ¬ TilesAtLevelRd d g Λprod w)) ∧
    (∃ (lam₁ : ℤ → ℝ) (α β₂ : (Fin d → ℤ) → ℝ),
      Summable (fun n : Fin d → ℤ => (α n) ^ 2) ∧
      Summable (fun n : Fin d → ℤ => (β₂ n) ^ 2) ∧
      let e₁ : Euc d := EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
      let e₂ : Euc d := EuclideanSpace.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ 1
      let Λ : Set (Euc d) := Set.range (fun n : Fin d → ℤ =>
        prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂)
      UniformlyDiscreteRd d Λ ∧
      RelativelyDenseRd d Λ ∧
      BoundedDensityRd d Λ ∧
      FourierVanishesOnRd d Λ (axisSlab d a₁ b₁) ∧
      (∀ F : 𝓢(Euc d, ℂ), IsRealEvenSchwartzRd d F →
        tsupport (𝓕 (F : Euc d → ℂ)) ⊆ axisSlab d a₁ b₁ →
        TilesEverywhereWithTailRd d (fun x => F x) Λ 0) ∧
      (∀ K : WindowShape,
        beurlingSpectrumRd d K Λ = Set.Icc Dmin Dmax ∧
        symSpectrumRd d K Λ = Set.Icc dmin dmax) ∧
      ZeroParallelogram Λ ∧
      ¬ IsAffineProductImage d Λ ∧
      HasTrivialTranslationSymmetry d Λ ∧
      (∀ c : ℝ, Set.Subsingleton
        {x : Euc d | x ∈ Λ ∧ x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ = c})) := by
  have hd1 : 1 ≤ d := by omega
  have hDmax : 0 < Dmax := by linarith
  have hb₁_pos : 0 < b₁ := lt_trans ha₁ hab₁
  have hWin : InHalfWindow 0 Dmin Dmax a₁ b₁ :=
    Or.inl ⟨by simp [ha₁], hab₁, by push_cast; linarith⟩
  -- Choose δTarget small enough that 2 * b₁ * g_max < 1
  have h1sub : 0 < 1 - 2 * b₁ / Dmin := by
    have : 2 * b₁ / Dmin < 1 := (div_lt_one hDmin).mpr (by linarith)
    linarith
  let δTarget : ℝ := (1 - 2 * b₁ / Dmin) / (8 * b₁)
  have hδTarget : 0 < δTarget := by dsimp only [δTarget]; positivity
  obtain ⟨C₀, hC₀, lam₁, _, hPertCycle, _, hGap, _, _, _, _, _, hVanish1D, hBeur1D, hSym1D⟩ :=
    thm_1_level_zero_spectra_small 0 Dmin dmin dmax Dmax a₁ b₁ δTarget
      hDmin hd₁ hd₂ hd₃ ha₁ hWin hδTarget
  let g_min : ℝ := 1 / (2 * Dmax)
  let g_max : ℝ := 1 / Dmin + 2 * min (1 / (8 * Dmax)) δTarget
  have hg_min : 0 < g_min := by dsimp only [g_min]; positivity
  have hg_le : g_min ≤ g_max := by
    dsimp only [g_min, g_max]
    have h1 : 1 / (2 * Dmax) ≤ 1 / Dmin := one_div_le_one_div_of_le hDmin (by linarith)
    have h2 : 0 ≤ 2 * min (1 / (8 * Dmax)) δTarget := by positivity
    linarith
  have h2bg : 2 * b₁ * g_max < 1 := by
    have hmin : min (1 / (8 * Dmax)) δTarget ≤ δTarget := min_le_right _ _
    have hcalc : 2 * b₁ * g_max ≤ 2 * b₁ * (1 / Dmin + 2 * δTarget) := by
      dsimp only [g_max]; nlinarith [hb₁_pos]
    have hEq : 2 * b₁ * (1 / Dmin + 2 * δTarget) = (1 + 2 * b₁ / Dmin) / 2 := by
      dsimp only [δTarget]; field_simp [ne_of_gt hDmin, ne_of_gt hb₁_pos]; ring
    linarith
  have hGap1 : ∀ k : ℤ, g_min ≤ lam₁ (k + 1) - lam₁ k := fun k => (hGap k).1
  have hSymWitness := symWitness_of_cyclePhi_pert hC₀ hDmin hd₁ hd₂ hd₃ hg_min hGap1 hPertCycle
  -- Common product-lattice facts
  have hProdUD := prodPoint_uniformlyDiscreteRd hd1 hg_min hGap1
  have hProdRD := prodPoint_relativelyDenseRd hd1 hg_min hGap
  have hProdBD := prodPoint_boundedDensityRd hd1 hg_min hGap1
  have hProdVanishSlab := prodPoint_fourierVanishesOnRd hd hg_min hGap1 hVanish1D
  have hProdVanishAxis := prodPoint_fourierVanishesOn_axisSlab hd hg_min hGap1 hVanish1D
  obtain ⟨hProdBeur, hProdSym⟩ := prodPoint_spectra_cube_and_ball hd hg_min hGap (by linarith) hd₂
    hBeur1D hSym1D hSymWitness
  constructor
  · -- Part (1): Product lattice Λ_prod = Λ₁ × ℤ^{d-1}
    refine ⟨lam₁, hProdUD, hProdRD, hProdBD, hProdVanishSlab, fun K => ⟨hProdBeur K, hProdSym K⟩, ?_⟩
    intro hDlt
    have hDmin_mem : Dmin ∈ beurlingSpectrumRd d .cube (Set.range (prodPoint d lam₁)) := by
      rw [hProdBeur .cube]; exact ⟨le_rfl, hDlt.le⟩
    have hDmax_mem : Dmax ∈ beurlingSpectrumRd d .cube (Set.range (prodPoint d lam₁)) := by
      rw [hProdBeur .cube]; exact ⟨hDlt.le, le_rfl⟩
    exact prodPoint_no_nonzero_tiling hd1 hg_min hGap1 hDlt hDmin_mem hDmax_mem
  · -- Part (2): Zero-parallelogram irreducible perturbation Λ = {μ_n + α_n e₁ + β₂_n e₂}
    obtain ⟨Aadj, α, β₂, hAadjInner, hSumNorm, hβInj, hβSidon, hEqAe⟩ :=
      banach_contraction_Rd d hd a₁ b₁ g_min g_max lam₁ ha₁ hab₁ hg_min hg_le h2bg hGap
    have hαSum : Summable (fun n : Fin d → ℤ => (α n) ^ 2) := by
      have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) α).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    have hβSum : Summable (fun n : Fin d → ℤ => (β₂ n) ^ 2) := by
      have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) β₂).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
    let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩
    let e₁ : Euc d := EuclideanSpace.single i₀ 1
    let e₂ : Euc d := EuclideanSpace.single i₁ 1
    let v : (Fin d → ℤ) → Euc d := fun n => α n • e₁ + β₂ n • e₂
    have hvBnd : ∀ n : Fin d → ℤ, ‖v n‖ ≤ ‖α‖ + ‖β₂‖ := fun n => by
      have he1 : ‖e₁‖ = 1 := by simp [e₁]
      have he2 : ‖e₂‖ = 1 := by simp [e₂]
      calc ‖α n • e₁ + β₂ n • e₂‖
          ≤ ‖α n • e₁‖ + ‖β₂ n • e₂‖ := norm_add_le _ _
        _ = |α n| + |β₂ n| := by rw [norm_smul, norm_smul, he1, he2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖α‖ + ‖β₂‖ := add_le_add
            (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) α n)
            (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) β₂ n)
    obtain ⟨hUD, hRD, hBD, hSpecEq⟩ := perturbed_prod_spectra_eq hd1 hg_min hGap
      (add_nonneg (norm_nonneg α) (norm_nonneg β₂)) hSumNorm hvBnd
    have hRangeEq : Set.range (fun n : Fin d → ℤ => prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂) =
        Set.range (fun n : Fin d → ℤ => prodPoint d lam₁ n + v n) := by
      congr 1; ext n; dsimp only [v]; rw [add_assoc]
    rw [← hRangeEq] at hUD hRD hBD hSpecEq
    have hMuInj : Function.Injective (prodPoint d lam₁) := fun m n h => by
      by_contra hne
      have hsep := prodPoint_dist_ge hd1 hg_min hGap1 hne
      rw [h, dist_self] at hsep
      linarith [lt_min hg_min zero_lt_one]
    have hCoord1 : ∀ n : Fin d → ℤ,
        (prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂) i₁ = (n i₁ : ℝ) + β₂ n := fun n => by
      have hi10 : i₁ ≠ i₀ := fun h => by have hv := congrArg Fin.val h; simp [i₁, i₀] at hv
      have h1 : (prodPoint d lam₁ n) i₁ = (n i₁ : ℝ) := prodPoint_coord_pos lam₁ n (by simp [i₁])
      have h2 : e₁ i₁ = 0 := by simp [e₁, hi10]
      have h3 : e₂ i₁ = 1 := by simp [e₂]
      simp [PiLp.add_apply, PiLp.smul_apply, h1, h2, h3]
    have hCoord1Inj : Function.Injective (fun n : Fin d → ℤ =>
        (prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂) i₁) := by
      simpa only [hCoord1] using hβInj
    have hCoord1Sidon : ∀ n₁ n₂ n₃ n₄ : Fin d → ℤ,
        (prodPoint d lam₁ n₁ + α n₁ • e₁ + β₂ n₁ • e₂) i₁ +
          (prodPoint d lam₁ n₄ + α n₄ • e₁ + β₂ n₄ • e₂) i₁ =
        (prodPoint d lam₁ n₂ + α n₂ • e₁ + β₂ n₂ • e₂) i₁ +
          (prodPoint d lam₁ n₃ + α n₃ • e₁ + β₂ n₃ • e₂) i₁ →
        (n₁ = n₂ ∧ n₄ = n₃) ∨ (n₁ = n₃ ∧ n₄ = n₂) := by
      simpa only [hCoord1] using hβSidon
    have hLamInj : Function.Injective (fun n : Fin d → ℤ =>
        prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂) := fun m n h =>
      hCoord1Inj (congrArg (fun x : Euc d => x i₁) h)
    have hVanishΛ := fourierVanishes_perturbed_Rd d hd a₁ b₁ ha₁ hab₁ lam₁ Aadj α β₂
      hMuInj hLamInj hProdBD hBD hProdVanishAxis hAadjInner hEqAe
    have hTilesΛ : ∀ F : 𝓢(Euc d, ℂ), IsRealEvenSchwartzRd d F →
        tsupport (𝓕 (F : Euc d → ℂ)) ⊆ axisSlab d a₁ b₁ →
        TilesEverywhereWithTailRd d (fun x => F x)
          (Set.range (fun n : Fin d → ℤ => prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂)) 0 :=
      fun F _ hSupp => tiles_everywhere_Rd_of_vanishes hd1 hBD hVanishΛ F hSupp
    obtain ⟨hZP, hNoAff, hTriv, hHyp⟩ := zeroParallelogram_consequences hd
      (fun n : Fin d → ℤ => prodPoint d lam₁ n + α n • e₁ + β₂ n • e₂) hCoord1Inj hCoord1Sidon
    refine ⟨lam₁, (fun n => α n), (fun n => β₂ n), hαSum, hβSum, hUD, hRD, hBD, hVanishΛ, hTilesΛ,
      fun K => ⟨(hSpecEq K).1.trans (hProdBeur K), (hSpecEq K).2.trans (hProdSym K)⟩,
      hZP, hNoAff, hTriv, hHyp⟩

end KLLevelZero.Lane1
end
