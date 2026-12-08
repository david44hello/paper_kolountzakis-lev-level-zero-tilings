/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import KLLevelZero.Proofs.Lane2.Thm2Part1

/-!
# Main Assembly of Theorem 2 (Part 1a & 1b: Sharp Universal Spectral-Gap Lower Density Bound)

Completes the proof of `b - a ≤ D⁻(Λ)` (unconditionally when `0 < D⁻(Λ)`, and for all nonempty
bounded-density `Λ` given `KL21RelativeDensity`).
-/

@[expose] public section

namespace KLLevelZero.Lane2

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

/-- For any bounded-density set `Λ` (constant `M`) and any `a : ℝ`, `Λ ∩ Ioc a (a + 1)` is finite
with cardinality at most `M` (shift to the minimum point `x_min ∈ Λ ∩ Ioc a (a + 1)`). -/
lemma BoundedDensity1D.finite_and_ncard_Ioc_le {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    (a : ℝ) : (Λ ∩ Ioc a (a + 1)).Finite ∧ (Λ ∩ Ioc a (a + 1)).ncard ≤ M := by
  have hfin : (Λ ∩ Ioc a (a + 1)).Finite :=
    (BoundedDensity1D.finite_Icc hM a (a + 1)).subset (fun z ⟨h1, h2, h3⟩ => ⟨h1, h2.le, h3⟩)
  refine ⟨hfin, ?_⟩
  by_cases hemp : (Λ ∩ Ioc a (a + 1)) = ∅
  · rw [hemp, Set.ncard_empty]; exact Nat.zero_le M
  · have hne : hfin.toFinset.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]; exact Set.nonempty_iff_ne_empty.mpr hemp
    set xmin := hfin.toFinset.min' hne
    have hxmin_mem : xmin ∈ Λ ∩ Ioc a (a + 1) := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hsub : Λ ∩ Ioc a (a + 1) ⊆ Λ ∩ Ico xmin (xmin + 1) := by
      intro z hz
      have hz_ge : xmin ≤ z := Finset.min'_le _ _ (hfin.mem_toFinset.mpr hz)
      exact ⟨hz.1, hz_ge, by linarith [hxmin_mem.2.1, hz.2.2]⟩
    exact (Set.ncard_le_ncard hsub (hM xmin).1).trans (hM xmin).2

/-- Elementary telescoping bound: for `R ≥ 1`, `∑'_{m : ℕ} (R / (R + m))² ≤ 2 * R`. -/
lemma summable_and_tsum_ratio_sq_le {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun m : ℕ => (R / (R + (m : ℝ))) ^ 2) ∧
    (∑' m : ℕ, (R / (R + (m : ℝ))) ^ 2) ≤ 2 * R := by
  have hRpos : 0 < R := by linarith
  have htele : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), (R / (R + (m : ℝ))) ^ 2 ≤ 1 + R := by
    intro N
    have hsplit : ∑ m ∈ Finset.range (N + 1), (R / (R + (m : ℝ))) ^ 2 =
        1 + ∑ m ∈ Finset.range N, (R / (R + ((m : ℝ) + 1))) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp [div_self hRpos.ne', add_comm]
    rw [hsplit]
    have hpt : ∀ m : ℕ, (R / (R + ((m : ℝ) + 1))) ^ 2 ≤
        R ^ 2 * (1 / (R + (m : ℝ)) - 1 / (R + ((m : ℝ) + 1))) := by
      intro m
      have h1 : 0 < R + (m : ℝ) := by positivity
      have h2 : 0 < R + ((m : ℝ) + 1) := by positivity
      have heq : R ^ 2 * (1 / (R + (m : ℝ)) - 1 / (R + ((m : ℝ) + 1))) =
          R ^ 2 / ((R + (m : ℝ)) * (R + ((m : ℝ) + 1))) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [heq, div_pow]
      apply div_le_div_of_nonneg_left (sq_nonneg R) (mul_pos h1 h2)
      nlinarith
    have hsum_tele : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / (R + (m : ℝ)) - 1 / (R + ((m : ℝ) + 1))) =
        1 / R - 1 / (R + (n : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hle : ∑ m ∈ Finset.range N, (R / (R + ((m : ℝ) + 1))) ^ 2 ≤ R := by
      calc _ ≤ ∑ m ∈ Finset.range N, R ^ 2 * (1 / (R + (m : ℝ)) - 1 / (R + ((m : ℝ) + 1))) :=
            Finset.sum_le_sum fun m _ => hpt m
        _ = R ^ 2 * (1 / R - 1 / (R + (N : ℝ))) := by rw [← Finset.mul_sum, hsum_tele N]
        _ ≤ R ^ 2 * (1 / R) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
            linarith [show (0 : ℝ) ≤ 1 / (R + (N : ℝ)) by positivity]
        _ = R := by field_simp [hRpos.ne']
    linarith
  have hfin_le : ∀ F : Finset ℕ, ∑ m ∈ F, (R / (R + (m : ℝ))) ^ 2 ≤ 2 * R := by
    intro F
    set N := F.sup id + 1
    have hsub : F ⊆ Finset.range (N + 1) := by
      intro m hm
      rw [Finset.mem_range]
      have : m ≤ F.sup id := Finset.le_sup (f := id) hm
      omega
    calc ∑ m ∈ F, (R / (R + (m : ℝ))) ^ 2
        ≤ ∑ m ∈ Finset.range (N + 1), (R / (R + (m : ℝ))) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ 1 + R := htele N
      _ ≤ 2 * R := by linarith
  have hsumm : Summable (fun m : ℕ => (R / (R + (m : ℝ))) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩

/-- Exterior inverse-square sum over bounded-density `Λ`:
`∑'_{y : Λ, R ≤ |y|} (R / |y|)² ≤ 4 * M * R` for `R ≥ 1`. -/
lemma exterior_ratio_sq_tsum_le {Λ : Set ℝ} {M : ℕ}
    (hM : ∀ x : ℝ, (Λ ∩ Ico x (x + 1)).Finite ∧ (Λ ∩ Ico x (x + 1)).ncard ≤ M)
    {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun y : {z : Λ // R ≤ |(z : ℝ)|} => (R / |(y.1 : ℝ)|) ^ 2) ∧
    (∑' y : {z : Λ // R ≤ |(z : ℝ)|}, (R / |(y.1 : ℝ)|) ^ 2) ≤ 4 * (M : ℝ) * R := by
  have hRpos : 0 < R := by linarith
  obtain ⟨hsumm_m, htsum_m⟩ := summable_and_tsum_ratio_sq_le hR
  let f : {z : Λ // R ≤ |(z : ℝ)|} → Bool × ℕ := fun y =>
    (decide (0 ≤ (y.1 : ℝ)), Nat.floor (|(y.1 : ℝ)| - R))
  have hfiber_fin_card : ∀ p : Bool × ℕ,
      Finite {y : {z : Λ // R ≤ |(z : ℝ)|} // f y = p} ∧
      (∀ (inst : Fintype {y : {z : Λ // R ≤ |(z : ℝ)|} // f y = p}),
        @Fintype.card _ inst ≤ M) := by
    intro ⟨b, m⟩
    cases b with
    | true =>
      have hbin := hM (R + (m : ℝ))
      let emb : {y : {z : Λ // R ≤ |(z : ℝ)|} // f y = (true, m)} →
          (Λ ∩ Ico (R + (m : ℝ)) (R + (m : ℝ) + 1) : Set ℝ) := fun ⟨y, hy⟩ =>
        ⟨y.1.1, y.1.2, by
          have hb : 0 ≤ (y.1 : ℝ) := of_decide_eq_true (congrArg Prod.fst hy)
          have hm : Nat.floor (|(y.1 : ℝ)| - R) = m := congrArg Prod.snd hy
          rw [abs_of_nonneg hb] at hm
          have h1 : (m : ℝ) ≤ (y.1 : ℝ) - R := hm ▸ Nat.floor_le (by linarith [abs_of_nonneg hb ▸ y.2])
          have h2 : (y.1 : ℝ) - R < (m : ℝ) + 1 := hm ▸ Nat.lt_floor_add_one ((y.1 : ℝ) - R)
          exact ⟨by linarith, by linarith⟩⟩
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun p : (Λ ∩ Ico (R + (m : ℝ)) (R + (m : ℝ) + 1) : Set ℝ) => (p : ℝ)) hab)))
      have : Finite (Λ ∩ Ico (R + (m : ℝ)) (R + (m : ℝ) + 1) : Set ℝ) := hbin.1.to_subtype
      refine ⟨Finite.of_injective emb hinj, fun inst => ?_⟩
      let inst2 : Fintype (Λ ∩ Ico (R + (m : ℝ)) (R + (m : ℝ) + 1) : Set ℝ) := hbin.1.fintype
      calc @Fintype.card _ inst
          ≤ @Fintype.card _ inst2 := @Fintype.card_le_of_injective _ _ inst inst2 emb hinj
        _ = (Λ ∩ Ico (R + (m : ℝ)) (R + (m : ℝ) + 1)).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hbin.1]
            exact (@Set.Finite.card_toFinset _ _ inst2 hbin.1).symm
        _ ≤ M := hbin.2
    | false =>
      have hbin := BoundedDensity1D.finite_and_ncard_Ioc_le hM (-(R + (m : ℝ) + 1))
      let emb : {y : {z : Λ // R ≤ |(z : ℝ)|} // f y = (false, m)} →
          (Λ ∩ Ioc (-(R + (m : ℝ) + 1)) (-(R + (m : ℝ) + 1) + 1) : Set ℝ) := fun ⟨y, hy⟩ =>
        ⟨y.1.1, y.1.2, by
          have hb : ¬ (0 ≤ (y.1 : ℝ)) := of_decide_eq_false (congrArg Prod.fst hy)
          have hneg : (y.1 : ℝ) < 0 := not_le.mp hb
          have hm : Nat.floor (|(y.1 : ℝ)| - R) = m := congrArg Prod.snd hy
          rw [abs_of_neg hneg] at hm
          have h1 : (m : ℝ) ≤ -(y.1 : ℝ) - R := hm ▸ Nat.floor_le (by linarith [abs_of_neg hneg ▸ y.2])
          have h2 : -(y.1 : ℝ) - R < (m : ℝ) + 1 := hm ▸ Nat.lt_floor_add_one (-(y.1 : ℝ) - R)
          exact ⟨by linarith, by linarith⟩⟩
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun p : (Λ ∩ Ioc (-(R + (m : ℝ) + 1)) (-(R + (m : ℝ) + 1) + 1) : Set ℝ) => (p : ℝ)) hab)))
      have : Finite (Λ ∩ Ioc (-(R + (m : ℝ) + 1)) (-(R + (m : ℝ) + 1) + 1) : Set ℝ) := hbin.1.to_subtype
      refine ⟨Finite.of_injective emb hinj, fun inst => ?_⟩
      let inst2 : Fintype (Λ ∩ Ioc (-(R + (m : ℝ) + 1)) (-(R + (m : ℝ) + 1) + 1) : Set ℝ) := hbin.1.fintype
      calc @Fintype.card _ inst
          ≤ @Fintype.card _ inst2 := @Fintype.card_le_of_injective _ _ inst inst2 emb hinj
        _ = (Λ ∩ Ioc (-(R + (m : ℝ) + 1)) (-(R + (m : ℝ) + 1) + 1)).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hbin.1]
            exact (@Set.Finite.card_toFinset _ _ inst2 hbin.1).symm
        _ ≤ M := hbin.2
  have hfiber_sum : ∀ p : Bool × ℕ,
      (∑' y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p}, (R / |(y.1.1 : ℝ)|) ^ 2) ≤
        (M : ℝ) * (R / (R + (p.2 : ℝ))) ^ 2 := by
    intro p
    have := (hfiber_fin_card p).1
    let instp : Fintype {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hpt : ∀ y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p},
        (R / |(y.1.1 : ℝ)|) ^ 2 ≤ (R / (R + (p.2 : ℝ))) ^ 2 := by
      intro y
      have hm : Nat.floor (|(y.1.1 : ℝ)| - R) = p.2 := congrArg Prod.snd y.2
      have hge : R + (p.2 : ℝ) ≤ |(y.1.1 : ℝ)| := by
        have := hm ▸ Nat.floor_le (sub_nonneg.mpr y.1.2)
        linarith
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hRpos.le (by positivity) hge) 2
    calc ∑ y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p}, (R / |(y.1.1 : ℝ)|) ^ 2
        ≤ ∑ _y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p}, (R / (R + (p.2 : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = (@Fintype.card _ instp : ℝ) * (R / (R + (p.2 : ℝ))) ^ 2 := by simp
      _ ≤ (M : ℝ) * (R / (R + (p.2 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hfiber_fin_card p).2 instp)) (sq_nonneg _)
  have hsum_dom : Summable (fun p : Bool × ℕ => (M : ℝ) * (R / (R + (p.2 : ℝ))) ^ 2) := by
    have h1 : Summable (fun p : Bool × ℕ => (R / (R + (p.2 : ℝ))) ^ 2) :=
      (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun _ => hsumm_m, Summable.of_finite⟩
    exact h1.mul_left (M : ℝ)
  have hsum_p : Summable (fun p : Bool × ℕ =>
      ∑' y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p}, (R / |(y.1.1 : ℝ)|) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hfiber_sum hsum_dom
  have hsum_sigma : Summable (fun q : (p : Bool × ℕ) × {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p} =>
      (R / |(q.2.1.1 : ℝ)|) ^ 2) :=
    (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun p => by have := (hfiber_fin_card p).1; exact Summable.of_finite, hsum_p⟩
  have hsum_all : Summable (fun y : {z : Λ // R ≤ |(z : ℝ)|} => (R / |(y.1 : ℝ)|) ^ 2) :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mp hsum_sigma
  refine ⟨hsum_all, ?_⟩
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq]
  have heq_s : (fun c : (p : Bool × ℕ) × {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p} =>
      (R / |(((Equiv.sigmaFiberEquiv f c : {z : Λ // R ≤ |(z : ℝ)|}) : Λ) : ℝ)|) ^ 2) =
      fun q => (R / |(q.2.1.1 : ℝ)|) ^ 2 := rfl
  rw [heq_s, hsum_sigma.tsum_sigma' (fun p => by have := (hfiber_fin_card p).1; exact Summable.of_finite)]
  calc (∑' p : Bool × ℕ, ∑' y : {z : {w : Λ // R ≤ |(w : ℝ)|} // f z = p}, (R / |(y.1.1 : ℝ)|) ^ 2)
      ≤ ∑' p : Bool × ℕ, (M : ℝ) * (R / (R + (p.2 : ℝ))) ^ 2 := hsum_p.tsum_le_tsum hfiber_sum hsum_dom
    _ = 2 * (M : ℝ) * (∑' m : ℕ, (R / (R + (m : ℝ))) ^ 2) := by
        rw [tsum_mul_left]
        have h1 : Summable (fun p : Bool × ℕ => (R / (R + (p.2 : ℝ))) ^ 2) :=
          (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun _ => hsumm_m, Summable.of_finite⟩
        rw [h1.tsum_prod' (fun _ => hsumm_m), tsum_bool]; ring
    _ ≤ 2 * (M : ℝ) * (2 * R) := mul_le_mul_of_nonneg_left htsum_m (by positivity)
    _ = 4 * (M : ℝ) * R := by ring

private lemma continuousAt_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    have heq : (fun u => ∏ i ∈ insert a t, f i u) = fun u => f a u * ∏ i ∈ t, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper for Theorem 2 (Part 1a): construct the sine-quotient `Ftilde` and its compactly
supported `L¹` preimage `H₁` on `[-D/2, D/2]` with exact zero/core/exterior bounds. -/
private lemma exists_ftilde_and_H1
    {Λ' : Set ℝ} {M : ℕ}
    (hM' : ∀ x : ℝ, (Λ' ∩ Ico x (x + 1)).Finite ∧ (Λ' ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε D η₀ : ℝ} (hPos : 0 < α) (hε : 0 < ε) (hD_eq : D = α + 2 * ε)
    (hη₀_pos : 0 < η₀) (hη₀_D : η₀ ≤ 1 / (4 * D))
    {C₁ : ℕ} (hC₁_ge6 : 6 ≤ C₁) {L : ℕ} (hL_eps : 1 / ε ≤ (L : ℝ)) (hL_D : 1 / D ≤ (L : ℝ))
    (hBlock' : ∀ s : ℝ, -((C₁ : ℝ) * (L : ℝ)) ≤ s → s + (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) →
      ((Λ' ∩ Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ)) :
    let κ₀ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
    let κ₁ := min 1 (D / (2 * (M : ℝ) + 1))
    let A₁ := 2 * (α + ε) * Real.log (1 / κ₁)
    let A₂ := 2 * D * Real.log 4
    ∃ (S : Finset ℝ) (Ftilde : ℝ → ℝ) (H₁ : ℝ → ℂ),
      (S : Set ℝ) = (Λ' ∩ Ico (-((C₁ : ℝ) * (L : ℝ))) ((C₁ : ℝ) * (L : ℝ))) \ Icc (-η₀) η₀ ∧
      (∀ z ∈ S, Ftilde z = 0) ∧
      (∀ x ∈ Icc (-η₀) η₀, 0 < Ftilde x) ∧
      κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤ Ftilde 0 ∧
      (∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| →
        |Ftilde x| ≤ 4 * Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1))) ∧
      Integrable H₁ volume ∧
      (∀ ξ : ℝ, D / 2 < |ξ| → H₁ ξ = 0) ∧
      (∀ x : ℝ, 𝓕 H₁ x = (Ftilde x : ℂ)) := by
  classical
  have hD : 0 < D := by linarith
  obtain ⟨S, k, hS_coe, hk_ne, hk_inj, _, hpos_core, hF0_lb, hF_ub_dense⟩ :=
    exists_block_matching_and_bounds hM' hPos hε hD_eq hη₀_pos hη₀_D hC₁_ge6 hL_eps hL_D hBlock'
  let q : ℝ → ℝ := fun z => (k z : ℝ) / D
  have hq_inj : Set.InjOn q (S : Set ℝ) := fun y₁ hy₁ y₂ hy₂ hEq =>
    hk_inj hy₁ hy₂ (by exact_mod_cast (div_left_inj' hD.ne').mp hEq)
  obtain ⟨cw, hcw⟩ := exists_partial_fraction_prod S hq_inj
  let Ftilde : ℝ → ℝ := fun x =>
    Real.sinc (Real.pi * D * x) +
      ∑ z ∈ S, cw z * (D / (k z : ℝ)) *
        (((-1 : ℝ) ^ (k z).natAbs) * Real.sinc (Real.pi * D * (x - q z)) - Real.sinc (Real.pi * D * x))
  have hFt_cont : Continuous Ftilde := by
    refine (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).add ?_
    refine continuous_finsetSum S fun z _ => continuous_const.mul ?_
    exact (continuous_const.mul (Real.continuous_sinc.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).sub
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hFt_prod : ∀ x : ℝ, (∀ z ∈ S, x ≠ q z) →
      Ftilde x = Real.sinc (Real.pi * D * x) * ∏ z ∈ S, (x - z) / (x - q z) := by
    intro x hx
    rw [hcw x hx, mul_add, mul_one, Finset.mul_sum]
    dsimp only [Ftilde]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hdiv := sinc_div_sub_lattice hD (hk_ne z hz) (hx z hz)
    calc cw z * (D / (k z : ℝ)) *
          (((-1 : ℝ) ^ (k z).natAbs) * Real.sinc (Real.pi * D * (x - q z)) - Real.sinc (Real.pi * D * x))
        = cw z * ((D / (k z : ℝ)) *
            (((-1 : ℝ) ^ (k z).natAbs) * Real.sinc (Real.pi * D * (x - q z)) - Real.sinc (Real.pi * D * x))) := by ring
      _ = cw z * (Real.sinc (Real.pi * D * x) / (x - q z)) := by rw [← hdiv]
      _ = Real.sinc (Real.pi * D * x) * (cw z / (x - q z)) := by ring
  have hAvoid_seq : ∀ x₀ : ℝ, ∃ u : ℕ → ℝ, Tendsto u atTop (nhds x₀) ∧
      (∀ n : ℕ, ∀ z ∈ S, u n ≠ q z) ∧ (∀ n : ℕ, |x₀| ≤ |u n|) := by
    intro x₀
    let dir : ℝ := if 0 ≤ x₀ then 1 else -1
    have hdir_ne : dir ≠ 0 := by dsimp [dir]; split_ifs <;> norm_num
    set bad : Finset ℝ := S.image (fun z => (q z - x₀) / dir)
    have hex_n : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧ t ∉ bad := by
      intro n
      have hinf : (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).Infinite :=
        Set.Ioo_infinite (by positivity)
      obtain ⟨t, ht_Ioo, ht_not⟩ := (hinf.sdiff bad.finite_toSet).nonempty
      exact ⟨t, ht_Ioo.1, ht_Ioo.2, fun h => ht_not (Finset.mem_coe.mpr h)⟩
    choose t ht_pos ht_lt ht_not using hex_n
    refine ⟨fun n => x₀ + t n * dir, ?_, ?_, ?_⟩
    · have ht_lim : Tendsto t atTop (nhds 0) :=
        squeeze_zero (fun n => (ht_pos n).le) (fun n => (ht_lt n).le)
          (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      simpa using tendsto_const_nhds.add (ht_lim.mul tendsto_const_nhds)
    · intro n z hz heq
      apply ht_not n
      rw [Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      field_simp [hdir_ne]; linarith
    · intro n
      dsimp [dir]
      split_ifs with hx0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith [ht_pos n])]; linarith [ht_pos n]
      · push Not at hx0
        rw [abs_of_neg hx0, abs_of_neg (by linarith [ht_pos n])]; linarith [ht_pos n]
  have hFt_zero_S : ∀ z ∈ S, Ftilde z = 0 := by
    intro z hz
    obtain ⟨u, hu_lim, hu_avoid, _⟩ := hAvoid_seq z
    have hlim1 : Tendsto (fun n => Ftilde (u n)) atTop (nhds (Ftilde z)) :=
      hFt_cont.continuousAt.tendsto.comp hu_lim
    have hfactor : ∀ n : ℕ, Ftilde (u n) =
        (u n - z) * (Real.sinc (Real.pi * D * u n) / (u n - q z) *
          ∏ w ∈ S.erase z, (u n - w) / (u n - q w)) := by
      intro n
      rw [hFt_prod (u n) (hu_avoid n), ← Finset.mul_prod_erase S _ hz]
      ring
    by_cases hz_q : ∀ w ∈ S, z ≠ q w
    · have hcont_r : ContinuousAt (fun x => Real.sinc (Real.pi * D * x) / (x - q z) *
          ∏ w ∈ S.erase z, (x - w) / (x - q w)) z := by
        refine ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousAt.div
          (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr (hz_q z hz))).mul ?_
        refine continuousAt_finset_prod_real (S.erase z) fun w hw => ?_
        exact (continuous_id.sub continuous_const).continuousAt.div
          (continuous_id.sub continuous_const).continuousAt
          (sub_ne_zero.mpr (hz_q w (Finset.mem_of_mem_erase hw)))
      have hlim0 : Tendsto (fun n => Ftilde (u n)) atTop (nhds 0) := by
        simp_rw [hfactor]
        have hlim_all := (hu_lim.sub (tendsto_const_nhds (x := z))).mul (hcont_r.tendsto.comp hu_lim)
        rw [sub_self, zero_mul] at hlim_all
        exact hlim_all
      exact tendsto_nhds_unique hlim1 hlim0
    · push Not at hz_q
      obtain ⟨w₀, hw₀S, hzw₀⟩ := hz_q
      have hw₀_uniq : ∀ w ∈ S.erase w₀, z ≠ q w := fun w hw hEq =>
        (Finset.ne_of_mem_erase hw) (hq_inj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hw))
          (Finset.mem_coe.mpr hw₀S) (hEq.symm.trans hzw₀))
      have hfactor2 : ∀ n : ℕ, Ftilde (u n) =
          ((D / (k w₀ : ℝ)) * (((-1 : ℝ) ^ (k w₀).natAbs) * Real.sinc (Real.pi * D * (u n - q w₀)) -
            Real.sinc (Real.pi * D * u n))) *
          ((u n - w₀) * ∏ w ∈ S.erase w₀, (u n - w) / (u n - q w)) := by
        intro n
        rw [hFt_prod (u n) (hu_avoid n), ← Finset.mul_prod_erase S _ hw₀S,
          ← mul_assoc, mul_div_left_comm, sinc_div_sub_lattice hD (hk_ne w₀ hw₀S) (hu_avoid n w₀ hw₀S)]
        ring
      have hcont_front : ContinuousAt (fun x =>
          ((D / (k w₀ : ℝ)) * (((-1 : ℝ) ^ (k w₀).natAbs) * Real.sinc (Real.pi * D * (x - q w₀)) -
            Real.sinc (Real.pi * D * x)))) z :=
        (continuous_const.mul ((continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).sub
          (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))).continuousAt
      have hcont_prod : ContinuousAt (fun x => (x - w₀) * ∏ w ∈ S.erase w₀, (x - w) / (x - q w)) z := by
        refine (continuous_id.sub continuous_const).continuousAt.mul ?_
        refine continuousAt_finset_prod_real (S.erase w₀) fun w hw => ?_
        exact (continuous_id.sub continuous_const).continuousAt.div
          (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr (hw₀_uniq w hw))
      have hprod_zero : (z - w₀) * ∏ w ∈ S.erase w₀, (z - w) / (z - q w) = 0 := by
        by_cases hzw : z = w₀
        · rw [hzw, sub_self, zero_mul]
        · have hz_er : z ∈ S.erase w₀ := Finset.mem_erase.mpr ⟨hzw, hz⟩
          rw [← Finset.mul_prod_erase _ _ hz_er, sub_self, zero_div, zero_mul, mul_zero]
      have hlim0 : Tendsto (fun n => Ftilde (u n)) atTop (nhds 0) := by
        simp_rw [hfactor2]
        have hlim_all := (hcont_front.tendsto.comp hu_lim).mul (hcont_prod.tendsto.comp hu_lim)
        rw [hprod_zero, mul_zero] at hlim_all
        exact hlim_all
      exact tendsto_nhds_unique hlim1 hlim0
  have hFt_pos_core : ∀ x ∈ Icc (-η₀) η₀, 0 < Ftilde x := by
    intro x hx
    have havoid : ∀ z ∈ S, x ≠ q z := by
      intro z hz hEq
      have hk1 : (1 : ℝ) ≤ |(k z : ℝ)| := by exact_mod_cast Int.one_le_abs (hk_ne z hz)
      have hq_ge : 1 / D ≤ |q z| := by
        dsimp [q]; rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right hk1 hD.le
      have hx_le : |x| ≤ η₀ := abs_le.mpr hx
      have hη_lt : η₀ < 1 / D := by
        have : 1 / (4 * D) < 1 / D := by rw [div_lt_div_iff₀ (by positivity) hD]; linarith
        linarith
      rw [hEq] at hx_le; linarith
    rw [hFt_prod x havoid]
    have hsinc_pos : 0 < Real.sinc (Real.pi * D * x) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.sinc_zero]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hD.ne') hx0)]
        have habs_lt : |Real.pi * D * x| < Real.pi := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD]
          have h1 : D * |x| ≤ 1 / 4 := by
            have hle := mul_le_mul_of_nonneg_left ((abs_le.mpr hx).trans hη₀_D) hD.le
            have heq : D * (1 / (4 * D)) = 1 / 4 := by field_simp [hD.ne']
            linarith
          nlinarith [Real.pi_pos]
        rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
        · have harg_neg : Real.pi * D * x < 0 := mul_neg_of_pos_of_neg (mul_pos Real.pi_pos hD) hxneg
          have harg_gt : -Real.pi < Real.pi * D * x := by linarith [(abs_lt.mp habs_lt).1]
          have hsin_neg : Real.sin (Real.pi * D * x) < 0 := by
            have h1 : 0 < Real.sin (-(Real.pi * D * x)) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            rw [Real.sin_neg] at h1; linarith
          exact div_pos_of_neg_of_neg hsin_neg harg_neg
        · have harg_pos : 0 < Real.pi * D * x := by positivity
          have harg_lt : Real.pi * D * x < Real.pi := (abs_lt.mp habs_lt).2
          exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt) harg_pos
    exact mul_pos hsinc_pos (Finset.prod_pos fun z hz => hpos_core z hz x hx)
  have hFt_0_lb : (min 1 (η₀ * D / (2 * (M : ℝ) + 1))) ^ (4 * M) *
      Real.exp (-(2 * (α + ε) * Real.log (1 / min 1 (D / (2 * (M : ℝ) + 1)))) * (L : ℝ) -
        2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤ Ftilde 0 := by
    have havoid0 : ∀ z ∈ S, (0 : ℝ) ≠ q z := fun z hz hEq => by
      have : (k z : ℝ) / D = 0 := hEq.symm
      exact hk_ne z hz (by exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hD.ne')
    rw [hFt_prod 0 havoid0, mul_zero, Real.sinc_zero, one_mul]
    exact hF0_lb
  have hFt_ub : ∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| →
      |Ftilde x| ≤ 4 * Real.exp ((2 * D * Real.log 4) * (L : ℝ) +
        2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) := by
    intro x hx
    obtain ⟨u, hu_lim, hu_avoid, hu_abs⟩ := hAvoid_seq x
    have hlim : Tendsto (fun n => |Ftilde (u n)|) atTop (nhds |Ftilde x|) :=
      (hFt_cont.continuousAt.tendsto.comp hu_lim).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    rw [hFt_prod (u n) (hu_avoid n)]
    exact hF_ub_dense (u n) (hx.trans (hu_abs n)) (hu_avoid n)
  let modBox : ℝ → ℝ → ℂ := fun t ξ =>
    ((1 / D : ℝ) : ℂ) * (Icc (-(D / 2)) (D / 2)).indicator
      (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ))) ξ
  have hmodBox_int : ∀ t : ℝ, Integrable (modBox t) volume := fun t => by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_compact isCompact_Icc
  let H₁ : ℝ → ℂ := fun ξ =>
    modBox 0 ξ + ∑ z ∈ S, ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
      (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ)
  have hH₁_int : Integrable H₁ volume := by
    refine (hmodBox_int 0).add (integrable_finsetSum S fun z _ => ?_)
    exact (((hmodBox_int (q z)).const_mul _).sub (hmodBox_int 0)).const_mul _
  have hH₁_out : ∀ ξ : ℝ, D / 2 < |ξ| → H₁ ξ = 0 := by
    intro ξ hξ
    have hnot : ξ ∉ Icc (-(D / 2)) (D / 2) := fun h => by linarith [abs_le.mpr h]
    have hmb0 : ∀ t : ℝ, modBox t ξ = 0 := fun t => by simp [modBox, Set.indicator_of_notMem hnot]
    simp [H₁, hmb0]
  have hH₁_F : ∀ x : ℝ, 𝓕 H₁ x = (Ftilde x : ℂ) := by
    intro x
    have hmbF : ∀ t : ℝ, 𝓕 (modBox t) x = (Real.sinc (Real.pi * D * (x - t)) : ℂ) := fun t =>
      fourier_modulated_boxcar hD t x
    have hneg_F : 𝓕 (-modBox 0) x = -𝓕 (modBox 0) x := by
      rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_neg]
      congr 1; ext ξ; simp only [Pi.neg_apply]; ring
    have hsum_F : ∀ T : Finset ℝ,
        𝓕 (fun ξ => ∑ z ∈ T, ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
            (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ)) x =
        ∑ z ∈ T, ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
          (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * 𝓕 (modBox (q z)) x) - 𝓕 (modBox 0) x) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [fourier_eq_integral_cexp]
      | @insert z s hz ih =>
        have hstep_int : Integrable (fun ξ => ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
            (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ)) volume :=
          (((hmodBox_int (q z)).const_mul _).sub (hmodBox_int 0)).const_mul _
        have hs_int : Integrable (fun ξ => ∑ w ∈ s, ((cw w * (D / (k w : ℝ)) : ℝ) : ℂ) *
            (((((-1 : ℝ) ^ (k w).natAbs : ℝ) : ℂ) * modBox (q w) ξ) - modBox 0 ξ)) volume :=
          integrable_finsetSum s fun w _ => (((hmodBox_int (q w)).const_mul _).sub (hmodBox_int 0)).const_mul _
        have hfun : (fun ξ => ∑ w ∈ insert z s, ((cw w * (D / (k w : ℝ)) : ℝ) : ℂ) *
            (((((-1 : ℝ) ^ (k w).natAbs : ℝ) : ℂ) * modBox (q w) ξ) - modBox 0 ξ)) =
            fun ξ => ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
              (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ) +
              ∑ w ∈ s, ((cw w * (D / (k w : ℝ)) : ℝ) : ℂ) *
                (((((-1 : ℝ) ^ (k w).natAbs : ℝ) : ℂ) * modBox (q w) ξ) - modBox 0 ξ) := by
          ext ξ; exact Finset.sum_insert hz
        rw [hfun, fourier_add_apply hstep_int hs_int, ih, Finset.sum_insert hz]
        congr 1
        rw [fourier_const_mul_apply]
        congr 1
        have hsub_eq : (fun ξ => ((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ) =
            fun ξ => ((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) + (-modBox 0) ξ := by
          ext ξ; simp only [Pi.neg_apply]; ring
        rw [hsub_eq, fourier_add_apply ((hmodBox_int (q z)).const_mul _) (hmodBox_int 0).neg,
          fourier_const_mul_apply, hneg_F]
        ring
    have hS_int : Integrable (fun ξ => ∑ z ∈ S, ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
        (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ)) volume :=
      integrable_finsetSum S fun z _ => (((hmodBox_int (q z)).const_mul _).sub (hmodBox_int 0)).const_mul _
    change 𝓕 (fun ξ => modBox 0 ξ + ∑ z ∈ S, ((cw z * (D / (k z : ℝ)) : ℝ) : ℂ) *
      (((((-1 : ℝ) ^ (k z).natAbs : ℝ) : ℂ) * modBox (q z) ξ) - modBox 0 ξ)) x = _
    rw [fourier_add_apply (hmodBox_int 0) hS_int, hsum_F S]
    simp_rw [hmbF]
    dsimp [Ftilde]; push_cast; simp only [sub_zero]
  exact ⟨S, Ftilde, H₁, hS_coe, hFt_zero_S, hFt_pos_core, hFt_0_lb, hFt_ub, hH₁_int, hH₁_out, hH₁_F⟩

/-- Helper for Theorem 2 (Part 1a): smooth compactly supported bump convolution `H₃ = ρ * ρ`
on `(-ε, ε)` whose Fourier transform `χ = |𝓕 ρ|²` satisfies `0 ≤ χ ≤ 1` and `χ 0 = 1`. -/
private lemma exists_smooth_bump_H3 {ε : ℝ} (hε : 0 < ε) :
    ∃ (H₃S : 𝓢(ℝ, ℂ)) (χ : ℝ → ℝ),
      HasCompactSupport (H₃S : ℝ → ℂ) ∧
      tsupport (H₃S : ℝ → ℂ) ⊆ Ioo (-ε) ε ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      χ 0 = 1 ∧
      (∀ x : ℝ, 𝓕 (H₃S : ℝ → ℂ) x = (χ x : ℂ)) := by
  obtain ⟨ρ, hρ_diff, hρ_supp, hρ_tsupp, hρ_nn, hρ_even, hρ_int⟩ :=
    exists_smooth_even_bump (show 0 < ε / 3 by linarith)
  let ρC : ℝ → ℂ := fun ξ => (ρ ξ : ℂ)
  have hρC_diff : ContDiff ℝ (⊤ : ℕ∞) ρC := Complex.ofRealCLM.contDiff.comp hρ_diff
  have hρC_supp : HasCompactSupport ρC := hρ_supp.comp_left Complex.ofReal_zero
  let ρS : 𝓢(ℝ, ℂ) := hρC_supp.toSchwartzMap hρC_diff
  let H₃S : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ρS ρS
  have hH₃_apply : ∀ ξ : ℝ, H₃S ξ = ∫ t : ℝ, ρC t * ρC (ξ - t) := fun ξ => by
    rw [SchwartzMap.convolution_apply]; rfl
  have hρ_out : ∀ t : ℝ, ε / 3 ≤ |t| → ρ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => by linarith [abs_lt.mpr (hρ_tsupp h)])
  have hH₃_out : ∀ ξ : ℝ, 2 * ε / 3 ≤ |ξ| → H₃S ξ = 0 := fun ξ hξ => by
    rw [hH₃_apply ξ]
    have hpt : ∀ t : ℝ, ρC t * ρC (ξ - t) = 0 := fun t => by
      by_cases ht : ε / 3 ≤ |t|
      · simp [ρC, hρ_out t ht]
      · push Not at ht
        have : ε / 3 ≤ |ξ - t| := by
          have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
          linarith
        simp [ρC, hρ_out (ξ - t) this]
    simp [hpt]
  have hH₃_tsupp : tsupport (H₃S : ℝ → ℂ) ⊆ Ioo (-ε) ε :=
    (closure_minimal (fun ξ hξ => by
      by_contra hnot
      have hge : 2 * ε / 3 ≤ |ξ| := by by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
      exact hξ (hH₃_out ξ hge)) isClosed_Icc).trans (fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hH₃_supp : HasCompactSupport (H₃S : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans (closure_minimal (fun ξ hξ => by
        by_contra hnot
        have hge : 2 * ε / 3 ≤ |ξ| := by by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
        exact hξ (hH₃_out ξ hge)) isClosed_Icc))
  let χ : ℝ → ℝ := fun x => ‖𝓕 (ρS : ℝ → ℂ) x‖ ^ 2
  have hχ_range : ∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : ‖𝓕 (ρS : ℝ → ℂ) x‖ ≤ 1 := by
      calc ‖𝓕 (ρS : ℝ → ℂ) x‖ ≤ ∫ ξ : ℝ, ‖ρS ξ‖ := norm_fourierIntegral_le_integral_norm x
        _ = ∫ ξ : ℝ, ρ ξ := by
            congr 1; ext ξ; change ‖(ρ ξ : ℂ)‖ = ρ ξ
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ_nn ξ)]
        _ = 1 := hρ_int
    nlinarith [norm_nonneg (𝓕 (ρS : ℝ → ℂ) x)]
  have hχ_0 : χ 0 = 1 := by
    dsimp [χ]
    rw [fourier_eq_integral_cexp]
    have heq : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) * ρS ξ) =
        fun ξ : ℝ => Complex.ofRealCLM (ρ ξ) := by ext ξ; simp [ρS, ρC, Complex.ofRealCLM_apply]
    rw [heq, Complex.ofRealCLM.integral_comp_comm (hρ_diff.continuous.integrable_of_hasCompactSupport hρ_supp),
      Complex.ofRealCLM_apply, hρ_int]
    norm_num
  have hH₃_F : ∀ x : ℝ, 𝓕 (H₃S : ℝ → ℂ) x = (χ x : ℂ) := fun x => by
    have hconv_eq : (H₃S : ℝ → ℂ) = MeasureTheory.convolution (ρS : ℝ → ℂ) (ρS : ℝ → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext ξ; exact hH₃_apply ξ
    rw [hconv_eq, Real.fourier_mul_convolution_eq ρS.integrable ρS.integrable x]
    have hconj : starRingEnd ℂ (𝓕 (ρS : ℝ → ℂ) x) = 𝓕 (ρS : ℝ → ℂ) x := by
      rw [fourier_eq_integral_cexp, ← integral_conj]
      have h1 : (fun ξ : ℝ => starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ρS ξ)) =
          fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) * ρS (-ξ) := by
        ext ξ
        have hev : ρS (-ξ) = (ρ ξ : ℂ) := by show ρC (-ξ) = (ρ ξ : ℂ); simp [ρC, hρ_even ξ]
        have hval : ρS ξ = (ρ ξ : ℂ) := rfl
        rw [hev, hval, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      calc _ = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) * ρS (-ξ) := by rw [h1]
        _ = ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ρS ξ := by
            simpa using Measure.integral_comp_mul_left
              (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * ρS ξ) (-1)
    have hre : 𝓕 (ρS : ℝ → ℂ) x = ((𝓕 (ρS : ℝ → ℂ) x).re : ℂ) :=
      Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
    dsimp [χ]
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; ring
  exact ⟨H₃S, χ, hH₃_supp, hH₃_tsupp, hχ_range, hχ_0, hH₃_F⟩

/-- Helper for Theorem 2 (Part 1a): exterior sum bound `∑_{z ∈ Ext} |(𝓕 φ z).re| ≤ Ftilde 0 / 2`. -/
private lemma thm_2_part1a_ext_bound
    {Λ' : Set ℝ} {M : ℕ}
    (hM' : ∀ x : ℝ, (Λ' ∩ Ico x (x + 1)).Finite ∧ (Λ' ∩ Ico x (x + 1)).ncard ≤ M)
    {α ε c κ₀ A₁ A₂ slope : ℝ} (hκ₀_pos : 0 < κ₀)
    {C₁ L : ℕ} (hC₁_ge6 : 6 ≤ C₁) (hL_ge1 : 1 ≤ L)
    (hBracket : A₁ + A₂ + 2 * (α + ε) * Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) - slope * (C₁ : ℝ) ≤ -1)
    (hL_big : 4 * (16 * (M : ℝ) * (C₁ : ℝ) * Real.exp 2 / κ₀ ^ (4 * M)) ≤ (L : ℝ))
    {Ftilde ψ χ : ℝ → ℝ} {φ : ℝ → ℂ}
    (hφ_F : ∀ x : ℝ, 𝓕 φ x =
      Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) * (Ftilde x : ℂ) * (ψ x : ℂ) * (χ x : ℂ))
    (hFt_0_lb : κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤ Ftilde 0)
    (hFt_ub : ∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| →
      |Ftilde x| ≤ 4 * Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)))
    (hψ_nn : ∀ x : ℝ, 0 ≤ ψ x)
    (hψ_decay : ∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| →
      ψ x ≤ Real.exp (2 - slope * (C₁ : ℝ) * (L : ℝ)) * ((C₁ : ℝ) * (L : ℝ) / |x|) ^ 2)
    (hχ_range : ∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) :
    let Ext : Set Λ' := {z : Λ' | (C₁ : ℝ) * (L : ℝ) ≤ |(z : ℝ)|}
    (∑' z : Λ', Ext.indicator (fun w : Λ' => |(𝓕 φ (w : ℝ)).re|) z) ≤ Ftilde 0 / 2 := by
  intro Ext
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (show 0 < C₁ by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hC₁L_ge1 : 1 ≤ (C₁ : ℝ) * (L : ℝ) := by
    have h1 : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁_ge6
    have h2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    nlinarith
  obtain ⟨hExt_summ, hExt_tsum⟩ := exterior_ratio_sq_tsum_le hM' hC₁L_ge1
  set target : ℝ := slope * (C₁ : ℝ) * (L : ℝ)
  set L_pref : ℝ := 16 * (M : ℝ) * (C₁ : ℝ) * Real.exp 2 / κ₀ ^ (4 * M)
  set B_ext : ℝ := 4 * Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) *
    Real.exp (2 - target)
  have hExt_pt : ∀ z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|},
      |(𝓕 φ (z.1 : ℝ)).re| ≤ B_ext * ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2 := by
    intro z
    calc |(𝓕 φ (z.1 : ℝ)).re| ≤ ‖𝓕 φ (z.1 : ℝ)‖ := Complex.abs_re_le_norm _
      _ = |Ftilde (z.1 : ℝ)| * |ψ (z.1 : ℝ)| * |χ (z.1 : ℝ)| := by
          rw [hφ_F (z.1 : ℝ), norm_mul, norm_mul, norm_mul]
          have harg : -2 * Real.pi * Complex.I * (c : ℂ) * ((z.1 : ℝ) : ℂ) =
              ((-2 * Real.pi * c * (z.1 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 4 * Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) *
          (Real.exp (2 - target) * ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2) * 1 := by
          have h1 := hFt_ub (z.1 : ℝ) z.2
          have h2 : |ψ (z.1 : ℝ)| ≤ Real.exp (2 - target) * ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2 := by
            rw [abs_of_nonneg (hψ_nn _)]; exact hψ_decay (z.1 : ℝ) z.2
          have h3 : |χ (z.1 : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (hχ_range _).1]; exact (hχ_range _).2
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
      _ = B_ext * ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2 := by dsimp [B_ext]; ring
  have hExt_sub_eq : (∑' z : Λ', Ext.indicator (fun w : Λ' => |(𝓕 φ (w : ℝ)).re|) z) =
      ∑' z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|}, |(𝓕 φ (z.1 : ℝ)).re| :=
    (tsum_subtype Ext (fun w : Λ' => |(𝓕 φ (w : ℝ)).re|)).symm
  rw [hExt_sub_eq]
  have hsum_abs_sub : Summable (fun z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|} => |(𝓕 φ (z.1 : ℝ)).re|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hExt_pt (hExt_summ.mul_left B_ext)
  have hstep1 : (∑' z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|}, |(𝓕 φ (z.1 : ℝ)).re|) ≤
      B_ext * (4 * (M : ℝ) * ((C₁ : ℝ) * (L : ℝ))) := by
    calc _ ≤ ∑' z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|}, B_ext * ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2 :=
          hsum_abs_sub.tsum_le_tsum hExt_pt (hExt_summ.mul_left B_ext)
      _ = B_ext * ∑' z : {w : Λ' // (C₁ : ℝ) * (L : ℝ) ≤ |(w : ℝ)|}, ((C₁ : ℝ) * (L : ℝ) / |(z.1 : ℝ)|) ^ 2 :=
          tsum_mul_left
      _ ≤ B_ext * (4 * (M : ℝ) * ((C₁ : ℝ) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hExt_tsum (by dsimp [B_ext]; positivity)
  have hratio_le : B_ext * (4 * (M : ℝ) * ((C₁ : ℝ) * (L : ℝ))) ≤
      (κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ))) / 2 := by
    have hExp_comb : Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) *
        Real.exp (2 - target) /
        Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ)) ≤
        Real.exp 2 * Real.exp (-(L : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlog_mul : Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) =
          Real.log (C₁ : ℝ) + Real.log (2 * (C₁ : ℝ) + 1) :=
        Real.log_mul hC₁_pos.ne' (by positivity)
      have hmul_L := mul_le_mul_of_nonneg_right hBracket hL_pos.le
      rw [hlog_mul] at hmul_L
      dsimp [target]
      linarith only [hmul_L]
    have hL_exp_le : (L : ℝ) * Real.exp (-(L : ℝ)) ≤ 2 / (L : ℝ) := by
      have hpow2 : (L : ℝ) ^ 2 / 2 ≤ Real.exp (L : ℝ) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (L : ℝ) hL_pos.le 2
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hL_pos]
      nlinarith only [hpow2]
    have hprod_half : L_pref * ((L : ℝ) * Real.exp (-(L : ℝ))) ≤ 1 / 2 := by
      have hL_pref_nn : 0 ≤ L_pref := by dsimp [L_pref]; positivity
      calc L_pref * ((L : ℝ) * Real.exp (-(L : ℝ)))
          ≤ L_pref * (2 / (L : ℝ)) := mul_le_mul_of_nonneg_left hL_exp_le hL_pref_nn
        _ = 2 * L_pref / (L : ℝ) := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hL_big]
    set denom := κ₀ ^ (4 * M) * Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ))
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    rw [show denom / 2 = (1 / 2) * denom by ring, ← div_le_iff₀ hdenom_pos]
    have hdiv_eq : B_ext * (4 * (M : ℝ) * ((C₁ : ℝ) * (L : ℝ))) / denom =
        (16 * (M : ℝ) * (C₁ : ℝ) * (L : ℝ) / κ₀ ^ (4 * M)) *
          (Real.exp (A₂ * (L : ℝ) + 2 * (α + ε) * (L : ℝ) * Real.log (2 * (C₁ : ℝ) + 1)) *
            Real.exp (2 - target) /
            Real.exp (-A₁ * (L : ℝ) - 2 * (α + ε) * (L : ℝ) * Real.log (C₁ : ℝ))) := by
      dsimp [B_ext, denom]; ring
    rw [hdiv_eq]
    calc _ ≤ (16 * (M : ℝ) * (C₁ : ℝ) * (L : ℝ) / κ₀ ^ (4 * M)) * (Real.exp 2 * Real.exp (-(L : ℝ))) :=
          mul_le_mul_of_nonneg_left hExp_comb (by positivity)
      _ = L_pref * ((L : ℝ) * Real.exp (-(L : ℝ))) := by dsimp [L_pref]; ring
      _ ≤ 1 / 2 := hprod_half
  exact hstep1.trans (hratio_le.trans (div_le_div_of_nonneg_right hFt_0_lb (by norm_num)))

/-- **Theorem 2 (Part 1a — Unconditional Sharp Bound for Relatively Dense Sets):**
If `Λ ⊂ ℝ` is nonempty of bounded density with `0 < D⁻(Λ)` and `δ̂_Λ = 0` on `(a, b)`,
then `b - a ≤ D⁻(Λ)`. -/
theorem thm_2_part1a_bound
    (Λ : Set ℝ) (_hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (a b : ℝ) (_hab : a < b) (hV : FourierVanishesOn1D Λ (Set.Ioo a b))
    (hPos : 0 < lowerBeurlingDensity1D Λ) :
    b - a ≤ lowerBeurlingDensity1D Λ := by
  classical
  by_contra hcontra
  push Not at hcontra
  set α := lowerBeurlingDensity1D Λ
  rcases hBD with ⟨M, hM⟩
  set ε : ℝ := (b - a - α) / 10
  have hε : 0 < ε := by dsimp [ε]; linarith
  set D : ℝ := α + 2 * ε
  have hD : 0 < D := by dsimp [D]; linarith
  set c : ℝ := (a + b) / 2
  set η₀ : ℝ := min (1 / (8 * (|c| + 1))) (1 / (4 * D))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_c : η₀ ≤ 1 / (8 * (|c| + 1)) := min_le_left _ _
  have hη₀_D : η₀ ≤ 1 / (4 * D) := min_le_right _ _
  -- Fixed constants independent of C₁ and L
  set κ₀ : ℝ := min 1 (η₀ * D / (2 * (M : ℝ) + 1))
  set κ₁ : ℝ := min 1 (D / (2 * (M : ℝ) + 1))
  have hκ₀_pos : 0 < κ₀ := lt_min zero_lt_one (by positivity)
  have hκ₁_pos : 0 < κ₁ := lt_min zero_lt_one (by positivity)
  set A₁ : ℝ := 2 * (α + ε) * Real.log (1 / κ₁)
  set A₂ : ℝ := 2 * D * Real.log 4
  -- Step 1: Choose C₁ ≥ 6 large enough that A₁ + A₂ + 2(α+ε) log(C₁(2C₁+1)) - (πε/e) C₁ ≤ -1
  set slope : ℝ := Real.pi * ε / Real.exp 1
  have hslope_pos : 0 < slope := by dsimp [slope]; positivity
  have hC₁_exists : ∃ C₁ : ℕ, 6 ≤ C₁ ∧
      A₁ + A₂ + 2 * (α + ε) * Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) - slope * (C₁ : ℝ) ≤ -1 := by
    set s₀ : ℝ := max 1 (8 * (α + ε) / slope)
    have hs₀_pos : 0 < s₀ := by positivity
    have hs₀_slope : 4 * (α + ε) / s₀ ≤ slope / 2 := by
      have h1 : 8 * (α + ε) / slope ≤ s₀ := le_max_right _ _
      have h2 : 8 * (α + ε) ≤ slope * s₀ := by
        have := (div_le_iff₀ hslope_pos).mp h1; linarith
      rw [div_le_div_iff₀ hs₀_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    set Const : ℝ := A₁ + A₂ + 2 * (α + ε) * (Real.log 3 + 2 * Real.log s₀) + 1
    set C₁ : ℕ := max 6 (Nat.ceil (max 0 Const / (slope / 2)))
    refine ⟨C₁, le_max_left _ _, ?_⟩
    have hC₁_ge6 : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast le_max_left 6 _
    have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by linarith
    have hC₁_big : max 0 Const / (slope / 2) ≤ (C₁ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hC₁_lin : Const ≤ (slope / 2) * (C₁ : ℝ) := by
      have h1 : max 0 Const ≤ (C₁ : ℝ) * (slope / 2) := (div_le_iff₀ (by linarith)).mp hC₁_big
      linarith [le_max_right 0 Const]
    have hlog_bd : Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) ≤ Real.log 3 + 2 * Real.log s₀ + 2 * ((C₁ : ℝ) / s₀) := by
      have hprod_le : (C₁ : ℝ) * (2 * (C₁ : ℝ) + 1) ≤ 3 * (C₁ : ℝ) ^ 2 := by nlinarith
      have hlog1 : Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) ≤ Real.log (3 * (C₁ : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hprod_le
      have hlog2 : Real.log (3 * (C₁ : ℝ) ^ 2) = Real.log 3 + 2 * Real.log (C₁ : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hC₁_pos.ne'), Real.log_pow]; push_cast; ring
      have hlog3 : Real.log (C₁ : ℝ) ≤ Real.log s₀ + (C₁ : ℝ) / s₀ := by
        have hsub := Real.log_le_sub_one_of_pos (div_pos hC₁_pos hs₀_pos)
        rw [Real.log_div hC₁_pos.ne' hs₀_pos.ne'] at hsub
        linarith
      linarith
    have hmul_log : 2 * (α + ε) * Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) ≤
        2 * (α + ε) * (Real.log 3 + 2 * Real.log s₀) + (slope / 2) * (C₁ : ℝ) := by
      have h1 : 2 * (α + ε) * Real.log ((C₁ : ℝ) * (2 * (C₁ : ℝ) + 1)) ≤
          2 * (α + ε) * (Real.log 3 + 2 * Real.log s₀ + 2 * ((C₁ : ℝ) / s₀)) :=
        mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      have h2 : 2 * (α + ε) * (2 * ((C₁ : ℝ) / s₀)) = (4 * (α + ε) / s₀) * (C₁ : ℝ) := by ring
      have h3 : (4 * (α + ε) / s₀) * (C₁ : ℝ) ≤ (slope / 2) * (C₁ : ℝ) :=
        mul_le_mul_of_nonneg_right hs₀_slope hC₁_pos.le
      linarith
    dsimp [Const] at hC₁_lin
    linarith
  obtain ⟨C₁, hC₁_ge6, hBracket⟩ := hC₁_exists
  set C : ℕ := 2 * C₁ + 2
  have hC_ge10 : 10 ≤ C := by omega
  set L_pref : ℝ := 16 * (M : ℝ) * Real.exp 2 * (C₁ : ℝ) / κ₀ ^ (4 * M)
  set Lmin : ℕ := max 1 (Nat.ceil (4 * L_pref + 1))
  have hLmin : 1 ≤ Lmin := le_max_left _ _
  -- Step 2: Block extraction (Lemma 3.2) and translation so 0 ∈ Λ'
  obtain ⟨L, y, hL_ge_Lmin, hL_eps, hL_D, hGood⟩ :=
    lem_3_2_block_extraction_proof Λ ⟨M, hM⟩ hPos ε hε C hC_ge10 Lmin hLmin
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := hLmin.trans hL_ge_Lmin; exact_mod_cast (show 0 < L by omega)
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast (show 0 < C₁ by omega)
  -- Pick λ₀ ∈ Λ ∩ [y + (C₁ + 1/2) L, y + (C₁ + 3/2) L)
  have hMid_ne : (Λ ∩ Ico (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ)) (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ) + (L : ℝ))).Nonempty := by
    have h1 := (hGood (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ)) (by nlinarith)
      (by
        have hC_eq : (C : ℝ) = 2 * (C₁ : ℝ) + 2 := by dsimp [C]; push_cast; ring
        rw [hC_eq]; nlinarith)).1
    have hpos_card : 0 < (Λ ∩ Ico (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ)) (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ) + (L : ℝ))).ncard := by
      have : (0 : ℝ) < ((Λ ∩ Ico (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ)) (y + ((C₁ : ℝ) + 1 / 2) * (L : ℝ) + (L : ℝ))).ncard : ℝ) :=
        lt_of_lt_of_le (by positivity) h1
      exact_mod_cast this
    exact Set.nonempty_of_ncard_ne_zero hpos_card.ne'
  obtain ⟨lam₀, hlam₀Λ, hlam₀_lo, hlam₀_hi⟩ := hMid_ne
  let Λ' : Set ℝ := (fun z => z - lam₀) '' Λ
  have h0Λ' : (0 : ℝ) ∈ Λ' := ⟨lam₀, hlam₀Λ, sub_self lam₀⟩
  have hM' : ∀ x : ℝ, (Λ' ∩ Ico x (x + 1)).Finite ∧ (Λ' ∩ Ico x (x + 1)).ncard ≤ M := by
    intro x
    have heq : Λ' ∩ Ico x (x + 1) = (fun z => z - lam₀) '' (Λ ∩ Ico (x + lam₀) (x + lam₀ + 1)) := by
      ext z; constructor
      · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩; exact ⟨w, ⟨hw, by linarith, by linarith⟩, rfl⟩
      · rintro ⟨w, ⟨hw, h1, h2⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by linarith, by linarith⟩
    rw [heq]
    refine ⟨(hM (x + lam₀)).1.image _, ?_⟩
    rw [Set.ncard_image_of_injective _ sub_left_injective]
    exact (hM (x + lam₀)).2
  have hV' : FourierVanishesOn1D Λ' (Set.Ioo a b) := fourierVanishesOn1D_translate lam₀ hV
  have hBlock' : ∀ s : ℝ, -((C₁ : ℝ) * (L : ℝ)) ≤ s → s + (L : ℝ) ≤ (C₁ : ℝ) * (L : ℝ) →
      ((Λ' ∩ Ico s (s + (L : ℝ))).ncard : ℝ) ≤ (α + ε) * (L : ℝ) := by
    intro s hs1 hs2
    have heq : Λ' ∩ Ico s (s + (L : ℝ)) = (fun z => z - lam₀) '' (Λ ∩ Ico (s + lam₀) (s + lam₀ + (L : ℝ))) := by
      ext z; constructor
      · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩; exact ⟨w, ⟨hw, by linarith, by linarith⟩, rfl⟩
      · rintro ⟨w, ⟨hw, h1, h2⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by linarith, by linarith⟩
    rw [heq, Set.ncard_image_of_injective _ sub_left_injective]
    have hC_eq : (C : ℝ) = 2 * (C₁ : ℝ) + 2 := by dsimp [C]; push_cast; ring
    exact (hGood (s + lam₀) (by nlinarith) (by rw [hC_eq]; nlinarith)).2
  -- Step 3: Block matching & partial-fraction sine-quotient F̃ = 𝓕 H₁ via helper lemma
  obtain ⟨S, Ftilde, H₁, hS_coe, hFt_zero_S, hFt_pos_core, hFt_0_lb, hFt_ub, hH₁_int, hH₁_out, hH₁_F⟩ :=
    exists_ftilde_and_H1 hM' hPos hε rfl hη₀_pos hη₀_D hC₁_ge6 hL_eps hL_D hBlock'
  set target : ℝ := slope * (C₁ : ℝ) * (L : ℝ)
  have htarget_gt6 : 6 < target := by
    have hεL : 1 ≤ ε * (L : ℝ) := (div_le_iff₀ hε).mp hL_eps |>.trans_eq (by ring)
    have hC₁6 : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁_ge6
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hratio : 1 < Real.pi / Real.exp 1 := (one_lt_div (Real.exp_pos 1)).mpr (he_lt.trans hpi_gt)
    dsimp [target, slope]
    have h1 : Real.pi * ε / Real.exp 1 * (C₁ : ℝ) * (L : ℝ) = (Real.pi / Real.exp 1) * ((C₁ : ℝ) * (ε * (L : ℝ))) := by ring
    rw [h1]
    have h2 : 6 ≤ (C₁ : ℝ) * (ε * (L : ℝ)) := by nlinarith only [hC₁6, hεL]
    nlinarith only [hratio, h2]
  set K : ℕ := 2 * Nat.floor (target / 2)
  have hK_ge4 : 4 ≤ K := by
    have : 3 ≤ Nat.floor (target / 2) := Nat.le_floor (by linarith only [htarget_gt6])
    omega
  have hK_even : Even K := ⟨Nat.floor (target / 2), by dsimp [K]; omega⟩
  have hK_le : (K : ℝ) ≤ target := by
    have h1 : (Nat.floor (target / 2) : ℝ) ≤ target / 2 := Nat.floor_le (by linarith only [htarget_gt6])
    dsimp [K]; push_cast; linarith only [h1]
  have hK_gt : target - 2 < (K : ℝ) := by
    have h1 : target / 2 < (Nat.floor (target / 2) : ℝ) + 1 := Nat.lt_floor_add_one (target / 2)
    dsimp [K]; push_cast; linarith only [h1]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let ψ : ℝ → ℝ := fun x => Real.sinc (Real.pi * (ε / (K : ℝ)) * x) ^ K
  have hψ_nn : ∀ x : ℝ, 0 ≤ ψ x := fun x => by
    obtain ⟨m, hm⟩ := hK_even
    dsimp [ψ]; rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hψ_0 : ψ 0 = 1 := by simp [ψ, Real.sinc_zero]
  have hψ_decay : ∀ x : ℝ, (C₁ : ℝ) * (L : ℝ) ≤ |x| →
      ψ x ≤ Real.exp (2 - target) * ((C₁ : ℝ) * (L : ℝ) / |x|) ^ 2 := by
    intro x hx
    have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity) hx
    have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
    have harg_ne : Real.pi * (ε / (K : ℝ)) * x ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.pi_ne_zero (div_ne_zero hε.ne' hK_pos.ne')) hx_ne
    have h1 : |Real.sinc (Real.pi * (ε / (K : ℝ)) * x)| ≤ (K : ℝ) / (Real.pi * ε * |x|) := by
      rw [Real.sinc_of_ne_zero harg_ne, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (div_pos hε hK_pos)]
      calc |Real.sin (Real.pi * (ε / (K : ℝ)) * x)| / (Real.pi * (ε / (K : ℝ)) * |x|)
          ≤ 1 / (Real.pi * (ε / (K : ℝ)) * |x|) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = (K : ℝ) / (Real.pi * ε * |x|) := by field_simp [hK_pos.ne', Real.pi_ne_zero, hε.ne', hx_pos.ne']
    have hratio_le_e : (K : ℝ) / (Real.pi * ε * ((C₁ : ℝ) * (L : ℝ))) ≤ Real.exp (-1) := by
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp 1)⁻¹ * (Real.pi * ε * ((C₁ : ℝ) * (L : ℝ))) = target := by
        dsimp [target, slope]; field_simp [(Real.exp_pos 1).ne']
      linarith only [hK_le, this]
    have hratio_x : ((C₁ : ℝ) * (L : ℝ) / |x|) ≤ 1 := (div_le_one hx_pos).mpr hx
    have hpow_le2 : ((C₁ : ℝ) * (L : ℝ) / |x|) ^ K ≤ ((C₁ : ℝ) * (L : ℝ) / |x|) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) hratio_x (by omega : 2 ≤ K)
    have heK : (Real.exp (-1)) ^ K ≤ Real.exp (2 - target) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith only [hK_gt])
    calc ψ x = |Real.sinc (Real.pi * (ε / (K : ℝ)) * x)| ^ K := by
            rw [← abs_of_nonneg (hψ_nn x)]; dsimp [ψ]; rw [abs_pow]
      _ ≤ ((K : ℝ) / (Real.pi * ε * |x|)) ^ K := pow_le_pow_left₀ (abs_nonneg _) h1 K
      _ = ((K : ℝ) / (Real.pi * ε * ((C₁ : ℝ) * (L : ℝ))) * ((C₁ : ℝ) * (L : ℝ) / |x|)) ^ K := by
            congr 1; field_simp [Real.pi_ne_zero, hε.ne', hC₁_pos.ne', hL_pos.ne', hx_pos.ne']
      _ = ((K : ℝ) / (Real.pi * ε * ((C₁ : ℝ) * (L : ℝ)))) ^ K * ((C₁ : ℝ) * (L : ℝ) / |x|) ^ K :=
            mul_pow _ _ K
      _ ≤ (Real.exp (-1)) ^ K * ((C₁ : ℝ) * (L : ℝ) / |x|) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hratio_le_e K) hpow_le2 (by positivity) (by positivity)
      _ ≤ Real.exp (2 - target) * ((C₁ : ℝ) * (L : ℝ) / |x|) ^ 2 :=
            mul_le_mul_of_nonneg_right heK (sq_nonneg _)
  obtain ⟨H₂, hH₂_int, hH₂_out, hH₂_F⟩ := exists_boxcar_power_preimage hε K (by omega)
  obtain ⟨H₃S, χ, hH₃_supp, hH₃_tsupp, hχ_range, hχ_0, hH₃_F⟩ := exists_smooth_bump_H3 hε
  let H₁₂ : ℝ → ℂ := fun ξ => ∫ t : ℝ, H₁ t * H₂ (ξ - t)
  obtain ⟨hH₁₂_int, hH₁₂_F⟩ := convL1_integrable_and_fourier hH₁_int hH₂_int
  have hH₁₂_out : ∀ ξ : ℝ, D / 2 + ε / 2 < |ξ| → H₁₂ ξ = 0 := fun ξ hξ => by
    dsimp [H₁₂]
    have hpt : ∀ t : ℝ, H₁ t * H₂ (ξ - t) = 0 := fun t => by
      by_cases ht : D / 2 < |t|
      · rw [hH₁_out t ht, zero_mul]
      · push Not at ht
        have : ε / 2 < |ξ - t| := by
          have htri : |ξ| ≤ |ξ - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (ξ - t) t
          linarith
        rw [hH₂_out (ξ - t) this, mul_zero]
    simp [hpt]
  obtain ⟨hφ₀_smooth, hφ₀_F⟩ := smooth_compact_convolution_of_integrable
    (R₁ := D / 2 + ε / 2) (R₂ := ε) (by positivity) hε hH₁₂_int hH₁₂_out H₃S.smooth' hH₃_supp hH₃_tsupp
  let φ₀ : ℝ → ℂ := fun ξ => ∫ t : ℝ, H₁₂ t * H₃S (ξ - t)
  let φ : ℝ → ℂ := fun ξ => φ₀ (ξ - c)
  have hφ_in_ab : IsSmoothCompactSupportIn (Ioo a b) φ := by
    refine ⟨hφ₀_smooth.1.comp (contDiff_id.sub contDiff_const),
      hφ₀_smooth.2.1.comp_homeomorph (Homeomorph.subRight c), ?_⟩
    intro ξ hξ
    have h1 : ξ - c ∈ tsupport φ₀ :=
      tsupport_comp_subset_preimage φ₀ (continuous_id.sub continuous_const) hξ
    have h2 := hφ₀_smooth.2.2 h1
    dsimp [c, D, ε] at h2 ⊢
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hφ_F : ∀ x : ℝ, 𝓕 φ x =
      Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) * (Ftilde x : ℂ) * (ψ x : ℂ) * (χ x : ℂ) := by
    intro x
    have hshift : 𝓕 φ x = Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) * 𝓕 φ₀ x := by
      rw [fourier_eq_integral_cexp, fourier_eq_integral_cexp, ← integral_const_mul]
      rw [← MeasureTheory.integral_add_right_eq_self (μ := volume) _ c]
      congr 1; ext u
      simp only [φ, add_sub_cancel_right]
      calc Complex.exp (-2 * Real.pi * Complex.I * ((u + c : ℝ) : ℂ) * (x : ℂ)) * φ₀ u
          = (Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))) * φ₀ u := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by ring
    have hφ₀_Fx : 𝓕 φ₀ x = 𝓕 H₁₂ x * 𝓕 (H₃S : ℝ → ℂ) x := hφ₀_F x
    rw [hshift, hφ₀_Fx, hH₁₂_F x, hH₁_F x, hH₂_F x, hH₃_F x]
    dsimp [ψ]; ring
  have hZero : deltaHatEval1D Λ' φ = 0 := hV' φ hφ_in_ab
  have hSumm_φ : Summable (fun z : Λ' => 𝓕 φ (z : ℝ)) :=
    summable_fourier_of_smoothCompact ⟨M, hM'⟩ hφ_in_ab
  have hSumm_re : Summable (fun z : Λ' => (𝓕 φ (z : ℝ)).re) :=
    Complex.reCLM.summable hSumm_φ
  have hZero_re : (∑' z : Λ', (𝓕 φ (z : ℝ)).re) = 0 := by
    have h1 := congrArg Complex.re hZero
    unfold deltaHatEval1D at h1
    rw [Complex.re_tsum hSumm_φ] at h1
    simpa using h1
  set Core : Set Λ' := {z : Λ' | (z : ℝ) ∈ Icc (-η₀) η₀}
  set Ext : Set Λ' := {z : Λ' | (C₁ : ℝ) * (L : ℝ) ≤ |(z : ℝ)|}
  have hMid_zero : ∀ z : Λ', z ∉ Core → z ∉ Ext → (𝓕 φ (z : ℝ)).re = 0 := by
    intro z hnotC hnotE
    have hzS : (z : ℝ) ∈ S := by
      rw [← Finset.mem_coe, hS_coe]
      have habs_lt : |(z : ℝ)| < (C₁ : ℝ) * (L : ℝ) := not_le.mp hnotE
      exact ⟨⟨z.2, (abs_lt.mp habs_lt).1.le, (abs_lt.mp habs_lt).2⟩, hnotC⟩
    rw [hφ_F (z : ℝ), hFt_zero_S (z : ℝ) hzS]; simp
  have hCore_nonneg : ∀ z : Λ', z ∈ Core → 0 ≤ (𝓕 φ (z : ℝ)).re := by
    intro z hz
    rw [hφ_F (z : ℝ)]
    have hre_exp : (Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * ((z : ℝ) : ℂ))).re =
        Real.cos (2 * Real.pi * c * (z : ℝ)) := by
      have harg : -2 * Real.pi * Complex.I * (c : ℂ) * ((z : ℝ) : ℂ) =
          ((-2 * Real.pi * c * (z : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re,
        show -2 * Real.pi * c * (z : ℝ) = -(2 * Real.pi * c * (z : ℝ)) by ring, Real.cos_neg]
    have hre_all : (Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * ((z : ℝ) : ℂ)) *
        (Ftilde (z : ℝ) : ℂ) * (ψ (z : ℝ) : ℂ) * (χ (z : ℝ) : ℂ)).re =
        Real.cos (2 * Real.pi * c * (z : ℝ)) * Ftilde (z : ℝ) * ψ (z : ℝ) * χ (z : ℝ) := by
      have hmul : (Ftilde (z : ℝ) : ℂ) * (ψ (z : ℝ) : ℂ) * (χ (z : ℝ) : ℂ) =
          ((Ftilde (z : ℝ) * ψ (z : ℝ) * χ (z : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [mul_assoc, mul_assoc, ← mul_assoc (Ftilde _ : ℂ), hmul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_exp]
      ring
    rw [hre_all]
    have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * c * (z : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hz_abs : |(z : ℝ)| ≤ η₀ := abs_le.mpr hz
      have harg_abs : |2 * Real.pi * c * (z : ℝ)| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        have h1 : |c| * |(z : ℝ)| ≤ 1 / 8 := by
          have hcz : |c| * |(z : ℝ)| ≤ |c| * (1 / (8 * (|c| + 1))) :=
            mul_le_mul_of_nonneg_left (hz_abs.trans hη₀_c) (abs_nonneg c)
          have h2 : |c| * (1 / (8 * (|c| + 1))) ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
            linarith [abs_nonneg c]
          exact hcz.trans h2
        nlinarith only [h1, Real.pi_pos]
      exact abs_le.mp harg_abs
    exact mul_nonneg (mul_nonneg (mul_nonneg hcos_nn (hFt_pos_core (z : ℝ) hz).le) (hψ_nn _)) (hχ_range _).1
  have hCore_ge_F0 : Ftilde 0 ≤ ∑' z : Λ', Core.indicator (fun w : Λ' => (𝓕 φ (w : ℝ)).re) z := by
    have h0mem : (⟨0, h0Λ'⟩ : Λ') ∈ Core := ⟨by linarith only [hη₀_pos], by linarith only [hη₀_pos]⟩
    have hle := (hSumm_re.indicator Core).le_tsum (⟨0, h0Λ'⟩ : Λ') (fun w _ =>
      Set.indicator_nonneg (fun u hu => hCore_nonneg u hu) w)
    rw [Set.indicator_of_mem h0mem, hφ_F 0, hψ_0, hχ_0] at hle
    simpa using hle
  have hExt_bound : (∑' z : Λ', Ext.indicator (fun w : Λ' => |(𝓕 φ (w : ℝ)).re|) z) ≤ Ftilde 0 / 2 := by
    have hL_big : 4 * (16 * (M : ℝ) * (C₁ : ℝ) * Real.exp 2 / κ₀ ^ (4 * M)) ≤ (L : ℝ) := by
      have h1 : (Nat.ceil (4 * L_pref + 1) : ℝ) ≤ (L : ℝ) :=
        Nat.cast_le.mpr ((le_max_right 1 _).trans hL_ge_Lmin)
      have h2 := Nat.le_ceil (4 * L_pref + 1)
      have heq : 16 * (M : ℝ) * (C₁ : ℝ) * Real.exp 2 / κ₀ ^ (4 * M) = L_pref := by
        dsimp only [L_pref]; ring
      rw [heq]
      linarith only [h1, h2]
    exact thm_2_part1a_ext_bound hM' hκ₀_pos hC₁_ge6 (hLmin.trans hL_ge_Lmin) hBracket hL_big
      hφ_F hFt_0_lb hFt_ub hψ_nn hψ_decay hχ_range
  have hCore_Ext_disj : Disjoint Core Ext := by
    rw [Set.disjoint_iff]
    intro z ⟨hzC, hzE⟩
    have h1 : |(z : ℝ)| ≤ η₀ := abs_le.mpr hzC
    have h2 : (C₁ : ℝ) * (L : ℝ) ≤ |(z : ℝ)| := hzE
    have h3 : η₀ < (L : ℝ) := by
      have hlt : 1 / (4 * D) < 1 / D := by rw [div_lt_div_iff₀ (by positivity) hD]; linarith only [hD]
      linarith only [hη₀_D, hL_D, hlt]
    have h4 : (6 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁_ge6
    nlinarith only [h1, h2, h3, h4, hL_pos]
  have hTotal_split : (∑' z : Λ', (𝓕 φ (z : ℝ)).re) =
      (∑' z : Λ', Core.indicator (fun w : Λ' => (𝓕 φ (w : ℝ)).re) z) +
      (∑' z : Λ', Ext.indicator (fun w : Λ' => (𝓕 φ (w : ℝ)).re) z) := by
    rw [← (hSumm_re.indicator Core).tsum_add (hSumm_re.indicator Ext)]
    congr 1; ext z
    by_cases hzC : z ∈ Core
    · have hnotE : z ∉ Ext := Set.disjoint_left.mp hCore_Ext_disj hzC
      simp [Set.indicator_of_mem hzC, Set.indicator_of_notMem hnotE]
    · by_cases hzE : z ∈ Ext
      · simp [Set.indicator_of_notMem hzC, Set.indicator_of_mem hzE]
      · simp [Set.indicator_of_notMem hzC, Set.indicator_of_notMem hzE, hMid_zero z hzC hzE]
  have hExt_ge : -(Ftilde 0 / 2) ≤ ∑' z : Λ', Ext.indicator (fun w : Λ' => (𝓕 φ (w : ℝ)).re) z := by
    have hle : |∑' z : Λ', Ext.indicator (fun w : Λ' => (𝓕 φ (w : ℝ)).re) z| ≤
        ∑' z : Λ', Ext.indicator (fun w : Λ' => |(𝓕 φ (w : ℝ)).re|) z := by
      have h1 := norm_tsum_le_tsum_norm (hSumm_re.norm.indicator Ext |>.congr fun z => (norm_indicator_eq_indicator_norm _ _).symm)
      simpa only [Real.norm_eq_abs, norm_indicator_eq_indicator_norm] using h1
    have h2 := hle.trans hExt_bound
    exact (abs_le.mp h2).1
  have hF0_pos : 0 < Ftilde 0 := hFt_pos_core 0 ⟨by linarith only [hη₀_pos], by linarith only [hη₀_pos]⟩
  linarith only [hZero_re, hTotal_split, hCore_ge_F0, hExt_ge, hF0_pos]

/-- **Theorem 2 (Part 1b — Full Statement Given `KL21RelativeDensity`).** -/
theorem thm_2_part1b_kl21
    (hKL21 : KL21RelativeDensity)
    (Λ : Set ℝ) (hNe : Λ.Nonempty) (hBD : BoundedDensity1D Λ)
    (a b : ℝ) (hab : a < b) (hV : FourierVanishesOn1D Λ (Set.Ioo a b)) :
    b - a ≤ lowerBeurlingDensity1D Λ :=
  thm_2_part1a_bound Λ hNe hBD a b hab hV (hKL21 Λ hNe hBD a b hab hV)

end KLLevelZero.Lane2
end