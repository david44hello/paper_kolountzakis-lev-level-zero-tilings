/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import KLLevelZero.Defs.SpectralObjects

/-!
# Cited Literature Inputs (Two Classical External Theorems)

The paper proves 11 of its 13 numbered results unconditionally from classical analysis alone,
and explicitly cites two external theorems from the published literature:
1. `KL21RelativeDensity` — Kolountzakis and Lev (2021), *Tiling by translates of a function:
   results and open problems*, Discrete Analysis 2021:12, Theorem 1.3 (relative density
   `D⁻(Λ) > 0` for nonempty bounded-density sets with a spectral gap), used in Theorem 2(1).
2. `LandauNecessaryDensity` — H. J. Landau (1967), *Necessary density conditions for sampling
   and interpolation of certain entire functions*, Acta Math. 117, 37–52, used in the final
   inequality of Proposition 3.5(1).

Both are passed as explicit `Prop` hypotheses only to the two specific clauses that cite them.
-/

@[expose] public section

namespace KLLevelZero

/-- **Kolountzakis–Lev (2021), Theorem 1.3** (`doi:10.19086/da.28122`):
Every nonempty bounded-density set `Λ ⊂ ℝ` whose distributional Fourier transform vanishes on
some nonempty open interval `(a, b)` is relatively dense, i.e., `0 < D⁻(Λ)`. -/
def KL21RelativeDensity : Prop :=
  ∀ (Λ : Set ℝ), Λ.Nonempty → BoundedDensity1D Λ →
    ∀ a b : ℝ, a < b → FourierVanishesOn1D Λ (Set.Ioo a b) →
      0 < lowerBeurlingDensity1D Λ

/-- **Landau (1967), Necessary Density Theorem** (*Acta Math.* 117, 37–52):
Every uniformly discrete sampling set `Λ₀` for the two-band Paley–Wiener space `PW_J`
(`J = [-b, -a] ∪ [a, b]`, `0 < a < b`) satisfies `2(b - a) ≤ D⁻(Λ₀)`. -/
def LandauNecessaryDensity : Prop :=
  ∀ (a b : ℝ), 0 < a → a < b →
    ∀ (lam : ℤ → ℝ), UniformlyDiscrete1D (Set.range lam) → Function.Injective lam →
      IsSamplingSetPW (symBand a b) lam →
        2 * (b - a) ≤ lowerBeurlingDensity1D (Set.range lam)

end KLLevelZero
end
