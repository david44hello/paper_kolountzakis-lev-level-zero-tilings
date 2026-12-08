# The Kolountzakis–Lev (2021) level-zero uniform-density problem has a negative answer

Author: Dave Goel (ORCID: 0009-0008-7568-1943)

## Persistent Identifiers

- **Hexagon Math:** https://hexagonmath.org/2612.00652
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24915694
- **Zenodo (v1.32):** https://doi.org/10.5281/zenodo.24946658

## Overview

We answer the level-zero uniform-density problem of Kolountzakis and Lev (*Discrete Analysis* 2021:12, Sections 1.2 and 6.1) in the negative. Whereas every bounded-density translational tiling of the real line at a nonzero level forces the translation set to possess a uniform density, at level zero uniform density fails completely, even for uniformly discrete sets and real even Schwartz tiles.

Main results in version 1.32 (25 pages, 4 figures; reorganizes the comparison with the independent December 3, 2026 preprint by Boruszewski, updates Table 1, and polishes exposition, notation, figures, and typography throughout):

1. **Disproof and prescribed density spectra (Theorem 1):** Uniformly discrete level-zero Schwartz tilings realize every compact positive Beurling density interval $[D^-, D^+]$ together with any nested compact symmetric-density interval $[d_-, d_+]$ across all alias-free half-windows of every order $m \ge 0$, separating ordinary symmetric density from uniform density and yielding an elementary proof of Lev's (2022) theorem.
2. **Sharp universal spectral-gap bound and lattice rigidity (Theorem 2):** Every nonempty bounded-density set $\Lambda \subset \mathbb{R}$ with $\widehat{\delta_\Lambda} = 0$ on $(a, b)$ satisfies $D^-(\Lambda) \ge b - a$; at a zero-adjacent gap $a = 0$, equality $D^-(\Lambda) = b$ forces $\Lambda$ to be a single translated lattice $\lambda_0 + b^{-1}\mathbb{Z}$.
3. **Exact decay-rate dichotomy (Theorem 3):** Exponential tile decay $\int |f(x)| e^{\delta|x|}\,dx < \infty$ restores uniform density with uniformly bounded $O(1)$ discrepancy, whereas every stretched-exponential rate $\exp(-c|x|^p)$ ($0 < p < 1$) already refutes uniform density.
4. **Higher-dimensional zero-parallelogram irreducible tilings (Theorem 4):** In every $\mathbb{R}^d$ ($d \ge 2$), uniformly discrete, relatively dense level-zero tilings realize arbitrary prescribed cube and Euclidean-ball density spectra while containing no non-degenerate parallelogram, ruling out every affine product decomposition and every nonzero translation symmetry.

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-08-000040` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1) — registered on commit `88b06f52` (tag `v2.03`, `high` trust / Mathlib-only challenge), comparing five 100%-unconditional flagship theorems (`thm_1_level_zero_spectra`, `cor_1_2_lev_level_zero_only`, `thm_2_spectral_gap_and_rigidity` unconditional core for relatively dense sets / sharpness / zero-adjacent rigidity, `thm_3_decay_dichotomy`, and `thm_4_higher_dim_irreducible`) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32` (and `con-ron`). The `lean/` and `comparator/` trees on `main` (tag `v2.00`) are byte-identical to registered tag `v2.03`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `KLLevelZero`, Mathlib `v4.35.0`): maps all 13 numbered results of the paper in `KLLevelZero.Paper.Statements` (11 proved 100% unconditionally including Corollary 1.1, Lemmas 2.1–2.4, and Lemmas 3.1–3.2, plus 2 taking one explicit named `Prop` hypothesis each in `KLLevelZero/Defs/ExternalInputs.lean`: `KL21RelativeDensity` for Theorem 2(1b) and `LandauNecessaryDensity` for Proposition 3.5(1), excluded from `RegistryChallenge.lean`), all proved from Lean's three standard kernel axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/KLLevelZero/` and `lean/RegistrySolution.lean`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — Full 13-target `lake comparator` challenge and configuration for `KLLevelZero.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Files

- `paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings.pdf` — Version 1.32 preprint PDF (25 pages).
- `paper/main.tex` — Standalone single-file LaTeX source reproducing the preprint PDF.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 13-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings.pdf`, `paper/main.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
