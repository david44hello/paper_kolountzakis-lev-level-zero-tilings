<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-08-000040](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 8, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kolountzakis-lev-level-zero-tilings/
<!-- LIVE-LINKS-END -->

# The Kolountzakis–Lev (2021) Level-Zero Uniform-Density Problem Has a Negative Answer

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings).

This directory provides a Lean 4 (`v4.35.0`) formalization of all 13 numbered results of the paper (`13` mapped declarations in `KLLevelZero.Paper.Statements`), with zero custom Lean axioms, zero `native_decide`, and zero `sorry` placeholders anywhere in `KLLevelZero/` or `RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **11 of 13 mapped declarations** are proved unconditionally without any external mathematical hypotheses — including Theorem 1 (`thm_1_level_zero_spectra`), Corollary 1.1 (`cor_1_1_ordinary_vs_uniform`), Corollary 1.2 (`cor_1_2_lev_level_zero_only`), Theorem 3 (`thm_3_decay_dichotomy`), Theorem 4 (`thm_4_higher_dim_irreducible`), Lemmas 2.1–2.4 (`lem_2_1_diffeo`, `lem_2_2_poisson`, `lem_2_3_frame`, `lem_2_4_contraction`), and Lemmas 3.1–3.2 (`lem_3_1_isolated_origin`, `lem_3_2_block_extraction`).
- **2 of 13 mapped declarations** (`thm_2_spectral_gap_and_rigidity`, `prop_3_5_obstructions`) prove all core subclaims unconditionally (Theorem 2(1a) for relatively dense sets, Theorem 2(1c) sharpness on `s⁻¹ ℤ`, Theorem 2(2) deterministic zero-adjacent lattice rigidity, Proposition 3.5(1) real-Hermitian sampling equivalence, and Proposition 3.5(2) plateau half-integer aliasing wall) and take a single explicit named `Prop` hypothesis each (`KLLevelZero/Defs/ExternalInputs.lean`: `KL21RelativeDensity` for Kolountzakis–Lev (2021, Theorem 1.3) in Theorem 2(1b), and `LandauNecessaryDensity` for Landau (1967) in the final inequality of Proposition 3.5(1)).
- `RegistryChallenge.lean` is statement-side Comparator scaffolding (self-contained Mathlib-only, `295` lines, pure term-mode definitions, zero `ExternalInputs` hypotheses, `5` deliberate `sorry` placeholders) comparing 5 flagship 100%-unconditional main theorems (`thm_1_level_zero_spectra`, `cor_1_2_lev_level_zero_only`, `thm_2_spectral_gap_and_rigidity` unconditional core, `thm_3_decay_dichotomy`, `thm_4_higher_dim_irreducible`) against `RegistrySolution.lean`.

The [guide](WHAT_TO_READ.md) documents every proved result, each external hypothesis with its source, and how the release was checked.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
