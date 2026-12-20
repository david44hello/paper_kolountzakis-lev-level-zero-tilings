# The Kolountzakis–Lev (2021) level-zero uniform-density problem has a negative answer

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v3` (December 20, 2026; 25 pages, 4 figures — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 6, 2026)

## Persistent Identifiers

- **Zenodo (`v3`):** https://doi.org/10.5281/zenodo.25459316
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24915694
- **Hexagon Math:** https://hexagonmath.org/2612.00652
- **Palomar Registry:** https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1
- **Timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/main/timestamps)

## Overview

We answer the level-zero uniform-density problem of Kolountzakis and Lev (*Discrete Analysis* 2021:12, Sections 1.2 and 6.1) in the negative. Whereas every bounded-density translational tiling of the real line at a nonzero level forces the translation set to possess a uniform density, at level zero uniform density fails completely, even for uniformly discrete sets and real even Schwartz tiles.

Main results in `v3` (25 pages, 4 figures):

1. **Disproof and prescribed density spectra (Theorem 1):** Uniformly discrete level-zero Schwartz tilings realize every compact positive Beurling density interval `[D⁻, D⁺]` together with any nested compact symmetric-density interval `[d₋, d₊]` across all alias-free half-windows of every order `m ≥ 0`, separating ordinary symmetric density from uniform density and yielding an elementary proof of Lev's (2022) theorem.
2. **Sharp universal spectral-gap bound and lattice rigidity (Theorem 2):** Every nonempty bounded-density set `Λ ⊂ ℝ` with `δ_Λ` having Fourier support outside `(a, b)` satisfies `D⁻(Λ) ≥ b − a`; at a zero-adjacent gap `a = 0`, equality `D⁻(Λ) = b` forces `Λ` to be a single translated lattice `λ₀ + b⁻¹ℤ`.
3. **Exact decay-rate dichotomy (Theorem 3):** Exponential tile decay `∫ |f(x)| e^(δ|x|) dx < ∞` restores uniform density with uniformly bounded `O(1)` discrepancy, whereas every stretched-exponential rate `exp(-c|x|^p)` (`0 < p < 1`) already refutes uniform density.
4. **Higher-dimensional zero-parallelogram irreducible tilings (Theorem 4):** In every `ℝ^d` (`d ≥ 2`), uniformly discrete, relatively dense level-zero tilings realize arbitrary prescribed cube and Euclidean-ball density spectra while containing no non-degenerate parallelogram, ruling out every affine product decomposition and every nonzero translation symmetry.

These results are verified in Lean.

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-08-000040` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1) — registered on commit `88b06f52` (tag `v2.03`), covering 5 unconditional targets via `lake comparator` using `nanoda 0.4.32` (and `con-ron`): Theorem 1 (`thm_1_level_zero_spectra`), Corollary 1.2 (`cor_1_2_lev_level_zero_only`), Theorem 2 for relatively dense sets including sharpness and zero-adjacent rigidity (`thm_2_spectral_gap_and_rigidity`), Theorem 3 (`thm_3_decay_dichotomy`), and Theorem 4 (`thm_4_higher_dim_irreducible`). The `lean/` and `comparator/` trees on `main` and [tag `v2.00`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v2.00/lean) are byte-identical to registered tag `v2.03`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `KLLevelZero`, Mathlib `v4.35.0`): all 13 compared declarations on tag `v2.00` prove Theorems 1–4, Corollaries 1.1–1.2, and Proposition 3.5 (`11` unconditionally from Lean's three standard axioms with zero custom axioms; general Theorem 2(1) takes the spectral-gap relative-density theorem of Kolountzakis–Lev 2021 Theorem 1.3 and Proposition 3.5(1) takes Landau's 1967 sampling density bound as explicit hypotheses in `KLLevelZero/Defs/ExternalInputs.lean`). Remarks 3.3–3.4 and open questions lie outside the Lean formalization. See [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — Full 13-target `lake comparator` challenge and configuration for `KLLevelZero.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Files

- `paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings.pdf` — `v3` preprint PDF (25 pages, 4 figures, MD5 `b8f099898d232f87e43b8421e463c9cd`).
- `paper/main.tex` — standalone single-file LaTeX source for `v3` (MD5 `a44cc67e754ffd8230e13b9f163f09ff`).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 13-target `lake comparator` challenge and configuration.
- `SHA256SUMS` — SHA-256 checksums for repository files (excluding `timestamps/`).
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings.pdf`, `paper/main.tex`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (51 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
