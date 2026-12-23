# The Kolountzakis–Lev (2021) level-zero uniform-density problem has a negative answer

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/LLJFW.CEJAE  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25549397  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25535996  

## Persistent Identifiers

- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24915694
- **Hexagon Math:** https://hexagonmath.org/2612.00652
- **Palomar Registry:** https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1
- **Timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/main/timestamps)

## Overview

We answer the level-zero uniform-density problem of Kolountzakis and Lev (*Discrete Analysis* 2021:12, Sections 1.2 and 6.1) in the negative. Whereas every bounded-density translational tiling of the real line at a nonzero level forces the translation set to possess a uniform density, at level zero uniform density fails completely, even for uniformly discrete sets and real even Schwartz tiles.

Main results (25 pages, 4 figures):

1. **Disproof and prescribed density spectra (Theorem 1):** Uniformly discrete level-zero Schwartz tilings realize every compact positive Beurling density interval `[D⁻, D⁺]` together with any nested compact symmetric-density interval `[d₋, d₊]` across all alias-free half-windows of every order `m ≥ 0`, separating ordinary symmetric density from uniform density and yielding an elementary proof of Lev's (2022) theorem.
2. **Sharp universal spectral-gap bound and lattice rigidity (Theorem 2):** Every nonempty bounded-density set `Λ ⊂ ℝ` with `δ_Λ` having Fourier support outside `(a, b)` satisfies `D⁻(Λ) ≥ b − a`; at a zero-adjacent gap `a = 0`, equality `D⁻(Λ) = b` forces `Λ` to be a single translated lattice `λ₀ + b⁻¹ℤ`.
3. **Exact decay-rate dichotomy (Theorem 3):** Exponential tile decay `∫ |f(x)| e^(δ|x|) dx < ∞` restores uniform density with uniformly bounded `O(1)` discrepancy, whereas every stretched-exponential rate `exp(-c|x|^p)` (`0 < p < 1`) already refutes uniform density.
4. **Higher-dimensional zero-parallelogram irreducible tilings (Theorem 4):** In every `ℝ^d` (`d ≥ 2`), uniformly discrete, relatively dense level-zero tilings realize arbitrary prescribed cube and Euclidean-ball density spectra while containing no non-degenerate parallelogram, ruling out every affine product decomposition and every nonzero translation symmetry.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-08-000040` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000040&version=1 registers 5 selected statements, for Theorems 1, 3, and 4, Corollary 1.2, and Theorem 2 without the cited input, on tag https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v2.03/lean ). 11 of 13 checked statements are proved unconditionally (Theorems 1, 3, and 4, Corollaries 1.1 and 1.2, and Lemmas 2.1–2.4, 3.1, and 3.2, where the Lean statements leave out three details, in Theorem 3(2) that c depends only on p and b − a, in Theorem 4(2) that the base set comes from the construction of Theorem 1, and in Lemma 2.4 the explicit constants and the contraction map), and 2 (Theorem 2 and Proposition 3.5) are proved from two cited theorems (for the bound in Theorem 2(1), only when D⁻(Λ) > 0 is not known, Theorem 1.3 of Kolountzakis and Lev, and for the inequality in Proposition 3.5(1), only there, Landau's density theorem) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

- **[lean/](lean/)** — Lean 4.35.0 formalization (library `KLLevelZero`, Mathlib `v4.35.0`): see the section above. See [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — Full 13-target `lake comparator` challenge and configuration for `KLLevelZero.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Files

- `paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5.pdf` — preprint PDF (v5, 25 pages, 4 figures).
- `paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5.tex` — standalone single-file LaTeX source (v5).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 13-target `lake comparator` challenge and configuration.
- `SHA256SUMS` — SHA-256 checksums for repository files (excluding `timestamps/`).
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5.pdf`, `paper/Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5.tex`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v3/SHA256SUMS.txt) (51 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 17:04:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:33:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
