# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KLLevelZero.cor_1_1_ordinary_vs_uniform` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.cor_1_2_lev_level_zero_only` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_2_1_diffeo` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_2_2_poisson` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_2_3_frame` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_2_4_contraction` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_3_1_isolated_origin` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.lem_3_2_block_extraction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.prop_3_5_obstructions` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.thm_1_level_zero_spectra` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.thm_2_spectral_gap_and_rigidity` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.thm_3_decay_dichotomy` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `KLLevelZero.thm_4_higher_dim_irreducible` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
