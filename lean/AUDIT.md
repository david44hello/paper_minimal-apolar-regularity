# Kernel axiom audit

Lean reported dependencies for 11 distinct declarations in 11 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Apolar071.lem_2_1_natural_Z` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_2_2_subscheme` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_3_1_budget` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_3_2_socle` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_3_3_offline` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_3_4_s0` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.lem_3_5_online` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.prop_2_3_reduction` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.thm_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.thm_1_2_d2_sharpness` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Apolar071.thm_1_3_m2_collapse` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
