# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 27.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FullML.lemma_2_1_torsion_count` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_2_2_annihilator` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_6_3_exponent` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_6_3_index_bound` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_7_2_ideal_eq_bot` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_7_2_projector` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.lemma_7_2_tangent` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.prop_6_4_eq12` | 30 | `Quot.sound`, `propext` |
| `FullML.prop_6_4_tate_kernel` | 31 | `propext` |
| `FullML.prop_6_4_torsion_adjust` | 32 | `propext` |
| `FullML.sec3_2_division_hull` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec3_2_frobenius_polynomial` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec5_1_adapted_basis` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec5_1_last_index` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec5_1_scale_decomposition` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec7_1_graded_piece` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec7_3_directed_primes` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec8_1_limit_relation` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec8_1_tensor_independence` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec8_companion` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.sec8_companion_shift` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `FullML.thm_7_1_frobenius_limit` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
