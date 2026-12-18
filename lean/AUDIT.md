# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `H10FunctionFields.cor_6_6_pair` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_6_6_pair_fg` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_6_6_single_equation` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_6_6_system` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_6_6_system_fg` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_6_6_uniform` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_B_constants_finite` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_B_exists_transcendental` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_B_reduction` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_B_reduction_fg` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.cor_B_reduction_of_curves` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.lem_4_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_frob_order` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_lambda_ell` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_lambda_quad` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_shift` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_test_p1mod12` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_test_p2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_test_p2mod3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_test_p3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_3_1_test_p7mod12` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_4_2_count` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_4_2_poly` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_4_3_height` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.prop_5_2_expansion` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_2_divides` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_2_zeta` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_fstar_congr` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_fstar_power` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_lte_odd` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_lte_two` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_units_fill_odd` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_5_3_units_fill_two` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_6_1_reduction` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.sec_6_1_transcendental_iff` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.thm_6_4_embedding` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.thm_6_4_stable` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `H10FunctionFields.thm_A_transfer` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
