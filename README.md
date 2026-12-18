# Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 18, 2026 UTC; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25387919](https://doi.org/10.5281/zenodo.25387919) · [Zenodo (`v1`): 10.5281/zenodo.25385949](https://doi.org/10.5281/zenodo.25385949) · [latest version: 10.5281/zenodo.25385948](https://doi.org/10.5281/zenodo.25385948)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v2/lean

[Read the v2 paper](paper/hilbert_tenth_problem_function_fields_char_p_v2.pdf) · [v2 LaTeX source](paper/hilbert_tenth_problem_function_fields_char_p_v2.tex)

## Abstract

We prove that Hilbert's tenth problem with coefficients in ℤ[t] has a negative answer for the function field of every curve, of every genus, over every algebraically closed field of positive characteristic (Fehm recently settled genus zero); Eisenträger and Shlapentokh called this case the big open question that remained in positive characteristic. More generally, for every function field L over any field k₀ of characteristic p and every u ∈ L transcendental over k₀, the polynomial ring 𝔽_p[u] is existentially definable in L with the parameter u, by one formula whose only constants are 0 and 1 and which depends only on p and a genus bound attached to L/k₀. Two consequences complete recent work of others in characteristic zero, for number fields, and in positive characteristic for rational function fields and for q ≡ 3 (mod 4): the existential theory of every infinite finitely generated field, in the language of rings without parameters, is undecidable; and every global function field has the DPRM property (with parameters, its existentially definable sets are exactly the computably enumerable sets, and without parameters exactly those that are also stable under all field endomorphisms), so that, together with the number-field case, every global field has the DPRM property. The proof extends Fehm's recent treatment of rational function fields to curves of arbitrary genus: the pole exclusions are local, the witnesses lie in a rational subfield, the counting losses are controlled by the Riemann–Hurwitz formula, and several variables reduce to curves. To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in Lean 4 in [`lean/`](lean/) (zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`). Details: taking the curve case of Theorem A as given (soundness over algebraically closed constant fields and witnesses in 𝔽_p(u)), the definability in Theorem D by the base-change argument of Remark 6.3 and the reduction of Corollary B in characteristic p for systems of polynomial equations are verified in Lean 4, together with the five local pole exclusions of Proposition 3.1, the counting of Lemma 4.1 given the Riemann–Hurwitz bound, the polynomial identities of Section 5, the embedding and stability steps of Theorem 6.4, and the reduction of a finite system of polynomial equations to one equation in Corollary 6.6(2). The curve case of Theorem A, Theorem C, and the undecidability statements are not formalized. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
