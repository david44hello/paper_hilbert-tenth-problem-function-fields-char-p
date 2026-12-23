# Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v3
**Permanent record:** https://mathpreprints.org/TLLYN.CMGBA
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25453252
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25385948
**Hexagon preprint:** https://hexagonmath.org/2612.04094
**Timestamp proofs:** https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/main/timestamps

[Read the v3 paper](paper/hilbert_tenth_problem_function_fields_char_p_v3.pdf) · [v3 LaTeX source](paper/hilbert_tenth_problem_function_fields_char_p_v3.tex)

## Abstract

We prove that Hilbert's tenth problem with coefficients in ℤ[t] has a negative answer for the function field of every curve, of every genus, over every algebraically closed field of positive characteristic (Fehm recently settled genus zero); Eisenträger and Shlapentokh called this case the big open question that remained in positive characteristic. More generally, for every function field L over any field k₀ of characteristic p and every u ∈ L transcendental over k₀, the polynomial ring 𝔽_p[u] is existentially definable in L with the parameter u, by one formula whose only constants are 0 and 1 and which depends only on p and a genus bound attached to L/k₀. Two consequences complete recent work of others in characteristic zero, for number fields, and in positive characteristic for rational function fields and for q ≡ 3 (mod 4): the existential theory of every infinite finitely generated field, in the language of rings without parameters, is undecidable; and every global function field has the DPRM property (with parameters, its existentially definable sets are exactly the computably enumerable sets, and without parameters exactly those that are also stable under all field endomorphisms), so that, together with the number-field case, every global field has the DPRM property. The proof extends Fehm's recent treatment of rational function fields to curves of arbitrary genus: the pole exclusions are local, the witnesses lie in a rational subfield, the counting losses are controlled by the Riemann–Hurwitz formula, and several variables reduce to curves.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 38 checked statements (covering the local pole exclusions of Proposition 3.1, the arithmetic steps of Propositions 4.2–4.3, the counting of Lemma 4.1, the polynomial identities of Section 5, the embedding, stability, and single-equation reduction steps of Theorem 6.4 and Corollary 6.6(2), and the base-change definability and polynomial-system reductions of Theorem D, Remark 6.3, and Corollary B) are proved under their displayed hypotheses using only Lean's three standard axioms; unformalized inputs passed as theorem hypotheses (not custom Lean axioms) include the curve case of Theorem A, witnesses in 𝔽_p(u), the Riemann–Hurwitz bound, suitable valued extensions for Proposition 3.1, and the paper's fibre-count and height estimates in Propositions 4.2–4.3. The curve case of Theorem A, Theorem C, and the undecidability statements are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:21:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
