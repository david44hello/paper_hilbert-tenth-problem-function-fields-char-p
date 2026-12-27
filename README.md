# Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TLLYN.CMGBA  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25670541  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25385948  
**Hexagon Math:** https://hexagonmath.org/2612.04094

## Abstract

We prove that Hilbert's tenth problem has a negative answer, that is, no algorithm decides which polynomial equations have a solution, for the function field of every curve, of every genus, over every algebraically closed field of positive characteristic, with coefficients in ℤ[t] for any nonconstant function t. Eisenträger and Shlapentokh had called this case the big open question that remains. More generally, we prove the same for every function field, in any finite number of variables, over any field of positive characteristic, with t transcendental over the base field. The proof extends a recent theorem on rational function fields to curves of arbitrary genus. We also show that the existential theory of every infinite finitely generated field of positive characteristic is undecidable in the language of rings, without parameters, and that in every global function field the sets that are Diophantine with parameters are exactly the computably enumerable ones. Both were known in special cases.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/main/lean

## Contents

- `paper/hilbert_tenth_problem_function_fields_char_p_v5.pdf`: the paper (v5, 20 pages).
- `paper/hilbert_tenth_problem_function_fields_char_p_v5.tex`: its LaTeX source.
- `paper/fig/fig_constants.tex, paper/fig/fig_dprm.tex`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:21:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981652** (`2026-12-26 06:31:57 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:40:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
