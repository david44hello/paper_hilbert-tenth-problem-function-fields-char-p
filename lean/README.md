# Lean proofs: Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p).

This folder proves in Lean 4, with Lean's mathematical library, selected steps of the paper's proofs. From the curve
case of Theorem A, given as two explicit hypotheses (its soundness over algebraically closed constant fields and its
witnesses in the rational function field), it proves the definability in Theorem D by the base-change argument of
Remark 6.3, and the reduction of Corollary B in characteristic p for systems of polynomial equations. It also proves the
local exclusion in all five pole tests of Proposition 3.1 and the orders of the auxiliary elements; the counting of Lemma 4.1,
given the Riemann–Hurwitz bound as an explicit hypothesis; the arithmetic steps of Propositions 4.2 and 4.3; the
polynomial identities of Section 5; the transfer step that concludes Theorem A, taking Proposition 5.2 as a
hypothesis; and the algebraic reductions of Section 6: Corollary B in characteristic p as a truth equivalence for
systems of polynomial equations, given Theorem A′; the stability under endomorphisms and the embedding in the proof of
Theorem 6.4 (2); and the reduction of a finite system to one equation in Corollary 6.6 (2). Every theorem uses only
Lean's three standard axioms, and its hypotheses are exactly those in its statement. The curve case of Theorem A,
Theorem 6.1, the undecidability in Corollaries B and 6.6, Theorem C, and Propositions 3.1, 4.2, 4.3 and 5.2 as printed
rest on the geometry of curves, on cited results and on computability; they are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and
   compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 38 distinct declarations across 38 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
