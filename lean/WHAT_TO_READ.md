# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, selected steps of the proofs in the paper
*Hilbert's Tenth Problem Is Undecidable for Every Function Field of Positive Characteristic*. Every theorem uses only
Lean's three standard axioms; there are no custom axioms. Some theorems are deductions whose hypotheses are results of
the paper or geometric facts that are not formalized here; each such hypothesis appears explicitly in the statement.

The curve case of Theorem A is not formalized: its proof rests on the geometry of curves (genus, the Riemann–Hurwitz
formula) and on the cited formulas of Daans and of Fehm's companion. Taking it as two explicit hypotheses, Lean proves
the definability in Theorem D for every finitely generated extension by the base-change argument of Remark 6.3, and
the reduction of Corollary B in characteristic p. The undecidability statements (Corollary B, Theorem D, Corollary 6.6),
Theorem C and Theorem 6.1 rest on computability, the DPRM theorem and Bertini's theorems; they are not formalized.

## Headline

- `cor_6_6_uniform` (Remark 6.3, Corollary 6.6 (1), the definability in Theorem D): let `φ g` (`g ∈ ℕ`) be existential
  formulas of the language of rings. Assume (`hrat`) that `φ g` holds at `(P(T), T)` in `𝔽_p(T)` for every `g` and
  every `P ∈ 𝔽_p[T]`, and (`hcurve`) that for every algebraically closed field `D` and every field `K` finite over
  `D(t)` with `t` transcendental, there is `g₀` such that for `g ≥ g₀`, `φ g (x, u)` in `K` with `u` transcendental over
  `D` forces `x ∈ 𝔽_p[u]`. These are the witness clause and the soundness of Theorem A. Then for every field `L`
  finitely generated over a field `F` of characteristic `p` there is `G` such that for all `g ≥ G`, `φ g` defines
  `𝔽_p[u]` in `L` for every `u ∈ L` transcendental over `F`. Lean forms the fields `C_i` and `LC_i` of Remark 6.3 and
  proves the exchange step.
- `cor_B_reduction_of_curves` (Corollary B in characteristic `p`): under the same two hypotheses, for every infinite
  field `L` finitely generated over `𝔽_p` there are `g` and `q` such that a system of polynomial equations with
  coefficients in `ℤ[T]` has a solution in `𝔽_p[T]` if and only if `∃ u z, u^q ≠ u ∧ φ g (z_j, u) for all j ∧
  E(z, u) = 0` holds in `L`.

## The setting in Lean

Definitions are in `H10FunctionFields/Defs/Basic.lean`; statements in `H10FunctionFields/Paper/Statements.lean`.

- A valuation is an additive valuation `v : AddValuation K (WithTop ℤ)`, with `v 0 = ⊤`. "Order `n`" means
  `v x = n` for an integer `n`.
- `fP3`, `fP2mod3`, `fP7mod12`, `fP1mod12`, `fP2` are the polynomials `f_λ` of the five pole tests in the proof of
  Proposition 3.1, in the paper's order.
- `pairCombine u m [h₁, …, hₙ]` is the iterated pairing `h₁^m − u (h₂^m − u (⋯)^m)^m` of Corollary 6.6 (2).
- `𝔽_p` is `ZMod p`. For `u` in a field `L` of characteristic `p`, the ring `𝔽_p[u]` is the range of `aeval u`.
  A field is finitely generated over `F` when `IntermediateField.adjoin F s = ⊤` for a finite set `s`.
- Formulas are first-order formulas `Language.ring.Formula` of the language of rings `{+, ·, −, 0, 1}` (Mathlib's
  model theory), evaluated with `Formula.Realize`; "existential" is Mathlib's `IsExistential`.
- A system of polynomial equations with coefficients in `ℤ[T]` is a family of `MvPolynomial (Fin n) ℤ[X]`; it is
  evaluated in `𝔽_p[T]` by reducing coefficients mod `p`, and in `L` by reading `T` as `u`.

## What is proved

Each step below uses the hypotheses of the corresponding statement in `CLAIM_MAP.tsv` and the Lean source; the
summaries abbreviate them.

Section 3 (pole tests). The orders of the auxiliary elements: if `v(s) ≥ 0` and `v(b) < 0`, then `c = b + s^ℓ` keeps
the order of `b` (`prop_3_1_shift`); if `v(c) < 0` and `N ≥ 2`, then `c^N − c` has order `N·v(c)`
(`prop_3_1_frob_order`); if `D` has negative odd order, so has `λ = D ± D³w⁴` (`prop_3_1_lambda_quad`); if `v(c) < 0`
and `ℓ ∤ v(c)`, then `λ = c(1 + cw^ℓ)^ℓ` has negative order congruent to `v(c)` modulo `ℓ` (`prop_3_1_lambda_ell`).
The local exclusion of each of the five tests, for parameters of the stated negative orders and parity or
nondivisibility: `prop_3_1_test_p3`, `prop_3_1_test_p2mod3`,
`prop_3_1_test_p7mod12`, `prop_3_1_test_p1mod12`, `prop_3_1_test_p2`. For the third and fourth tests the equations
are read in field extensions whose valuations restrict to `e·v` with `e` odd, respectively prime to `ℓ`.

Section 4 (depth and height). Lemma 4.1's counts of unramified and ramified points (`lem_4_1`); for `q = p^s`, `T^q − T`
divides `P(T)^q − P(T)` in `𝔽_p[T]` (`prop_4_2_poly`); the two counting estimates in the proof of Proposition 4.2 are
incompatible (`prop_4_2_count`); the height bound `h(x) ≤ M h(u)` in the proof of Proposition 4.3
(`prop_4_3_height`).

Section 5 (evaluation). `T^B − T` divides `T^n − T^J` (`sec_5_2_divides`); `ζ = a/b^J` satisfies `ζ^B = ζ`
(`sec_5_2_zeta`); Fehm's congruences for `f_*` modulo `T^{2β}` and modulo `T^M − 1` (`sec_5_3_fstar_congr`,
`sec_5_3_fstar_power`); lifting the exponent (`sec_5_3_lte_odd`, `sec_5_3_lte_two`); the powers of `p²` (or `4`) fill
the residues congruent to `1` modulo `λ` (`sec_5_3_units_fill_odd`, `sec_5_3_units_fill_two`); the expansion
`f(T) = Σ T^j f_j(G(T))` for monic `G` (`prop_5_2_expansion`). The conclusion of Theorem A from Proposition 5.2: an
existential formula that defines `𝔽_p[u]` in an overfield and holds at `(P(u), u)` in a subfield defines `𝔽_p[u]` in `L`
(`thm_A_transfer`).

Section 6 (finitely generated fields). The constant field of a finitely generated field of characteristic `p` is
finite (`cor_B_constants_finite`); an infinite such field has a transcendental element
(`cor_B_exists_transcendental`); `u^q ≠ u` exactly when `u` is transcendental (`sec_6_1_transcendental_iff`);
substitution `T ↦ u` matches solutions in `𝔽_p[T]` with solutions in `𝔽_p[u]` (`sec_6_1_reduction`); the reduction of
Corollary B for systems of polynomial equations (`cor_B_reduction`, and for every infinite finitely generated field
`cor_B_reduction_fg`). Theorem 6.4 (2): parameter-free existentially definable sets are stable under field
endomorphisms (`thm_6_4_stable`), and `t ↦ u`, `a ↦ b` extends to a field embedding (`thm_6_4_embedding`).
Corollary 6.6 (2): `h₁^m − u h₂^m = 0` exactly when `h₁ = h₂ = 0` (`cor_6_6_pair`, `cor_6_6_system` with a valuation;
`cor_6_6_pair_fg`, `cor_6_6_system_fg` for every finitely generated field and transcendental `u`), and one exponent `m`
turns every finite system with coefficients in `ℤ[u]` into one explicit equation (`cor_6_6_single_equation`).

## Taken as hypotheses

- `lem_4_1`: the Riemann–Hurwitz bound `Σ (e_P − 1) ≤ 2D + 2g − 2`, and complete fibres of total multiplicity `D`.
- `prop_4_2_count`, `prop_4_3_height`: the estimates from fibre counts on the curve and `h(B − u) ≤ h(B) + h(u)`.
- `prop_3_1_test_p7mod12`, `prop_3_1_test_p1mod12`: field extensions in which the valuation restricts to `e·v` with
  `e` odd, respectively prime to `ℓ` (the paper's field factor of an étale algebra over the completion).
- `thm_A_transfer`: the soundness of Proposition 5.2 in the overfield and its witnesses in `𝔽_p(u)`.
- `cor_B_reduction`, `cor_B_reduction_fg`: the defining property of Theorem A′ (`cor_B_reduction` also takes a `q`
  fixing the algebraic elements and a transcendental element, which `cor_B_reduction_fg` proves).
- `cor_6_6_uniform`, `cor_B_reduction_of_curves`: the curve case of Theorem A, as `hrat` and `hcurve` above.
- `cor_6_6_pair`, `cor_6_6_system`: a valuation with `v(u) ≠ 0` and `m > |v(u)|` (the `_fg` versions need none).

## Not formalized

The curve case of Theorem A; Theorem 6.1 (the Bertini route to Theorem A′); Theorem C; the undecidability in
Corollary B (characteristic zero is cited from Jaswal and Ryan), Theorem D and Corollary 6.6 (2); the
existence of the pole predicate in Proposition 3.1 (its witnesses come from Fehm's companion); Propositions 4.2, 4.3
and 5.2 and Lemma 5.1 as printed (Lemma 5.1 uses the DPRM theorem and Pasten, Pheidas and Vidaux); the computability
claims of Theorem C and Corollary 6.6 (2).

## Where the Lean proofs differ from the printed ones

- Several statements are more general than the paper's use: the first and fifth pole tests hold in every
  characteristic and the second for every prime `p ≥ 5`; `sec_5_2_divides`, `sec_5_3_fstar_congr` and
  `prop_5_2_expansion` hold over every commutative ring; `thm_6_4_embedding` maps into any field of characteristic `p`.
- `cor_6_6_pair_fg` finds the exponent `m` without a chosen valuation: if `u` were an `m`-th power, a norm to the
  rational function field over a transcendence basis containing `u` would force `m` to divide a fixed degree.
- `cor_B_constants_finite` shows the constant field is finite through the integral closure of a polynomial ring in a
  separating transcendence basis and the Jacobson property, instead of the paper's degree argument.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files,
scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md).
With Lean 4.35.0 the clean build and axiom audit passed for all 38 declarations, each using only `propext`,
`Classical.choice` and `Quot.sound`; [PrintAxioms.lean](PrintAxioms.lean) prints the same. An independent kernel replay
re-checked every safe declaration of the library.

Both standard and `--paranoid` runs of `lake comparator` (folder [../comparator](../comparator)) accepted all 38
statements using NanoDa 0.4.32 as described in the comparator README. The comparison checks agreement with the Lean
statements. The claim map explains which paper results those statements represent.
