-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Defs.Basic
public import H10FunctionFields.Proofs.CorBcurves
public import H10FunctionFields.Proofs.Uniform
public import H10FunctionFields.Proofs.Embedding
public import H10FunctionFields.Proofs.SingleEquation
public import H10FunctionFields.Proofs.CorBfg
public import H10FunctionFields.Proofs.Constants
public import H10FunctionFields.Proofs.Residues
public import H10FunctionFields.Proofs.Extensions
public import H10FunctionFields.Proofs.Quadratic
public import H10FunctionFields.Proofs.Transfer
public import H10FunctionFields.Proofs.Polys
public import H10FunctionFields.Proofs.TestsK
public import H10FunctionFields.Proofs.CorB
public import H10FunctionFields.Proofs.FinGen
public import H10FunctionFields.Proofs.Reductions
public import H10FunctionFields.Proofs.Counting
public import H10FunctionFields.Proofs.Expansion
public import H10FunctionFields.Proofs.Orders
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The paper's claims

One theorem per formalized claim, named by the paper's numbering. Valuations are additive,
`v : AddValuation K (WithTop ℤ)` with `v 0 = ⊤`; "order `n`" means `v x = n` for an integer `n`.
-/

@[expose] public section

universe w

namespace H10FunctionFields

open Polynomial FirstOrder FirstOrder.Language

section Poles

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- Proposition 3.1, proof: if `v(s) ≥ 0` and `v(b) = n < 0`, then `c = b + s^ℓ` has order `n`. -/
theorem prop_3_1_shift (ℓ : ℕ) (b s : K) (n : ℤ) (hb : v b = n) (hn : n < 0) (hs : 0 ≤ v s) :
    v (b + s ^ ℓ) = n :=
  prop_3_1_shift_proof v ℓ b s n hb hn hs

/-- Proposition 3.1, proof (`D = c^{p²} - c`): if `v(c) = n < 0` and `N ≥ 2`, then `v(c^N - c) = N n`. -/
theorem prop_3_1_frob_order (N : ℕ) (hN : 2 ≤ N) (c : K) (n : ℤ) (hc : v c = n) (hn : n < 0) :
    v (c ^ N - c) = ((N * n : ℤ) : WithTop ℤ) :=
  prop_3_1_frob_order_proof v N hN c n hc hn

/-- Proposition 3.1, the three quadratic tests: if `D` has negative odd order, then
`λ = D + σ D³ w⁴` with `σ = ±1` has negative odd order. -/
theorem prop_3_1_lambda_quad (D w σ : K) (hσ : σ = 1 ∨ σ = -1) (n : ℤ) (hD : v D = n)
    (hn : n < 0) (hodd : Odd n) :
    ∃ m : ℤ, m < 0 ∧ Odd m ∧ v (D + σ * D ^ 3 * w ^ 4) = m :=
  prop_3_1_lambda_quad_proof v D w σ hσ n hD hn hodd

/-- Proposition 3.1, the remaining two tests: if `v(c) = n < 0` and `ℓ ∤ n`, then
`λ = c (1 + c w^ℓ)^ℓ` has negative order congruent to `n` modulo `ℓ`. -/
theorem prop_3_1_lambda_ell (ℓ : ℕ) (c w : K) (n : ℤ) (hc : v c = n) (hn : n < 0)
    (hℓn : ¬ (ℓ : ℤ) ∣ n) :
    ∃ m : ℤ, m < 0 ∧ m ≡ n [ZMOD ℓ] ∧ v (c * (1 + c * w ^ ℓ) ^ ℓ) = m :=
  prop_3_1_lambda_ell_proof v ℓ c w n hc hn hℓn

/-- Proposition 3.1, first quadratic test (`p = 3`, `f_λ(X) = (1 + λ²) X⁴ + X + 1`): if `λ₁, λ₂` have
negative odd order and `c` has odd order, then `c z² = f_{λ₁}(X) f_{λ₂}(Y)` has no solution in `K`.
(The argument uses no hypothesis on the characteristic.) -/
theorem prop_3_1_test_p3 (c lam₁ lam₂ : K) (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0)
    (ho₁ : Odd n₁) (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m)
    (z X Y : K) : c * z ^ 2 ≠ fP3 lam₁ X * fP3 lam₂ Y :=
  prop_3_1_test_p3_proof v c lam₁ lam₂ n₁ n₂ m h₁ hn₁ ho₁ h₂ hn₂ ho₂ hc hm z X Y

/-- Proposition 3.1, second quadratic test (`p > 3`; the paper uses it for `p ≡ 2 mod 3`;
`f_λ(X) = -λ² X⁴/12 + λ X² + X + 1`): in characteristic `p ≥ 5`, if `λ₁, λ₂` have negative odd order and
`c` has odd order, then `c z² = f_{λ₁}(X) f_{λ₂}(Y)` has no solution in `K`. -/
theorem prop_3_1_test_p2mod3 (p : ℕ) [CharP K p] (hp : p.Prime) (hp5 : 5 ≤ p) (c lam₁ lam₂ : K)
    (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (ho₁ : Odd n₁) (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0)
    (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m) (z X Y : K) :
    c * z ^ 2 ≠ fP2mod3 lam₁ X * fP2mod3 lam₂ Y :=
  prop_3_1_test_p2mod3_proof v p hp hp5 c lam₁ lam₂ n₁ n₂ m h₁ hn₁ ho₁ h₂ hn₂ ho₂ hc hm z X Y

/-- Proposition 3.1, third quadratic test (`p ≡ 7 mod 12`, `f_λ(X) = λ² X^{p+1} + X^p + 2X + 1`), at one
place: the two equations `δ Y₁² = f_{λ₁}(X₁)` and `δ Y₂² = c f_{λ₂}(X₂)` are read in field extensions
`K₁, K₂` of `K` (field factors of the two étale algebras over the completion) whose valuations restrict to
`e₁ v` and `e₂ v` with `e₁, e₂` positive and odd. If `λ₁, λ₂` have negative odd order and `c` has odd
order, the two equations have no common solution. -/
theorem prop_3_1_test_p7mod12 (p : ℕ) [CharP K p] (hp : p.Prime) (hp7 : p % 12 = 7)
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra K K₁] [Algebra K K₂]
    (w₁ : AddValuation K₁ (WithTop ℤ)) (w₂ : AddValuation K₂ (WithTop ℤ)) (e₁ e₂ : ℤ)
    (he₁ : 0 < e₁) (hoe₁ : Odd e₁) (he₂ : 0 < e₂) (hoe₂ : Odd e₂)
    (hw₁ : ∀ (x : K) (k : ℤ), v x = k → w₁ (algebraMap K K₁ x) = ((e₁ * k : ℤ) : WithTop ℤ))
    (hw₂ : ∀ (x : K) (k : ℤ), v x = k → w₂ (algebraMap K K₂ x) = ((e₂ * k : ℤ) : WithTop ℤ))
    (c lam₁ lam₂ δ : K) (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (ho₁ : Odd n₁)
    (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m)
    (X₁ Y₁ : K₁) (X₂ Y₂ : K₂) :
    ¬ (algebraMap K K₁ δ * Y₁ ^ 2 = fP7mod12 p (algebraMap K K₁ lam₁) X₁ ∧
      algebraMap K K₂ δ * Y₂ ^ 2 = algebraMap K K₂ c * fP7mod12 p (algebraMap K K₂ lam₂) X₂) :=
  prop_3_1_test_p7mod12_proof v p hp hp7 w₁ w₂ e₁ e₂ he₁ hoe₁ he₂ hoe₂ hw₁ hw₂ c lam₁ lam₂ δ n₁ n₂ m h₁ hn₁ ho₁ h₂ hn₂ ho₂ hc hm X₁ Y₁ X₂ Y₂

/-- Proposition 3.1, fourth test (`p ≡ 1 mod 12`, `ℓ` a prime dividing `(p+1)/2`,
`f_λ(X) = λ X^{p+1} + X^p + 2X + 1`), at one place: the equations `δ Y₁^ℓ = f_{λ₁}(X₁)` and
`δ Y₂^ℓ = c² f_{λ₂}(X₂)` are read in field extensions `K₁, K₂` of `K` whose valuations restrict to `e₁ v`
and `e₂ v` with `e₁, e₂` positive and prime to `ℓ`. If `v(c) = m` with `ℓ ∤ m` and `λ₁, λ₂` have negative
order congruent to `m` modulo `ℓ`, the two equations have no common solution. -/
theorem prop_3_1_test_p1mod12 (p ℓ : ℕ) [CharP K p] (hp : p.Prime) (hp1 : p % 12 = 1)
    (hℓ : ℓ.Prime) (hℓp : ℓ ∣ (p + 1) / 2)
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra K K₁] [Algebra K K₂]
    (w₁ : AddValuation K₁ (WithTop ℤ)) (w₂ : AddValuation K₂ (WithTop ℤ)) (e₁ e₂ : ℤ)
    (he₁ : 0 < e₁) (hℓe₁ : ¬ (ℓ : ℤ) ∣ e₁) (he₂ : 0 < e₂) (hℓe₂ : ¬ (ℓ : ℤ) ∣ e₂)
    (hw₁ : ∀ (x : K) (k : ℤ), v x = k → w₁ (algebraMap K K₁ x) = ((e₁ * k : ℤ) : WithTop ℤ))
    (hw₂ : ∀ (x : K) (k : ℤ), v x = k → w₂ (algebraMap K K₂ x) = ((e₂ * k : ℤ) : WithTop ℤ))
    (c lam₁ lam₂ δ : K) (n₁ n₂ m : ℤ) (hc : v c = m) (hℓm : ¬ (ℓ : ℤ) ∣ m)
    (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (hm₁ : n₁ ≡ m [ZMOD ℓ])
    (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (hm₂ : n₂ ≡ m [ZMOD ℓ])
    (X₁ Y₁ : K₁) (X₂ Y₂ : K₂) :
    ¬ (algebraMap K K₁ δ * Y₁ ^ ℓ = fP1mod12 p (algebraMap K K₁ lam₁) X₁ ∧
      algebraMap K K₂ δ * Y₂ ^ ℓ =
        algebraMap K K₂ c ^ 2 * fP1mod12 p (algebraMap K K₂ lam₂) X₂) :=
  prop_3_1_test_p1mod12_proof v p ℓ hp hp1 hℓ hℓp w₁ w₂ e₁ e₂ he₁ hℓe₁ he₂ hℓe₂ hw₁ hw₂ c lam₁ lam₂ δ n₁ n₂ m hc hℓm h₁ hn₁ hm₁ h₂ hn₂ hm₂ X₁ Y₁ X₂ Y₂

/-- Proposition 3.1, fifth test (`p = 2`, `ℓ = 3`, `f_λ(X) = λ X³ + X² + 1`): if `v(c) = m` with `3 ∤ m` and
`λ₁, λ₂, λ₃` have negative order congruent to `m` modulo `3`, then the three equations
`δ y_i³ = c^{i-1} f_{λ_i}(x_i)` (`i = 1, 2, 3`) have no common solution in `K`.
(The argument uses no hypothesis on the characteristic.) -/
theorem prop_3_1_test_p2 (c δ : K) (lam : Fin 3 → K) (n : Fin 3 → ℤ) (m : ℤ) (hc : v c = m)
    (h3m : ¬ (3 : ℤ) ∣ m) (hl : ∀ i, v (lam i) = n i) (hn : ∀ i, n i < 0)
    (hnm : ∀ i, n i ≡ m [ZMOD 3]) (x y : Fin 3 → K) :
    ¬ ∀ i : Fin 3, δ * y i ^ 3 = c ^ (i : ℕ) * fP2 (lam i) (x i) :=
  prop_3_1_test_p2_proof v c δ lam n m hc h3m hl hn hnm x y

end Poles

section Counting

/-- Lemma 4.1, counting from the Riemann–Hurwitz bound. A map of degree `D > 0` is given on a finite set
`S` of points by `f : S → Y` with ramification indices `e ≥ 1`; every fibre over a point of `Ys` lies in
`S` and has total multiplicity `D`; and `∑ (e - 1) ≤ 2D + 2g - 2` (Riemann–Hurwitz). Then at least
`(|Ys| - H) D` points over `Ys` are unramified, `H = 4 + 4g`, and at most `(2 + 2g) D` points of `S` are
ramified. -/
theorem lem_4_1 {P Y : Type*} [DecidableEq Y] (g D : ℕ) (hD : 0 < D) (S : Finset P)
    (Ys : Finset Y) (f : P → Y) (e : P → ℕ) (he : ∀ x ∈ S, 1 ≤ e x)
    (hfib : ∀ y ∈ Ys, ∑ x ∈ S.filter (fun x => f x = y), e x = D)
    (hRH : ∑ x ∈ S, (e x - 1) ≤ 2 * D + 2 * g - 2) :
    ((Ys.card : ℤ) - (4 + 4 * g)) * D ≤ ((S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card : ℤ) ∧
      (S.filter (fun x => e x ≠ 1)).card ≤ (2 + 2 * g) * D :=
  lem_4_1_proof g D hD S Ys f e he hfib hRH

/-- Proposition 4.2, proof: `T^q - T` divides `P(T)^q - P(T)` in `𝔽_p[T]` for `q = p^s`. -/
theorem prop_4_2_poly (p s : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    (X ^ (p ^ s) - X : (ZMod p)[X]) ∣ P ^ (p ^ s) - P :=
  prop_4_2_poly_proof p s P

/-- Proposition 4.2, the final count: with `H = 4 + 4g` and `q ≥ Q ≥ 10H + 25`, the inequalities
`(Q - H) D_x ≤ (q + 1) D_u'` and `(q - H) D_u' ≤ (2 + 2g) D_x` cannot both hold for positive degrees. -/
theorem prop_4_2_count (g Q q Dx Du : ℕ) (hQ : 10 * (4 + 4 * g) + 25 ≤ Q) (hq : Q ≤ q)
    (hDx : 0 < Dx) (hDu : 0 < Du) (h₁ : (Q - (4 + 4 * g)) * Dx ≤ (q + 1) * Du)
    (h₂ : (q - (4 + 4 * g)) * Du ≤ (2 + 2 * g) * Dx) : False :=
  prop_4_2_count_proof g Q q Dx Du hQ hq hDx hDu h₁ h₂

/-- Proposition 4.3, the height estimate: with `H = 4 + 4g` and `M ≥ q ≥ Q ≥ 10H + 25`, from
`(Q - H) h(B) ≤ (q + 1) h(u)` and `p h(x) ≤ h(B) + h(u)` follows `h(x) ≤ M h(u)`. -/
theorem prop_4_3_height (g Q q M p hx hu hB : ℕ) (hQ : 10 * (4 + 4 * g) + 25 ≤ Q) (hqQ : Q ≤ q)
    (hqM : q ≤ M) (hp : 1 ≤ p) (h₁ : (Q - (4 + 4 * g)) * hB ≤ (q + 1) * hu)
    (h₂ : p * hx ≤ hB + hu) : hx ≤ M * hu :=
  prop_4_3_height_proof g Q q M p hx hu hB hQ hqQ hqM hp h₁ h₂

end Counting

section Evaluation

/-- Section 5.2: `T^B - T` divides `T^n - T^J` with `J = 1 + B + ⋯ + B^{n-1}` (`B ≥ 2`). -/
theorem sec_5_2_divides {R : Type*} [CommRing R] (B n : ℕ) (hB : 2 ≤ B) :
    (X ^ B - X : R[X]) ∣ X ^ n - X ^ (∑ i ∈ Finset.range n, B ^ i) :=
  sec_5_2_divides_proof B n hB

/-- Section 5.2, soundness of `Pow`: if `J (B - 1) = B^n - 1` and `b a^B = a b^{B^n}` with `b ≠ 0`, then
`ζ = a / b^J` satisfies `ζ^B = ζ`. -/
theorem sec_5_2_zeta {K : Type*} [Field K] (B n J : ℕ) (hB : 2 ≤ B) (hJ : J * (B - 1) = B ^ n - 1)
    (a b : K) (hb : b ≠ 0) (h : b * a ^ B = a * b ^ (B ^ n)) : (a / b ^ J) ^ B = a / b ^ J :=
  sec_5_2_zeta_proof B n J hB hJ a b hb h

/-- Section 5.3 (recalled from Fehm's Lemma 2.26): `∏ (1 + T^{β+λi})^{a_i} ≡ 1 + T^β f(T^λ)` modulo
`T^{2β}`, where `f(T) = ∑ a_i T^i`. -/
theorem sec_5_3_fstar_congr {R : Type*} [CommRing R] (β lam d : ℕ) (a : ℕ → ℕ) :
    (X ^ (2 * β) : R[X]) ∣ (∏ i ∈ Finset.range d, (1 + X ^ (β + lam * i)) ^ a i) -
      (1 + X ^ β * ∑ i ∈ Finset.range d, (a i : R[X]) * X ^ (lam * i)) :=
  sec_5_3_fstar_congr_proof β lam d a

/-- Section 5.3: if `p^{e_i} ≡ c_i mod M`, then `(1 + T)^N ≡ ∏ (1 + T^{c_i})^{a_i}` modulo `T^M - 1` in
`𝔽_p[T]`, with `N = ∑ a_i p^{e_i}`. -/
theorem sec_5_3_fstar_power (p : ℕ) [Fact p.Prime] (M d : ℕ) (a ex c : ℕ → ℕ)
    (hc : ∀ i ∈ Finset.range d, p ^ ex i ≡ c i [MOD M]) :
    (X ^ M - 1 : (ZMod p)[X]) ∣ (1 + X) ^ (∑ i ∈ Finset.range d, a i * p ^ ex i) -
      ∏ i ∈ Finset.range d, (1 + X ^ c i) ^ a i :=
  sec_5_3_fstar_power_proof p M d a ex c hc

/-- Section 5.3, odd `p` (`ρ = 2`): `v₂((p²)^{2^a} - 1) = v₂(p² - 1) + a`. -/
theorem sec_5_3_lte_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    padicValNat 2 ((p ^ 2) ^ (2 ^ a) - 1) = padicValNat 2 (p ^ 2 - 1) + a :=
  sec_5_3_lte_odd_proof p hp hp2 a

/-- Section 5.3, `p = 2` (`ρ = 3`): `v₃(4^{3^a} - 1) = 1 + a`. -/
theorem sec_5_3_lte_two (a : ℕ) : padicValNat 3 (4 ^ (3 ^ a) - 1) = 1 + a :=
  sec_5_3_lte_two_proof a

/-- Section 5.3, odd `p` (`ρ = 2`, `λ = 2^{v₂(p²-1)}`): the powers of `p²` fill the residues congruent to
`1` modulo `λ`, modulo every power of `2`. -/
theorem sec_5_3_units_fill_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j x : ℕ)
    (hx : x ≡ 1 [MOD 2 ^ padicValNat 2 (p ^ 2 - 1)]) :
    ∃ e : ℕ, (p ^ 2) ^ e ≡ x [MOD 2 ^ j] :=
  sec_5_3_units_fill_odd_proof p hp hp2 j x hx

/-- Section 5.3, `p = 2` (`ρ = 3`, `λ = 3`): the powers of `4` fill the residues congruent to `1` modulo
`3`, modulo every power of `3`. -/
theorem sec_5_3_units_fill_two (j x : ℕ) (hx : x ≡ 1 [MOD 3]) :
    ∃ e : ℕ, 4 ^ e ≡ x [MOD 3 ^ j] :=
  sec_5_3_units_fill_two_proof j x hx

/-- Proposition 5.2, proof: for monic `G` of degree `D₀ ≥ 1`, every polynomial has an expansion
`f(T) = ∑_{j < D₀} T^j f_j(G(T))`. -/
theorem prop_5_2_expansion {R : Type*} [CommRing R] (G : R[X]) (hG : G.Monic)
    (hdeg : 0 < G.natDegree) (f : R[X]) :
    ∃ F : ℕ → R[X], f = ∑ j ∈ Finset.range G.natDegree, X ^ j * (F j).comp G :=
  prop_5_2_expansion_proof G hG hdeg f

end Evaluation

section Reductions

/-- Theorem A, the conclusion for curves (also Corollary 6.6 (1) for transcendence degree one): an
existential formula `φ(x, u)` passes up the field embeddings `F → L → L'`. If it defines `𝔽_p[u]` in the
overfield `L'` (soundness, from Proposition 5.2 over an algebraically closed constant field) and holds
at `(P(r), r)` for every `P ∈ 𝔽_p[T]` in a subfield `F` with `r ↦ u` (completeness, witnesses in
`𝔽_p(u)`), then it defines `𝔽_p[u]` in `L`. -/
theorem thm_A_transfer (p : ℕ) [Fact p.Prime] {F L L' : Type*} [Field F] [Field L] [Field L']
    [Ring.CompatibleRing F] [Ring.CompatibleRing L] [Ring.CompatibleRing L']
    [Algebra (ZMod p) F] [Algebra (ZMod p) L] [Algebra (ZMod p) L']
    (φ : Language.ring.Formula (Fin 2)) (hφ : φ.IsExistential) (j : F →+* L) (ι : L →+* L')
    (r : F) (u : L) (hr : j r = u)
    (hsound : ∀ x : L', φ.Realize ![x, ι u] → x ∈ Set.range (aeval (R := ZMod p) (ι u)))
    (hcomplete : ∀ P : (ZMod p)[X], φ.Realize ![aeval r P, r]) (x : L) :
    φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u) :=
  thm_A_transfer_proof p φ hφ j ι r u hr hsound hcomplete x

/-- Section 6.1 (also Section 6.2): if every element of `L` algebraic over `𝔽_p` satisfies `x^q = x`
(as when the constant field is `𝔽_q`), then `u^q ≠ u` exactly when `u` is transcendental over `𝔽_p`. -/
theorem sec_6_1_transcendental_iff (p q : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] (hq : 2 ≤ q) (hconst : ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x)
    (u : L) : u ^ q ≠ u ↔ Transcendental (ZMod p) u :=
  sec_6_1_transcendental_iff_proof p q hq hconst u

/-- Section 6.1, the reduction (also Corollary 6.6 (2)): for `u` transcendental over `𝔽_p`, a system of
polynomial equations with coefficients in `ℤ[T]` has a solution in `𝔽_p[T]` if and only if it has a
solution in `L` whose coordinates lie in `𝔽_p[u]`, with `T` read as `u`. -/
theorem sec_6_1_reduction (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (u : L) (hu : Transcendental (ZMod p) u) {n k : ℕ}
    (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)) :
    (∃ y : Fin n → (ZMod p)[X],
        ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
      (∃ z : Fin n → L, (∀ j, z j ∈ Set.range (aeval (R := ZMod p) u)) ∧
        ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) :=
  sec_6_1_reduction_proof p u hu E

/-- Section 6.1, proof of Corollary B: an infinite field that is finitely generated over `𝔽_p` contains an
element transcendental over `𝔽_p` (a finitely generated algebraic extension of `𝔽_p` is finite). -/
theorem cor_B_exists_transcendental (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    [Infinite L] (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤) :
    ∃ u : L, Transcendental (ZMod p) u :=
  cor_B_exists_transcendental_proof p hfg

/-- Corollary B in characteristic `p`, the reduction of Section 6.1, given Theorem A′: suppose every element of
`L` algebraic over `𝔽_p` satisfies `x^q = x` (as when the constant field is `𝔽_q`), `L` has an element transcendental
over `𝔽_p`, and `φ(x, u)` defines `𝔽_p[u]` in `L` for every `u` transcendental over `𝔽_p` (Theorem A′). Then a
system of polynomial equations with coefficients in `ℤ[T]` has a solution in `𝔽_p[T]` if and only if the
parameter-free statement `∃ u z, u^q ≠ u ∧ φ(z_j, u) for all j ∧ E(z, u) = 0` holds in `L`. -/
theorem cor_B_reduction (p q : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Ring.CompatibleRing L]
    [Algebra (ZMod p) L] (hq : 2 ≤ q) (hconst : ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x)
    (hL : ∃ u : L, Transcendental (ZMod p) u) (φ : Language.ring.Formula (Fin 2))
    (hA : ∀ x u : L, Transcendental (ZMod p) u →
      (φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u)))
    {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)) :
    (∃ y : Fin n → (ZMod p)[X],
        ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
      (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, φ.Realize ![z j, u]) ∧
        ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) :=
  cor_B_reduction_proof p q hq hconst hL φ hA E

/-- Section 6.1, proof of Corollary B: the algebraic constant field of a field finitely generated over `𝔽_p` is
finite; so there is `q ≥ 2` with `x^q = x` for every element `x` algebraic over `𝔽_p`. -/
theorem cor_B_constants_finite (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x :=
  cor_B_constants_finite_proof p hfg

/-- Corollary B in characteristic `p`, the reduction of Section 6.1, given Theorem A′, for every infinite field `L`
finitely generated over `𝔽_p`: given a formula `φ(x, u)` defining `𝔽_p[u]` in `L` uniformly for every `u`
transcendental over `𝔽_p`, one exponent `q` works for every polynomial system: a system of polynomial equations with
coefficients in `ℤ[T]` has a solution in `𝔽_p[T]` if and only if
`∃ u z, u^q ≠ u ∧ φ(z_j, u) for all j ∧ E(z, u) = 0` holds in `L`. -/
theorem cor_B_reduction_fg (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Ring.CompatibleRing L]
    [Algebra (ZMod p) L] [Infinite L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤)
    (φ : Language.ring.Formula (Fin 2))
    (hA : ∀ x u : L, Transcendental (ZMod p) u →
      (φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u))) :
    ∃ q : ℕ, ∀ {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)),
      (∃ y : Fin n → (ZMod p)[X],
          ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
        (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, φ.Realize ![z j, u]) ∧
          ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) :=
  cor_B_reduction_fg_proof p hfg φ hA

/-- Theorem 6.4, definable sets are stable: a set defined in `K` by an existential formula of the
language of rings without parameters is mapped into itself by every field endomorphism of `K`. -/
theorem thm_6_4_stable {K : Type*} [Field K] [Ring.CompatibleRing K] {m : ℕ}
    (φ : Language.ring.Formula (Fin m)) (hφ : φ.IsExistential) (σ : K →+* K) (z : Fin m → K)
    (hz : φ.Realize z) : φ.Realize (σ ∘ z) :=
  thm_6_4_stable_proof φ hφ σ z hz

/-- Theorem 6.4 (2), proof (the embedding `σ`): let `K` be generated over `𝔽_p` by `t` and `a`, with `t`
transcendental over `𝔽_p` and `m(t, a) = 0` for a polynomial `m(T, Y)` with coefficients in `𝔽_p[T]` that is
irreducible over `𝔽_p(T)`. If `u` is transcendental over `𝔽_p` and `m(u, b) = 0` in a field `L` of characteristic `p`,
then `t ↦ u`, `a ↦ b` extends to a field homomorphism `σ : K → L`. (The paper uses `L = K`.) -/
theorem thm_6_4_embedding (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] (t a : K) (ht : Transcendental (ZMod p) t)
    (hgen : IntermediateField.adjoin (ZMod p) ({t, a} : Set K) = ⊤)
    (m : Polynomial (Polynomial (ZMod p)))
    (hirr : Irreducible (m.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))))
    (hma : (m.map (aeval t).toRingHom).eval a = 0) (u b : L) (hu : Transcendental (ZMod p) u)
    (hmb : (m.map (aeval u).toRingHom).eval b = 0) :
    ∃ σ : K →+* L, σ t = u ∧ σ a = b :=
  thm_6_4_embedding_proof p t a ht hgen m hirr hma u b hu hmb

/-- Corollary 6.6 (2), proof: if `v(u) = k ≠ 0` and `m > |k|`, then `h₁^m - u h₂^m = 0` exactly when
`h₁ = h₂ = 0`. -/
theorem cor_6_6_pair {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ)) (u : L) (k : ℤ)
    (hu : v u = k) (hk : k ≠ 0) (m : ℕ) (hm : |k| < m) (h₁ h₂ : L) :
    h₁ ^ m - u * h₂ ^ m = 0 ↔ h₁ = 0 ∧ h₂ = 0 :=
  cor_6_6_pair_proof v u k hu hk m hm h₁ h₂

/-- Corollary 6.6 (2), proof, iterated over the conjuncts: under the same hypotheses, the iterated
pairing of a list vanishes exactly when every entry vanishes. -/
theorem cor_6_6_system {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ)) (u : L) (k : ℤ)
    (hu : v u = k) (hk : k ≠ 0) (m : ℕ) (hm : |k| < m) (hs : List L) :
    pairCombine u m hs = 0 ↔ ∀ h ∈ hs, h = 0 :=
  cor_6_6_system_proof v u k hu hk m hm hs

/-- Corollary 6.6 (2), proof, without a chosen valuation: for `L` finitely generated over a field `F` and `u ∈ L`
transcendental over `F`, there is `m ≥ 1` such that `h₁^m - u h₂^m = 0` exactly when `h₁ = h₂ = 0` (the paper takes
`m > |v(u)|` for a discrete valuation `v` of `L`, trivial on `F`, with `v(u) ≠ 0`). -/
theorem cor_6_6_pair_fg {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) (u : L)
    (hu : Transcendental F u) :
    ∃ m : ℕ, 0 < m ∧ ∀ h₁ h₂ : L, h₁ ^ m - u * h₂ ^ m = 0 ↔ h₁ = 0 ∧ h₂ = 0 :=
  cor_6_6_pair_fg_proof hfg u hu

/-- Corollary 6.6 (2), proof, iterated over the conjuncts, without a chosen valuation: under the hypotheses of
`cor_6_6_pair_fg`, there is `m ≥ 1` such that the iterated pairing of any list vanishes exactly when every entry
vanishes. -/
theorem cor_6_6_system_fg {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) (u : L)
    (hu : Transcendental F u) :
    ∃ m : ℕ, 0 < m ∧ ∀ hs : List L, pairCombine u m hs = 0 ↔ ∀ h ∈ hs, h = 0 :=
  cor_6_6_system_fg_proof hfg u hu

/-- Corollary 6.6 (2), proof, the single equation: for `L` finitely generated over `F` and `u ∈ L` transcendental over
`F`, there is one `m ≥ 1` (depending only on `L` and `u`) such that for every finite list `S` of polynomials in `n`
variables with coefficients in `ℤ[T]`, the explicit polynomial `P₁^m - T (P₂^m - T (⋯)^m)^m` with coefficients in
`ℤ[T]` vanishes at a point of `L^n` (with `T` read as `u`) exactly when every member of `S` vanishes there. -/
theorem cor_6_6_single_equation {F L : Type*} [Field F] [Field L] [Algebra F L] (u : L)
    (hu : Transcendental F u) (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (S : List (MvPolynomial (Fin n) (Polynomial ℤ))) (z : Fin n → L),
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z
          (S.foldr (fun P Q => P ^ m - MvPolynomial.C Polynomial.X * Q ^ m) 0) = 0 ↔
        ∀ P ∈ S, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z P = 0 :=
  cor_6_6_polynomial_proof u hu hfg

/-- Corollary 6.6 (1) (Theorem D, definability) by the base-change argument of Remark 6.3, given the curve case: let
`φ g` (`g ∈ ℕ`) be existential formulas of the language of rings such that
* (`hrat`, the witness clause of Theorem A in the rational function field) `φ g` holds at `(P(T), T)` in `𝔽_p(T)` for
  every `g` and every `P ∈ 𝔽_p[T]`;
* (`hcurve`, the soundness of Theorem A over algebraically closed constants) for every algebraically closed field `D`
  and every field `K` finite over `D(t)` for some `t` transcendental over `D`, there is `g₀` such that for all
  `g ≥ g₀`, `φ g` holds at `(x, u)` in `K` with `u` transcendental over `D` only if `x ∈ 𝔽_p[u]`.
Then for every field `L` finitely generated over a field `F` of characteristic `p` there is `G` such that for all
`g ≥ G`, `φ g` defines `𝔽_p[u]` in `L` for every `u ∈ L` transcendental over `F`. -/
theorem cor_6_6_uniform (p : ℕ) [Fact p.Prime] {F : Type*} {L : Type w}
    [Field F] [Field L] [Algebra F L] [Algebra (ZMod p) F] [Algebra (ZMod p) L]
    [IsScalarTower (ZMod p) F L] [Ring.CompatibleRing L]
    [Ring.CompatibleRing (RatFunc (ZMod p))]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤)
    (φ : ℕ → Language.ring.Formula (Fin 2)) (hex : ∀ g, (φ g).IsExistential)
    (hrat : ∀ g : ℕ, ∀ P : (ZMod p)[X],
      (φ g).Realize ![aeval (RatFunc.X : RatFunc (ZMod p)) P, RatFunc.X])
    (hcurve : ∀ (D K : Type w) [Field D] [Field K] [Algebra D K] [IsAlgClosed D]
      [Algebra (ZMod p) K] [Ring.CompatibleRing K],
      (∃ t : K, Transcendental D t ∧ Module.Finite (IntermediateField.adjoin D {t}) K) →
      ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ x u : K, Transcendental D u →
        (φ g).Realize ![x, u] → x ∈ Set.range (aeval (R := ZMod p) u)) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ x u : L, Transcendental F u →
      ((φ g).Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u)) :=
  cor_6_6_uniform_proof p hfg φ hex hrat hcurve

/-- Corollary B in characteristic `p`, from the curve case: with `φ g`, `hrat` and `hcurve` as in `cor_6_6_uniform`,
for every infinite field `L` finitely generated over `𝔽_p` there are `g` and `q` such that every system of polynomial
equations with coefficients in `ℤ[T]` has a solution in `𝔽_p[T]` if and only if
`∃ u z, u^q ≠ u ∧ φ g (z_j, u) for all j ∧ E(z, u) = 0` holds in `L`. -/
theorem cor_B_reduction_of_curves (p : ℕ) [Fact p.Prime] {L : Type w} [Field L] [Algebra (ZMod p) L]
    [Ring.CompatibleRing L] [Ring.CompatibleRing (RatFunc (ZMod p))] [Infinite L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤)
    (φ : ℕ → Language.ring.Formula (Fin 2)) (hex : ∀ g, (φ g).IsExistential)
    (hrat : ∀ g : ℕ, ∀ P : (ZMod p)[X],
      (φ g).Realize ![aeval (RatFunc.X : RatFunc (ZMod p)) P, RatFunc.X])
    (hcurve : ∀ (D K : Type w) [Field D] [Field K] [Algebra D K] [IsAlgClosed D]
      [Algebra (ZMod p) K] [Ring.CompatibleRing K],
      (∃ t : K, Transcendental D t ∧ Module.Finite (IntermediateField.adjoin D {t}) K) →
      ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ x u : K, Transcendental D u →
        (φ g).Realize ![x, u] → x ∈ Set.range (aeval (R := ZMod p) u)) :
    ∃ g q : ℕ, ∀ {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)),
      (∃ y : Fin n → (ZMod p)[X],
          ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
        (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, (φ g).Realize ![z j, u]) ∧
          ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) :=
  cor_B_reduction_of_curves_proof p hfg φ hex hrat hcurve

end Reductions

end H10FunctionFields
