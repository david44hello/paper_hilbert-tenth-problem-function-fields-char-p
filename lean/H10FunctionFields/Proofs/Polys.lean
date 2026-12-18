-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.ModEq

/-!
# Polynomial congruences

* Over `𝔽_p`, `T^q - T` divides `P(T)^q - P(T)` for `q = p^s`.
* `T^B - T` divides `T^n - T^J` with `J = 1 + B + ⋯ + B^{n-1}`.
* If `J (B - 1) = B^n - 1` and `b a^B = a b^{B^n}` with `b ≠ 0`, then `ζ = a / b^J` satisfies `ζ^B = ζ`.
* `∏ (1 + T^{β+λi})^{a_i} ≡ 1 + T^β ∑ a_i T^{λi}` modulo `T^{2β}`.
* Over `𝔽_p`, `(1 + T)^{∑ a_i p^{e_i}} ≡ ∏ (1 + T^{c_i})^{a_i}` modulo `T^M - 1` when `p^{e_i} ≡ c_i mod M`.
-/

@[expose] public section

namespace H10FunctionFields

open Polynomial

/-! ### Frobenius on `𝔽_p[T]` -/

/-- In `𝔽_p[T]`, the `p^s`-th power of `P` is `P(T^(p^s))`. -/
theorem h4_pow_eq_expand (p s : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    P ^ (p ^ s) = expand (ZMod p) (p ^ s) P := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ' p s, pow_mul', ih, ← ZMod.expand_card, ← expand_mul]

/-- `T^q - T` divides `P(T)^q - P(T)` in `𝔽_p[T]` for `q = p^s`: the left side of
`P(T)^q - P(T) = P(T^q) - P(T)` is divisible by `T^q - T` since `a - b ∣ P(a) - P(b)`. -/
theorem prop_4_2_poly_proof (p s : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    (X ^ (p ^ s) - X : (ZMod p)[X]) ∣ P ^ (p ^ s) - P := by
  have h := sub_dvd_eval_sub (X ^ (p ^ s) : (ZMod p)[X]) X (P.map C)
  rwa [eval_map, eval_map, eval₂_C_X, ← coe_expand, ← h4_pow_eq_expand] at h

/-! ### The exponent `J = 1 + B + ⋯ + B^{n-1}` -/

/-- `T^B - T` divides `T^n - T^J` with `J = ∑_{i<n} B^i`. Induction on `n` using
`J_{n+1} = B J_n + 1` and `T^(B J) ≡ T^J` modulo `T^B - T`. -/
theorem sec_5_2_divides_proof {R : Type*} [CommRing R] (B n : ℕ) (hB : 2 ≤ B) :
    (X ^ B - X : R[X]) ∣ X ^ n - X ^ (∑ i ∈ Finset.range n, B ^ i) := by
  -- The divisibility holds for every `B`; the hypothesis `2 ≤ B` is not needed.
  have _ := hB
  induction n with
  | zero => simp
  | succ n ih =>
    have hJ : ∑ i ∈ Finset.range (n + 1), B ^ i = B * (∑ i ∈ Finset.range n, B ^ i) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ']
    rw [hJ]
    have h1 : (X ^ B - X : R[X]) ∣ (X ^ B) ^ (∑ i ∈ Finset.range n, B ^ i) -
        X ^ (∑ i ∈ Finset.range n, B ^ i) := sub_dvd_pow_sub_pow _ _ _
    have key : (X : R[X]) ^ (n + 1) - X ^ (B * (∑ i ∈ Finset.range n, B ^ i) + 1) =
        X * (X ^ n - X ^ (∑ i ∈ Finset.range n, B ^ i)) -
          X * ((X ^ B) ^ (∑ i ∈ Finset.range n, B ^ i) - X ^ (∑ i ∈ Finset.range n, B ^ i)) := by
      ring
    rw [key]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right h1 _)

/-- If `J (B - 1) = B^n - 1` and `b a^B = a b^{B^n}` with `b ≠ 0`, then `ζ = a / b^J` satisfies
`ζ^B = ζ`: indeed `J B + 1 = B^n + J`, so `a^B b^J b = a b^{B^n + J} = a (b^J)^B b`. -/
theorem sec_5_2_zeta_proof {K : Type*} [Field K] (B n J : ℕ) (hB : 2 ≤ B)
    (hJ : J * (B - 1) = B ^ n - 1)
    (a b : K) (hb : b ≠ 0) (h : b * a ^ B = a * b ^ (B ^ n)) : (a / b ^ J) ^ B = a / b ^ J := by
  have hexp : J * B + 1 = B ^ n + J := by
    obtain ⟨k, rfl⟩ : ∃ k, B = k + 2 := ⟨B - 2, by omega⟩
    have hpos : 1 ≤ (k + 2) ^ n := Nat.one_le_pow _ _ (by omega)
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk] at hJ
    have hsplit : J * (k + 2) = J * (k + 1) + J := by ring
    omega
  have hbJ : b ^ J ≠ 0 := pow_ne_zero _ hb
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ hbJ) hbJ]
  apply mul_right_cancel₀ hb
  calc a ^ B * b ^ J * b = (b * a ^ B) * b ^ J := by ring
    _ = a * b ^ (B ^ n) * b ^ J := by rw [h]
    _ = a * b ^ (J * B + 1) := by rw [hexp]; ring
    _ = a * (b ^ J) ^ B * b := by ring

/-! ### Products of binomials modulo `T^{2β}` -/

/-- `Y^2` divides `(1 + Y)^m - 1 - m Y`. -/
theorem h4_one_add_pow_sub {R : Type*} [CommRing R] (Y : R) (m : ℕ) :
    Y ^ 2 ∣ (1 + Y) ^ m - 1 - (m : R) * Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(1 + Y) * Q + m, ?_⟩
    push_cast
    linear_combination (1 + Y) * hQ

/-- `∏ (1 + T^{β+λi})^{a_i} ≡ 1 + T^β ∑ a_i T^{λi}` modulo `T^{2β}`. -/
theorem sec_5_3_fstar_congr_proof {R : Type*} [CommRing R] (β lam d : ℕ) (a : ℕ → ℕ) :
    (X ^ (2 * β) : R[X]) ∣ (∏ i ∈ Finset.range d, (1 + X ^ (β + lam * i)) ^ a i) -
      (1 + X ^ β * ∑ i ∈ Finset.range d, (a i : R[X]) * X ^ (lam * i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨Rr, hR⟩ := h4_one_add_pow_sub (X ^ (β + lam * d) : R[X]) (a d)
    set P := ∏ i ∈ Finset.range d, (1 + (X : R[X]) ^ (β + lam * i)) ^ a i
    set S := ∑ i ∈ Finset.range d, (a i : R[X]) * X ^ (lam * i)
    refine ⟨Q * (1 + X ^ (β + lam * d)) ^ a d + (1 + X ^ β * S) * Rr * X ^ (2 * (lam * d)) +
      S * (a d : R[X]) * X ^ (lam * d), ?_⟩
    linear_combination (1 + X ^ (β + lam * d)) ^ a d * hQ + (1 + X ^ β * S) * hR

/-! ### Powers of `1 + T` modulo `T^M - 1` in characteristic `p` -/

/-- If `m ∣ f i - g i` for every `i < d`, then `m ∣ ∏ f - ∏ g`. -/
theorem h4_prod_sub_dvd {R : Type*} [CommRing R] (m : R) (d : ℕ) (f g : ℕ → R)
    (h : ∀ i ∈ Finset.range d, m ∣ f i - g i) :
    m ∣ (∏ i ∈ Finset.range d, f i) - ∏ i ∈ Finset.range d, g i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 := ih fun i hi => h i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
    have h2 := h d (Finset.mem_range.2 (by omega))
    have key : (∏ i ∈ Finset.range d, f i) * f d - (∏ i ∈ Finset.range d, g i) * g d =
        ((∏ i ∈ Finset.range d, f i) - ∏ i ∈ Finset.range d, g i) * f d +
          (∏ i ∈ Finset.range d, g i) * (f d - g d) := by
      ring
    rw [key]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

/-- `T^M - 1` divides `T^u - T^(u mod M)`. -/
theorem h4_X_pow_sub_X_pow_mod {R : Type*} [CommRing R] (M u : ℕ) :
    (X ^ M - 1 : R[X]) ∣ X ^ u - X ^ (u % M) := by
  have h := pow_one_sub_dvd_pow_mul_sub_one (X : R[X]) M (u / M)
  have key : (X : R[X]) ^ (M * (u / M) + u % M) - X ^ (u % M) =
      X ^ (u % M) * (X ^ (M * (u / M)) - 1) := by
    ring
  rw [Nat.div_add_mod] at key
  rw [key]
  exact dvd_mul_of_dvd_right h _

/-- `T^M - 1` divides `T^u - T^v` when `u ≡ v mod M`. -/
theorem h4_X_pow_sub_X_pow_of_modEq {R : Type*} [CommRing R] (M u v : ℕ) (h : u ≡ v [MOD M]) :
    (X ^ M - 1 : R[X]) ∣ X ^ u - X ^ v := by
  have hu := h4_X_pow_sub_X_pow_mod (R := R) M u
  have hv := h4_X_pow_sub_X_pow_mod (R := R) M v
  have hmod : u % M = v % M := h
  rw [hmod] at hu
  have key : (X : R[X]) ^ u - X ^ v = (X ^ u - X ^ (v % M)) - (X ^ v - X ^ (v % M)) := by ring
  rw [key]
  exact dvd_sub hu hv

/-- In `𝔽_p[T]`, if `p^{e_i} ≡ c_i mod M` then `(1 + T)^{∑ a_i p^{e_i}} ≡ ∏ (1 + T^{c_i})^{a_i}`
modulo `T^M - 1`, since `(1 + T)^{p^e} = 1 + T^{p^e}`. -/
theorem sec_5_3_fstar_power_proof (p : ℕ) [Fact p.Prime] (M d : ℕ) (a ex c : ℕ → ℕ)
    (hc : ∀ i ∈ Finset.range d, p ^ ex i ≡ c i [MOD M]) :
    (X ^ M - 1 : (ZMod p)[X]) ∣ (1 + X) ^ (∑ i ∈ Finset.range d, a i * p ^ ex i) -
      ∏ i ∈ Finset.range d, (1 + X ^ c i) ^ a i := by
  have hprod : ((1 : (ZMod p)[X]) + X) ^ (∑ i ∈ Finset.range d, a i * p ^ ex i) =
      ∏ i ∈ Finset.range d, (1 + X ^ (p ^ ex i)) ^ a i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm (a i), pow_mul, add_pow_char_pow, one_pow]
  rw [hprod]
  refine h4_prod_sub_dvd _ d _ _ fun i hi => ?_
  have h1 := h4_X_pow_sub_X_pow_of_modEq (R := ZMod p) M _ _ (hc i hi)
  have h2 : (X ^ M - 1 : (ZMod p)[X]) ∣ (1 + X ^ (p ^ ex i)) - (1 + X ^ c i) := by
    rw [add_sub_add_left_eq_sub]
    exact h1
  exact dvd_trans h2 (sub_dvd_pow_sub_pow _ _ _)

end H10FunctionFields
