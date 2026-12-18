-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Lifting the exponent, and expansions in powers of a monic polynomial

* For an odd prime `p`, `v₂((p²)^{2^a} - 1) = v₂(p² - 1) + a`.
* `v₃(4^{3^a} - 1) = 1 + a`.
* For a monic `G` of degree `D ≥ 1`, every polynomial `f` can be written as
  `f = ∑_{j < D} X^j · F_j(G)`.
-/

@[expose] public section

namespace H10FunctionFields

open Polynomial

/-- For an odd natural number `p`, `p² + 1 ≡ 2 (mod 4)`, so `v₂(p² + 1) = 1`. -/
theorem h5_padicValNat_two_sq_add_one (p : ℕ) (hodd : ¬ 2 ∣ p) :
    padicValNat 2 (p ^ 2 + 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hsplit : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  rw [hsplit, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd (by omega)]

/-- Lifting the exponent at `2`: for an odd prime `p`, `v₂((p²)^{2^a} - 1) = v₂(p² - 1) + a`. -/
theorem sec_5_3_lte_odd_proof (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    padicValNat 2 ((p ^ 2) ^ (2 ^ a) - 1) = padicValNat 2 (p ^ 2 - 1) + a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hodd : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hodd2 : ¬ 2 ∣ p ^ 2 := fun h => hodd (Nat.prime_two.dvd_of_dvd_pow h)
  have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have hne : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have heven : Even ((2 : ℕ) ^ a) := (Nat.even_pow' ha.ne').mpr even_two
  have key := padicValNat.pow_two_sub_one h1 hodd2 hne heven
  rw [h5_padicValNat_two_sq_add_one p hodd, padicValNat.prime_pow] at key
  omega

/-- Lifting the exponent at `3`: `v₃(4^{3^a} - 1) = 1 + a`. -/
theorem sec_5_3_lte_two_proof (a : ℕ) : padicValNat 3 (4 ^ (3 ^ a) - 1) = 1 + a := by
  have key := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (n := 3 ^ a) (pow_ne_zero _ (by norm_num))
  rw [one_pow, padicValNat.prime_pow] at key
  rw [key]
  norm_num [padicValNat.self]

/-- A polynomial of degree below `natDegree G` is its own expansion, with constant coefficients. -/
theorem h5_expansion_of_lt {R : Type*} [CommRing R] (G r : R[X]) (hr : r.natDegree < G.natDegree) :
    r = ∑ j ∈ Finset.range G.natDegree, X ^ j * (C (r.coeff j)).comp G := by
  conv_lhs => rw [as_sum_range' r G.natDegree hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C_comp, mul_comm, C_mul_X_pow_eq_monomial]

/-- One division step: if `q = ∑ X^j F_j(G)`, then `r + G q = ∑ X^j (C r_j + X F_j)(G)`. -/
theorem h5_expansion_step {R : Type*} [CommRing R] (G r q : R[X]) (F : ℕ → R[X])
    (hr : r = ∑ j ∈ Finset.range G.natDegree, X ^ j * (C (r.coeff j)).comp G)
    (hq : q = ∑ j ∈ Finset.range G.natDegree, X ^ j * (F j).comp G) :
    r + G * q = ∑ j ∈ Finset.range G.natDegree,
      X ^ j * (C (r.coeff j) + X * F j).comp G := by
  have hterm : ∀ j, X ^ j * (C (r.coeff j) + X * F j).comp G =
      X ^ j * (C (r.coeff j)).comp G + G * (X ^ j * (F j).comp G) := by
    intro j
    rw [add_comp, mul_comp, X_comp]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hr, ← hq]

/-- For monic `G` of degree `D ≥ 1`, every polynomial has an expansion `f = ∑_{j < D} X^j F_j(G)`. -/
theorem prop_5_2_expansion_proof {R : Type*} [CommRing R] (G : R[X]) (hG : G.Monic)
    (hdeg : 0 < G.natDegree) (f : R[X]) :
    ∃ F : ℕ → R[X], f = ∑ j ∈ Finset.range G.natDegree, X ^ j * (F j).comp G := by
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hlt : f.natDegree < G.natDegree
    · exact ⟨fun j => C (f.coeff j), h5_expansion_of_lt G f hlt⟩
    · have hq : (f /ₘ G).natDegree < n := by
        rw [natDegree_divByMonic f hG]
        omega
      obtain ⟨F, hF⟩ := ih _ hq (f /ₘ G) rfl
      have hG1 : G ≠ 1 := by
        rintro rfl
        simp at hdeg
      have hr := h5_expansion_of_lt G (f %ₘ G) (natDegree_modByMonic_lt f hG hG1)
      refine ⟨fun j => C ((f %ₘ G).coeff j) + X * F j, ?_⟩
      conv_lhs => rw [← modByMonic_add_div f G]
      exact h5_expansion_step G (f %ₘ G) (f /ₘ G) F hr hF

end H10FunctionFields
