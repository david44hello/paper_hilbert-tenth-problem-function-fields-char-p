-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Defs.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod

/-!
# Reductions

* An element `u` of a field whose algebraic elements over `𝔽_p` all satisfy `x^q = x` is
  transcendental exactly when `u^q ≠ u`.
* For transcendental `u`, solvability of a polynomial system over `𝔽_p[T]` is the same as solvability
  in `𝔽_p[u]`, via the injective evaluation map `T ↦ u`.
* If `v(u) = k ≠ 0` and `m > |k|`, then `h₁^m - u h₂^m = 0` forces `h₁ = h₂ = 0`; iterating, the
  pairing `pairCombine u m` of a list vanishes exactly when every entry vanishes.
-/

@[expose] public section

namespace H10FunctionFields

open Polynomial

/-- `u^q ≠ u` iff `u` is transcendental over `𝔽_p`, when algebraic elements satisfy `x^q = x`. -/
theorem sec_6_1_transcendental_iff_proof (p q : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] (hq : 2 ≤ q) (hconst : ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x)
    (u : L) : u ^ q ≠ u ↔ Transcendental (ZMod p) u := by
  constructor
  · intro hne halg
    exact hne (hconst u halg)
  · intro htr heq
    apply htr
    have hmonic : (X ^ q - X : (ZMod p)[X]).Monic := by
      apply monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast (by omega : 1 < q)
    refine ⟨X ^ q - X, hmonic.ne_zero, ?_⟩
    simp [heq]

/-- Evaluating an integer polynomial at `u` factors through reduction mod `p` followed by `aeval u`. -/
theorem h6_aeval_comp_map (p : ℕ) {L : Type*} [Field L] [Algebra (ZMod p) L] (u : L) :
    (aeval (R := ZMod p) u).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      Polynomial.eval₂RingHom (Int.castRingHom L) u := by
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · simp

/-- Applying `aeval u` to an evaluation over `𝔽_p[T]` gives the evaluation over `ℤ[T]` at `T = u`. -/
theorem h6_aeval_eval₂ (p : ℕ) {L : Type*} [Field L] [Algebra (ZMod p) L] (u : L) {n : ℕ}
    (y : Fin n → (ZMod p)[X]) (P : MvPolynomial (Fin n) (Polynomial ℤ)) :
    aeval u (MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y P) =
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u)
        (fun j => aeval u (y j)) P := by
  have h := MvPolynomial.eval₂_comp_left (aeval (R := ZMod p) u).toRingHom
    (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y P
  rw [h6_aeval_comp_map] at h
  exact h

/-- The reduction: for transcendental `u`, solutions over `𝔽_p[T]` correspond to solutions in
`𝔽_p[u]`. -/
theorem sec_6_1_reduction_proof (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (u : L) (hu : Transcendental (ZMod p) u) {n k : ℕ}
    (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)) :
    (∃ y : Fin n → (ZMod p)[X],
        ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
      (∃ z : Fin n → L, (∀ j, z j ∈ Set.range (aeval (R := ZMod p) u)) ∧
        ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j => aeval u (y j), fun j => ⟨y j, rfl⟩, fun i => ?_⟩
    rw [← h6_aeval_eval₂, hy i, map_zero]
  · rintro ⟨z, hz, hE⟩
    choose y hy using hz
    refine ⟨y, fun i => ?_⟩
    apply (transcendental_iff.mp hu)
    rw [h6_aeval_eval₂]
    have hzy : (fun j => aeval u (y j)) = z := funext hy
    rw [hzy]
    exact hE i

/-- If `v(u) = k ≠ 0` and `m > |k|`, a valuation equation `m a = k + m b` is impossible. -/
theorem h6_not_dvd (k : ℤ) (hk : k ≠ 0) (m : ℕ) (hm : |k| < m) (a b : ℤ)
    (h : (m : ℤ) * a = k + (m : ℤ) * b) : False := by
  have hkab : k = (m : ℤ) * (a - b) := by linarith
  have hab : a - b ≠ 0 := by
    rintro hzero
    rw [hzero, mul_zero] at hkab
    exact hk hkab
  have habs : 1 ≤ |a - b| := Int.one_le_abs hab
  have hkabs : |k| = (m : ℤ) * |a - b| := by
    rw [hkab, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
  have hm0 : (0 : ℤ) ≤ m := by positivity
  nlinarith

/-- The pairing: `h₁^m - u h₂^m = 0` exactly when `h₁ = h₂ = 0`. -/
theorem cor_6_6_pair_proof {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ)) (u : L) (k : ℤ)
    (hu : v u = k) (hk : k ≠ 0) (m : ℕ) (hm : |k| < m) (h₁ h₂ : L) :
    h₁ ^ m - u * h₂ ^ m = 0 ↔ h₁ = 0 ∧ h₂ = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 0 < |k| := abs_pos.mpr hk
    push_cast at hm
    linarith
  constructor
  · intro heq
    have heq' : h₁ ^ m = u * h₂ ^ m := sub_eq_zero.mp heq
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hu
      exact WithTop.top_ne_coe hu
    have h₂0 : h₂ = 0 := by
      by_contra hne
      have hpow2 : h₂ ^ m ≠ 0 := pow_ne_zero _ hne
      have hpow1 : h₁ ^ m ≠ 0 := by
        rw [heq']
        exact mul_ne_zero hu0 hpow2
      have hne1 : h₁ ≠ 0 := fun h0 => hpow1 (by rw [h0, zero_pow hm0])
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hne1)
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hne)
      have hval := congrArg v heq'
      rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hu, ← ha, ← hb,
        ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe,
        nsmul_eq_mul, nsmul_eq_mul] at hval
      exact h6_not_dvd k hk m hm a b hval
    refine ⟨?_, h₂0⟩
    rw [h₂0, zero_pow hm0, mul_zero, sub_zero] at heq
    exact pow_eq_zero_iff hm0 |>.mp heq
  · rintro ⟨rfl, rfl⟩
    simp [zero_pow hm0]

/-- The iterated pairing: the pairing of a list vanishes exactly when every entry vanishes. -/
theorem cor_6_6_system_proof {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ)) (u : L) (k : ℤ)
    (hu : v u = k) (hk : k ≠ 0) (m : ℕ) (hm : |k| < m) (hs : List L) :
    pairCombine u m hs = 0 ↔ ∀ h ∈ hs, h = 0 := by
  induction hs with
  | nil => simp [pairCombine]
  | cons h t ih =>
    rw [pairCombine, cor_6_6_pair_proof v u k hu hk m hm, ih, List.forall_mem_cons]

end H10FunctionFields
