-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.MissingPower
public import H10FunctionFields.Defs.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A polynomial for the conjunction of a finite system

The exponent depends only on the extension and the parameter. No valuation
and no choice depending on the values assigned to the variables are needed.
-/

@[expose] public section

namespace H10FunctionFields

open MvPolynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem pv_pair {u : L} {m : ℕ} (hm : 0 < m) (h : ∀ y : L, y ^ m ≠ u)
    (a b : L) : a ^ m - u * b ^ m = 0 ↔ a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb, zero_pow hm.ne', pow_eq_zero_iff hm.ne']
  · refine iff_of_false (fun he => h (a / b) ?_) (fun he => hb he.2)
    rw [div_pow, div_eq_iff (pow_ne_zero _ hb)]
    exact sub_eq_zero.mp he

theorem cor_6_6_pair_fg_proof {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) (u : L)
    (hu : Transcendental F u) :
    ∃ m : ℕ, 0 < m ∧ ∀ h₁ h₂ : L, h₁ ^ m - u * h₂ ^ m = 0 ↔ h₁ = 0 ∧ h₂ = 0 := by
  have : Algebra.EssFiniteType F L := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨m, hm, h⟩ := pv_exists_missing_power u hu
  exact ⟨m, hm, pv_pair hm h⟩

theorem cor_6_6_system_fg_proof {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) (u : L)
    (hu : Transcendental F u) :
    ∃ m : ℕ, 0 < m ∧ ∀ hs : List L, pairCombine u m hs = 0 ↔ ∀ h ∈ hs, h = 0 := by
  obtain ⟨m, hm, h⟩ := cor_6_6_pair_fg_proof hfg u hu
  refine ⟨m, hm, fun hs => ?_⟩
  induction hs with
  | nil => simp [pairCombine]
  | cons a t ih => rw [pairCombine, h, ih, List.forall_mem_cons]

/-- Pointwise equivalence for all tuples, using one exponent for every
system. The constant polynomial in the variables has coefficient `T`. -/
theorem cor_6_6_polynomial_proof (u : L) (hu : Transcendental F u)
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (S : List (MvPolynomial (Fin n) (Polynomial ℤ))) (z : Fin n → L),
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z
        (S.foldr (fun P Q => P ^ m - MvPolynomial.C Polynomial.X * Q ^ m) 0) = 0 ↔
      ∀ P ∈ S, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z P = 0 := by
  obtain ⟨m, hm, h⟩ := cor_6_6_pair_fg_proof hfg u hu
  refine ⟨m, hm, fun n S z => ?_⟩
  let f := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom L) u) z
  have hX : f (MvPolynomial.C Polynomial.X) = u := by
    simp [f]
  change f (S.foldr _ _) = 0 ↔ ∀ P ∈ S, f P = 0
  induction S with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons, map_sub, map_mul, map_pow, map_pow, hX, h, ih,
      List.forall_mem_cons]

end H10FunctionFields
