-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# An exponent for combining equations

Extend the parameter to a transcendence basis. Norm down to the resulting
rational function field, then take degrees in the parameter alone.
-/

@[expose] public section

namespace H10FunctionFields

open IntermediateField MvPolynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem pv_deg_dvd_of_pow {s : Set L} (hs : AlgebraicIndependent F ((↑) : s → L))
    (i : s) {x : L} (hx : x ∈ adjoin F s) (hxi : (i : L) ≠ 0)
    {m d : ℕ} (hm : m ≠ 0) (he : x ^ m = (i : L) ^ d) : m ∣ d := by
  obtain ⟨a, b, hab⟩ := (mem_adjoin_iff F x).mp hx
  have hx0 : x ≠ 0 := fun h => by
    rw [h, zero_pow hm] at he
    exact pow_ne_zero d hxi he.symm
  have hb : aeval ((↑) : s → L) b ≠ 0 := fun h => hx0 (by rw [hab, h, div_zero])
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, map_zero])
  have ha0 : a ≠ 0 := fun h => hx0 (by rw [hab, h, map_zero, zero_div])
  have eq : a ^ m = b ^ m * X i ^ d := by
    apply hs
    rw [map_mul, map_pow, map_pow, map_pow, aeval_X]
    rw [hab, div_pow, div_eq_iff (pow_ne_zero m hb)] at he
    exact he.trans (mul_comm _ _)
  have hdeg := congrArg (degreeOf i) eq
  rw [degreeOf_pow_eq _ _ _ ha0,
    degreeOf_mul_X_self_pow_eq_add_of_ne_zero _ _ (pow_ne_zero m hb0),
    degreeOf_pow_eq _ _ _ hb0] at hdeg
  exact (Nat.dvd_add_iff_right (dvd_mul_right m _)).mpr (hdeg ▸ dvd_mul_right m _)

/-- For a transcendental parameter in a finitely generated field extension, a
single positive exponent excludes all roots of the parameter in the field. -/
theorem pv_exists_missing_power [Algebra.EssFiniteType F L] (u : L) (hu : Transcendental F u) :
    ∃ m : ℕ, 0 < m ∧ ∀ y : L, y ^ m ≠ u := by
  have hi : AlgebraicIndepOn F id ({u} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨u, rfl⟩ : ({u} : Set L))).mpr hu
  obtain ⟨s, hus, hs⟩ := exists_isTranscendenceBasis_superset hi
  let E := adjoin F s
  have : Algebra.EssFiniteType E L := .of_comp F E L
  have : Algebra.IsAlgebraic E L := by
    have h := hs.isAlgebraic_field
    rw [show Set.range ((↑) : s → L) = s from Subtype.range_coe] at h
    exact h
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let d := Module.finrank E L
  have hd : 0 < d := Module.finrank_pos
  let t : E := ⟨u, subset_adjoin F s (hus rfl)⟩
  refine ⟨d + 1, Nat.succ_pos _, fun y hy => ?_⟩
  have hn : (Algebra.norm E y) ^ (d + 1) = t ^ d := by
    rw [← map_pow, hy]
    exact Algebra.norm_algebraMap (S := L) t
  have hpow : ((Algebra.norm E y : E) : L) ^ (d + 1) = u ^ d :=
    (map_pow E.val (Algebra.norm E y) (d + 1)).symm.trans
      ((congrArg E.val hn).trans (map_pow E.val t d))
  have hdiv : d + 1 ∣ d := pv_deg_dvd_of_pow hs.1 ⟨u, hus rfl⟩
    (Algebra.norm E y).property hu.ne_zero (Nat.succ_ne_zero d) hpow
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd hd hdiv)

end H10FunctionFields
