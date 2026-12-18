-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.BaseChange
public import H10FunctionFields.Proofs.Transfer
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Uniformity over a finitely generated extension

The hypotheses are the two parts of the one-variable input: soundness
over algebraically closed constants and witnesses over the rational field.
Each of the finitely many one-variable presentations contributes one bound.
-/

@[expose] public section

namespace H10FunctionFields

open IntermediateField Polynomial FirstOrder FirstOrder.Language

universe w

private theorem pv_substitution (p : ℕ) [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] {u : L} (hu : Transcendental (ZMod p) u) :
    ∃ j : RatFunc (ZMod p) →+* L, j RatFunc.X = u := by
  let f := (aeval (R := ZMod p) u).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp hu
  let h := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf
  exact ⟨RatFunc.liftRingHom f h, (RatFunc.liftRingHom_algebraMap f h X).trans (aeval_X u)⟩

/-- The base-change argument of Remark 6.3 and Corollary 6.6(1).
For each one-variable field over algebraically closed constants we require
one threshold valid for every nonconstant parameter in that field.
The conclusion gives one threshold for the original extension. -/
theorem cor_6_6_uniform_proof (p : ℕ) [Fact p.Prime] {F : Type*} {L : Type w}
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
      ((φ g).Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u)) := by
  obtain ⟨S, hone, hcover⟩ := sec_6_1_slices_proof F L hfg
  have htype : Algebra.EssFiniteType F L := fg_top_iff.mp hfg
  have hlocal (A : S) :
      ∃ G : ℕ, ∀ g ≥ G, ∀ x u : L, Transcendental A.val u →
        ((φ g).Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u)) := by
    obtain ⟨t, ht, hf⟩ := hone A.val A.property
    have : Algebra.EssFiniteType A.val L := .of_comp F _ _
    obtain ⟨D, K, fD, fK, alg, closed, ι, hfin, htrans⟩ := pv_base_change A.val L t ht hf
    let : Algebra (ZMod p) K := (ι.comp (algebraMap (ZMod p) L)).toAlgebra
    let : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
    obtain ⟨G, hG⟩ := hcurve D K ⟨ι t, htrans t ht, hfin⟩
    refine ⟨G, fun g hg x u hu => ?_⟩
    have huF : Transcendental F u := hu.restrictScalars (algebraMap F A.val).injective
    obtain ⟨j, hj⟩ := pv_substitution p (huF.restrictScalars (algebraMap (ZMod p) F).injective)
    exact thm_A_transfer_proof p (φ g) (hex g) j ι RatFunc.X u hj
      (fun y => hG g hg y (ι u) (htrans u hu)) (hrat g) x
  choose bound hbound using hlocal
  obtain ⟨G, hG⟩ := (Set.finite_range bound).bddAbove
  refine ⟨G, fun g hg x u hu => ?_⟩
  obtain ⟨C, hC, htr⟩ := hcover u hu
  let A : S := ⟨C, hC⟩
  exact hbound A g (le_trans (hG ⟨A, rfl⟩) hg) x u htr

end H10FunctionFields
