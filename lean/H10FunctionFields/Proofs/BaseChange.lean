-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.Slices
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Extending the constants in a one-variable function field

For each one-variable presentation choose a single overfield with
algebraically closed constants. Every nonconstant parameter remains
nonconstant under the same embedding.
-/

@[expose] public section

namespace H10FunctionFields

open IntermediateField

universe w

private theorem pv_basis {C L : Type*} [Field C] [Field L] [Algebra C L] {t : L}
    (ht : Transcendental C t) (hfin : Module.Finite (adjoin C {t}) L) :
    IsTranscendenceBasis C (fun _ : Unit => t) := by
  apply ((algebraicIndependent_singleton_iff ()).mpr ht).isTranscendenceBasis_iff_isAlgebraic.mpr
  rw [Set.range_const, ← isAlgebraic_adjoin_iff_top]
  exact Algebra.IsAlgebraic.of_finite _ _

/-- The field of constants is the relative algebraic closure of `C` in an
algebraic closure of `L`. The new function field is obtained by adjoining
the images of a finite set of generators of `L`. -/
theorem pv_base_change (C L : Type w) [Field C] [Field L] [Algebra C L]
    [Algebra.EssFiniteType C L] (t : L) (ht : Transcendental C t)
    (hfin : Module.Finite (adjoin C {t}) L) :
    ∃ (D K : Type w) (_ : Field D) (_ : Field K) (_ : Algebra D K) (_ : IsAlgClosed D)
        (ι : L →+* K),
      Module.Finite (adjoin D {ι t}) K ∧
      ∀ u : L, Transcendental C u → Transcendental D (ι u) := by
  classical
  let Ω := AlgebraicClosure L
  let D := algebraicClosure C Ω
  let f := IsScalarTower.toAlgHom C L Ω
  obtain ⟨s, hs⟩ := fg_top C L
  let T := f '' (s : Set L)
  have : Finite T := (s.finite_toSet.image f).to_subtype
  let K := adjoin D T
  have hsub : adjoin C T ≤ K.restrictScalars C :=
    adjoin_le_iff.mpr (subset_adjoin D T)
  have hmem (x : L) : algebraMap L Ω x ∈ K := by
    apply hsub
    unfold T
    rw [← adjoin_map C _ f, hs]
    exact (mem_map _).mpr ⟨x, mem_top, rfl⟩
  let ι : L →+* K := (algebraMap L Ω).codRestrict K hmem
  refine ⟨D, K, inferInstance, inferInstance, inferInstance, IsAlgClosure.isAlgClosed C, ι, ?_, ?_⟩
  · have hb : IsTranscendenceBasis C (algebraMap L Ω ∘ fun _ : Unit => t) :=
      (pv_basis ht hfin).algebraMap_comp
    have hb' : IsTranscendenceBasis D (algebraMap L Ω ∘ fun _ : Unit => t) :=
      (Algebra.IsAlgebraic.isTranscendenceBasis_iff C D).mp hb
    have ht' : IsTranscendenceBasis D (fun _ : Unit => ι t) :=
      IsTranscendenceBasis.of_comp_algebraMap (A' := Ω) hb'
    have ha := ht'.isAlgebraic_field
    rw [Set.range_const] at ha
    have : Algebra.EssFiniteType D K := inferInstanceAs (Algebra.EssFiniteType D (adjoin D T))
    have : Algebra.EssFiniteType (adjoin D {ι t}) K := .of_comp D _ _
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  · intro u hu
    apply (transcendental_algebraMap_iff (algebraMap K Ω).injective).mp
    exact ((transcendental_algebraMap_iff (algebraMap L Ω).injective).mpr hu).algebraicClosure

end H10FunctionFields
