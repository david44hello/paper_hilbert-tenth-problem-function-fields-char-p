-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Choosing finitely many fields of constants

Delete one member of a transcendence basis at a time. The intersection
of the algebraic closures of all the resulting subfields consists of
elements algebraic over the original base. Thus each transcendental
parameter survives for at least one deletion.
-/

@[expose] public section

namespace H10FunctionFields

open IntermediateField AlgebraicIndependent

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem pv_outside {J : Set L} {x : L} (h : x ∉ (matroid F L).closure J) :
    Transcendental (adjoin F J) x := by
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
  exact transcendental_adjoin_iff.mpr h

private theorem pv_exchange {s : Set L} (hs : IsTranscendenceBasis F ((↑) : s → L))
    (u : L) (hu : Transcendental F u) :
    ∃ i : s, Transcendental (adjoin F (s \ {i.val})) u := by
  have hB := matroid_isBase_iff.mpr hs
  have hi : AlgebraicIndepOn F id ({u} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨u, rfl⟩ : ({u} : Set L))).mpr hu
  have hu' : u ∉ (matroid F L).closure ∅ := by
    simpa using (matroid_indep_iff.mpr hi).notMem_closure_sdiff_of_mem
      (Set.mem_singleton u)
  have : Nonempty s := by
    apply Set.nonempty_coe_sort.mpr
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    exact hu' (by rw [← he, hB.closure_eq, matroid_e]; trivial)
  let J (i : s) := s \ {i.val}
  have hempty : (⋂ i, J i) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := Set.mem_iInter.mp hx
    obtain ⟨j⟩ := ‹Nonempty s›
    exact (hx' ⟨x, (hx' j).1⟩).2 rfl
  by_contra! h
  apply hu'
  rw [← hempty, hB.indep.closure_iInter_eq_biInter_closure_of_forall_subset
    (fun i => show J i ⊆ s from Set.sdiff_subset)]
  exact Set.mem_iInter.mpr fun i => by_contra fun he => h i (pv_outside he)

private theorem pv_slice_finite [Algebra.EssFiniteType F L] {s : Set L}
    (hs : IsTranscendenceBasis F ((↑) : s → L)) (i : s) :
    Module.Finite (adjoin (adjoin F (s \ {i.val})) ({i.val} : Set L)) L := by
  have h := hs.isAlgebraic_field
  rw [show Set.range ((↑) : s → L) = s from Subtype.range_coe] at h
  have : Algebra.EssFiniteType (adjoin F s) L := .of_comp F _ L
  have hfin : Module.Finite (adjoin F s) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let E := adjoin (adjoin F (s \ {i.val})) ({i.val} : Set L)
  have heq : E.restrictScalars F = adjoin F s := by
    rw [show E = adjoin (adjoin F (s \ {i.val})) ({i.val} : Set L) from rfl,
      adjoin_adjoin_left, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr i.property)]
  exact show Module.Finite (E.restrictScalars F) L from heq.symm ▸ hfin

/-- The finitely many intermediate fields can be chosen before the parameter
is specified. Over each one the extension has transcendence degree one. -/
theorem sec_6_1_slices_proof (F L : Type*) [Field F] [Field L] [Algebra F L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤) :
    ∃ S : Finset (IntermediateField F L),
      (∀ C ∈ S, ∃ t : L, Transcendental C t ∧ Module.Finite (IntermediateField.adjoin C {t}) L) ∧
      ∀ u : L, Transcendental F u → ∃ C ∈ S, Transcendental C u := by
  classical
  have : Algebra.EssFiniteType F L := fg_top_iff.mp hfg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  have : Finite s := finite_of_isTranscendenceBasis hs
  let C (i : s) := adjoin F (s \ {i.val})
  have hfin := Set.finite_range C
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, rfl⟩ := hfin.mem_toFinset.mp hA
    exact ⟨i.val, pv_outside ((matroid_isBase_iff.mpr hs).indep.notMem_closure_sdiff_of_mem
      i.property), pv_slice_finite hs i⟩
  · intro u hu
    obtain ⟨i, hi⟩ := pv_exchange hs u hu
    exact ⟨C i, hfin.mem_toFinset.mpr ⟨i, rfl⟩, hi⟩

end H10FunctionFields
