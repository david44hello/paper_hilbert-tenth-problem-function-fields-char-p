-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Field.ZMod

/-!
# A finitely generated infinite field over `𝔽_p` has a transcendental element

If every element of `L` were algebraic over `ZMod p`, then a finite generating set would consist of
integral elements, so `L` would be a finite-dimensional vector space over the finite field `ZMod p`,
hence finite, contradicting `Infinite L`.
-/

@[expose] public section

namespace H10FunctionFields

/-- An infinite field, finitely generated as a field over `ZMod p`, contains an element
transcendental over `ZMod p`. -/
theorem cor_B_exists_transcendental_proof (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] [Infinite L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤) :
    ∃ u : L, Transcendental (ZMod p) u := by
  by_contra h
  have halg : ∀ u : L, IsAlgebraic (ZMod p) u := fun u => by
    by_contra hu
    exact h ⟨u, hu⟩
  obtain ⟨s, hs⟩ := hfg
  have hint : ∀ x ∈ (s : Set L), IsIntegral (ZMod p) x := fun x _ => (halg x).isIntegral
  have : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) (s : Set L)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hfin : Finite (IntermediateField.adjoin (ZMod p) (s : Set L)) :=
    Module.finite_of_finite (ZMod p)
  rw [hs] at hfin
  have : Finite L :=
    Finite.of_equiv _ (IntermediateField.topEquiv (F := ZMod p) (E := L)).toEquiv
  exact not_finite L

end H10FunctionFields
