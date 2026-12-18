-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Field.ZMod

/-!
# Finiteness of the field of constants

If `L` is finitely generated as a field over `𝔽_p`, the elements of `L` algebraic over `𝔽_p` form a
finite field `𝔽_q`, so `x ^ q = x` for every such `x`.

Proof: choose a separating transcendence basis `s` of `L / 𝔽_p` (possible since `𝔽_p` is perfect);
put `A = 𝔽_p[s]` (a polynomial ring, hence noetherian and integrally closed) and `K = 𝔽_p(s)`.
Then `L / K` is finite and separable, so the integral closure `C` of `A` in `L` is a finite
`A`-module, hence a finitely generated `𝔽_p`-algebra. The relative algebraic closure of `𝔽_p` in `L`
is a subfield of `C`, so by Zariski's lemma it is finite over `𝔽_p`.
-/

@[expose] public section

namespace H10FunctionFields


/-- Let `A` be a noetherian, integrally closed, finitely generated `k`-algebra with fraction field `K`,
and `L / K` finite separable. Then the algebraic closure of `k` in `L` is finite over `k`. -/
theorem h8_finite_algebraicClosure_of_integralClosure {k L : Type*} [Field k] [Field L]
    [Algebra k L] [IsJacobsonRing k] [IsNoetherianRing k]
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] [Algebra A L] [IsScalarTower k A L]
    [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite k (algebraicClosure k L) := by
  have hfin : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L _
  have hint : ∀ x : algebraicClosure k L, IsIntegral A (x : L) := fun x =>
    (mem_algebraicClosure_iff'.mp x.2).tower_top
  let g : algebraicClosure k L →+* integralClosure A L :=
    { toFun := fun x => ⟨x, hint x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h2 : (algebraMap A (integralClosure A L)).FiniteType :=
    (RingHom.finite_algebraMap.mpr hfin).finiteType
  have heq : g.comp (algebraMap k (algebraicClosure k L)) =
      (algebraMap A (integralClosure A L)).comp (algebraMap k A) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact IsScalarTower.algebraMap_apply k A L x
  have hft : (g.comp (algebraMap k (algebraicClosure k L))).FiniteType := by
    rw [heq]
    exact h2.comp h1
  exact RingHom.finite_algebraMap.mp
    (RingHom.finite_of_algHom_finiteType_of_isJacobsonRing _ g hft)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The algebraic closure of `𝔽_p` in a field finitely generated over `𝔽_p` is finite. -/
theorem h8_finite_constants (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤) :
    Module.Finite (ZMod p) (algebraicClosure (ZMod p) L) := by
  have : Algebra.EssFiniteType (ZMod p) L := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) L
  have hrange : Set.range ((↑) : s → L) = (s : Set L) := by ext; simp
  have e := hs.1.aevalEquiv
  rw [hrange] at e
  have : Algebra.FiniteType (ZMod p) (Algebra.adjoin (ZMod p) (s : Set L)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset s)
  have : IsNoetherianRing (Algebra.adjoin (ZMod p) (s : Set L)) :=
    Algebra.FiniteType.isNoetherianRing (ZMod p) _
  have : IsIntegrallyClosed (Algebra.adjoin (ZMod p) (s : Set L)) :=
    IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : Algebra.EssFiniteType (IntermediateField.adjoin (ZMod p) (s : Set L)) L :=
    Algebra.EssFiniteType.of_comp (ZMod p) _ L
  have : FiniteDimensional (IntermediateField.adjoin (ZMod p) (s : Set L)) L :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact h8_finite_algebraicClosure_of_integralClosure (Algebra.adjoin (ZMod p) (s : Set L))
    (IntermediateField.adjoin (ZMod p) (s : Set L))

theorem cor_B_constants_finite_proof (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x := by
  have := h8_finite_constants p hfg
  have : Finite (algebraicClosure (ZMod p) L) := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite (algebraicClosure (ZMod p) L)
  refine ⟨Fintype.card (algebraicClosure (ZMod p) L), Fintype.one_lt_card, fun x hx => ?_⟩
  have h := FiniteField.pow_card (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : algebraicClosure (ZMod p) L)
  exact congrArg Subtype.val h

end H10FunctionFields
