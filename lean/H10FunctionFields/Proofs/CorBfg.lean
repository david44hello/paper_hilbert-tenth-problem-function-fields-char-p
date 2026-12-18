-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.CorB
public import H10FunctionFields.Proofs.FinGen
public import H10FunctionFields.Proofs.Constants

/-!
# The parameter-free reduction for infinite finitely generated fields of characteristic `p`

The constant field is finite and a transcendental element exists, so only the defining property of the formula
remains as a hypothesis.
-/

@[expose] public section

namespace H10FunctionFields

open Polynomial FirstOrder FirstOrder.Language

theorem cor_B_reduction_fg_proof (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Ring.CompatibleRing L]
    [Algebra (ZMod p) L] [Infinite L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤)
    (φ : Language.ring.Formula (Fin 2))
    (hA : ∀ x u : L, Transcendental (ZMod p) u →
      (φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u))) :
    ∃ q : ℕ, ∀ {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)),
      (∃ y : Fin n → (ZMod p)[X],
          ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
        (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, φ.Realize ![z j, u]) ∧
          ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) := by
  obtain ⟨q, hq, hconst⟩ := cor_B_constants_finite_proof p hfg
  refine ⟨q, ?_⟩
  intro n k E
  exact cor_B_reduction_proof p q hq hconst (cor_B_exists_transcendental_proof p hfg) φ hA E

end H10FunctionFields
