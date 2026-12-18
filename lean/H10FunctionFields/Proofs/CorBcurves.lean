-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.Uniform
public import H10FunctionFields.Proofs.CorBfg

/-!
# The parameter-free reduction in positive characteristic, from the curve case

The uniform definability over the prime field supplies the defining formula; the reduction for infinite finitely
generated fields then applies.
-/

@[expose] public section

universe w

namespace H10FunctionFields

open Polynomial FirstOrder FirstOrder.Language

theorem cor_B_reduction_of_curves_proof (p : ℕ) [Fact p.Prime] {L : Type w} [Field L] [Algebra (ZMod p) L]
    [Ring.CompatibleRing L] [Ring.CompatibleRing (RatFunc (ZMod p))] [Infinite L]
    (hfg : ∃ s : Finset L, IntermediateField.adjoin (ZMod p) (s : Set L) = ⊤)
    (φ : ℕ → Language.ring.Formula (Fin 2)) (hex : ∀ g, (φ g).IsExistential)
    (hrat : ∀ g : ℕ, ∀ P : (ZMod p)[X],
      (φ g).Realize ![aeval (RatFunc.X : RatFunc (ZMod p)) P, RatFunc.X])
    (hcurve : ∀ (D K : Type w) [Field D] [Field K] [Algebra D K] [IsAlgClosed D]
      [Algebra (ZMod p) K] [Ring.CompatibleRing K],
      (∃ t : K, Transcendental D t ∧ Module.Finite (IntermediateField.adjoin D {t}) K) →
      ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ x u : K, Transcendental D u →
        (φ g).Realize ![x, u] → x ∈ Set.range (aeval (R := ZMod p) u)) :
    ∃ g q : ℕ, ∀ {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)),
      (∃ y : Fin n → (ZMod p)[X],
          ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
        (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, (φ g).Realize ![z j, u]) ∧
          ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) := by
  obtain ⟨G, hG⟩ := cor_6_6_uniform_proof (F := ZMod p) p hfg φ hex hrat hcurve
  obtain ⟨q, hq⟩ := cor_B_reduction_fg_proof p hfg (φ G) (fun x u hu => hG G le_rfl x u hu)
  exact ⟨G, q, hq⟩

end H10FunctionFields
