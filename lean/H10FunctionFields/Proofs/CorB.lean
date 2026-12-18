-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.Reductions
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Semantics

/-!
# The parameter-free reduction in positive characteristic

If a formula `φ(x, u)` defines `𝔽_p[u]` for every `u` transcendental over `𝔽_p`, and the elements algebraic over
`𝔽_p` are exactly those with `x^q = x`, then solving a system over `𝔽_p[T]` is the same as the parameter-free
statement `∃ u z, u^q ≠ u ∧ φ(z_j, u) ∧ E(z, u) = 0` in `L`.
-/

@[expose] public section

namespace H10FunctionFields

open Polynomial FirstOrder FirstOrder.Language

theorem cor_B_reduction_proof (p q : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Ring.CompatibleRing L]
    [Algebra (ZMod p) L] (hq : 2 ≤ q) (hconst : ∀ x : L, IsAlgebraic (ZMod p) x → x ^ q = x)
    (hL : ∃ u : L, Transcendental (ZMod p) u) (φ : Language.ring.Formula (Fin 2))
    (hA : ∀ x u : L, Transcendental (ZMod p) u →
      (φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u)))
    {n k : ℕ} (E : Fin k → MvPolynomial (Fin n) (Polynomial ℤ)) :
    (∃ y : Fin n → (ZMod p)[X],
        ∀ i, MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) y (E i) = 0) ↔
      (∃ u : L, ∃ z : Fin n → L, u ^ q ≠ u ∧ (∀ j, φ.Realize ![z j, u]) ∧
        ∀ i, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom L) u) z (E i) = 0) := by
  constructor
  · intro hy
    obtain ⟨u, hu⟩ := hL
    obtain ⟨z, hz, hE⟩ := (sec_6_1_reduction_proof p u hu E).1 hy
    exact ⟨u, z, (sec_6_1_transcendental_iff_proof p q hq hconst u).2 hu,
      fun j => (hA (z j) u hu).2 (hz j), hE⟩
  · rintro ⟨u, z, hqu, hφ, hE⟩
    have hu : Transcendental (ZMod p) u := (sec_6_1_transcendental_iff_proof p q hq hconst u).1 hqu
    exact (sec_6_1_reduction_proof p u hu E).2 ⟨z, fun j => (hA (z j) u hu).1 (hφ j), hE⟩

end H10FunctionFields
