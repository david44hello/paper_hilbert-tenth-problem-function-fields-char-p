-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Tactic.FinCases

/-! # Transferring existential formulas and polynomial values along field embeddings -/

@[expose] public section

namespace H10FunctionFields

open Polynomial FirstOrder FirstOrder.Language

variable {K M : Type*} [Field K] [Field M]

private theorem pv_transfer [Ring.CompatibleRing K] [Ring.CompatibleRing M] {α : Type*}
    {φ : Language.ring.Formula α} (hφ : φ.IsExistential) (f : K →+* M)
    {z : α → K} (hz : φ.Realize z) : φ.Realize (f ∘ z) := by
  let e : Language.ring.Embedding K M :=
    { toFun := f
      inj' := f.injective
      map_fun' := fun {n} g => by cases g <;> simp
      map_rel' := fun {n} g => by cases g }
  exact (Formula.boundedFormula_realize_eq_realize φ _ (e ∘ (default : Fin 0 → K))).mp
    (hφ.realize_embedding e hz)

private theorem pv_transfer_pair [Ring.CompatibleRing K] [Ring.CompatibleRing M]
    {φ : Language.ring.Formula (Fin 2)} (hφ : φ.IsExistential) (f : K →+* M)
    {x u : K} (h : φ.Realize ![x, u]) : φ.Realize ![f x, f u] := by
  have he : f ∘ ![x, u] = ![f x, f u] := by funext i; fin_cases i <;> rfl
  rw [← he]
  exact pv_transfer hφ f h

private theorem pv_map_eval {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) M] (f : K →+* M) (x : K) (P : (ZMod p)[X]) :
    aeval (f x) P = f (aeval x P) := by
  let g : K →ₐ[ZMod p] M :=
    { f with commutes' := fun t =>
        DFunLike.congr_fun (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) K))
          (algebraMap (ZMod p) M)) t }
  exact aeval_algHom_apply g x P

theorem thm_A_transfer_proof (p : ℕ) [Fact p.Prime] {F L L' : Type*} [Field F] [Field L] [Field L']
    [Ring.CompatibleRing F] [Ring.CompatibleRing L] [Ring.CompatibleRing L']
    [Algebra (ZMod p) F] [Algebra (ZMod p) L] [Algebra (ZMod p) L']
    (φ : Language.ring.Formula (Fin 2)) (hφ : φ.IsExistential) (j : F →+* L) (ι : L →+* L')
    (r : F) (u : L) (hr : j r = u)
    (hsound : ∀ x : L', φ.Realize ![x, ι u] → x ∈ Set.range (aeval (R := ZMod p) (ι u)))
    (hcomplete : ∀ P : (ZMod p)[X], φ.Realize ![aeval r P, r]) (x : L) :
    φ.Realize ![x, u] ↔ x ∈ Set.range (aeval (R := ZMod p) u) := by
  constructor
  · intro hx
    obtain ⟨P, hP⟩ := hsound _ (pv_transfer_pair hφ ι hx)
    exact ⟨P, ι.injective ((pv_map_eval ι u P).symm.trans hP)⟩
  · rintro ⟨P, rfl⟩
    have h := pv_transfer_pair hφ j (hcomplete P)
    rwa [← pv_map_eval j r P, hr] at h

theorem thm_6_4_stable_proof {K : Type*} [Field K] [Ring.CompatibleRing K] {m : ℕ}
    (φ : Language.ring.Formula (Fin m)) (hφ : φ.IsExistential) (σ : K →+* K) (z : Fin m → K)
    (hz : φ.Realize z) : φ.Realize (σ ∘ z) := by
  exact pv_transfer hφ σ hz

end H10FunctionFields
