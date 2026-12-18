-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Defs.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The quadratic test with a quartic and coefficient 1/12 -/

@[expose] public section

namespace H10FunctionFields

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

theorem pv_order {x : K} (hx : x ≠ 0) : ∃ n : ℤ, v x = n := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  exact ⟨n, hn.symm⟩

theorem pv_pow {x : K} {n : ℤ} (hx : v x = n) (d : ℕ) :
    v (x ^ d) = ((d * n : ℤ) : WithTop ℤ) := by
  rw [v.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem pv_nonzero {x : K} {n : ℤ} (hx : v x = n) : x ≠ 0 :=
  v.ne_top_iff.mp (hx ▸ WithTop.coe_ne_top)

private theorem pv_twelve (p : ℕ) [CharP K p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    v 12 = 0 := by
  have h12 : (12 : K) ≠ 0 := by
    have hn : ¬p ∣ 12 := by
      rw [show 12 = 3 * (2 * 2) from rfl, hp.dvd_mul, hp.dvd_mul]
      have h2 := Nat.not_dvd_of_pos_of_lt (show 0 < 2 by decide) (show 2 < p by omega)
      have h3 := Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (show 3 < p by omega)
      exact fun h => h.elim h3 (fun h' => h'.elim h2 h2)
    simpa using mt (CharP.cast_eq_zero_iff K p 12).mp hn
  have : Fact p.Prime := ⟨hp⟩
  have hf : (12 : K) ^ p = 12 := by rw [← frobenius_def, map_ofNat]
  obtain ⟨n, hv⟩ := pv_order v h12
  have he := pv_pow v hv p
  rw [hf, hv, WithTop.coe_inj] at he
  have hz : ((p : ℤ) - 1) * n = 0 := by rw [sub_mul, one_mul, ← he, sub_self]
  rw [hv, (mul_eq_zero.mp hz).resolve_left (by omega), WithTop.coe_zero]

private theorem pv_quartic (h12 : v 12 = 0) (lam X : K) (n : ℤ)
    (hl : v lam = n) (hn : n < 0) (ho : Odd n) :
    ∃ r : ℤ, v (fP2mod3 lam X) = ((2 * r : ℤ) : WithTop ℤ) := by
  by_cases hX : X = 0
  · exact ⟨0, by simp [fP2mod3, hX]⟩
  obtain ⟨t, ht⟩ := pv_order v hX
  let a := n + 2 * t
  let A := -(lam ^ 2 * X ^ 4) / 12
  let B := lam * X ^ 2
  have hA : v A = ((2 * a : ℤ) : WithTop ℤ) := by
    unfold A a
    rw [v.map_div, v.map_neg, h12, sub_zero, v.map_mul, pv_pow v hl, pv_pow v ht,
      ← WithTop.coe_add, WithTop.coe_inj]
    norm_num
    omega
  have hB : v B = (a : WithTop ℤ) := by
    unfold B a
    rw [v.map_mul, hl, pv_pow v ht, ← WithTop.coe_add]
    norm_num
  change ∃ r : ℤ, v (A + B + X + 1) = ((2 * r : ℤ) : WithTop ℤ)
  rw [Int.odd_iff] at ho
  by_cases ha : a < 0
  · refine ⟨a, ?_⟩
    have hsmall : v A < v B := by rw [hA, hB, WithTop.coe_lt_coe]; omega
    have hsmaller : v A < v X := by rw [hA, ht, WithTop.coe_lt_coe]; unfold a at *; omega
    have hneg : v A < v 1 := by
      rw [hA, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    have hAB := v.map_add_eq_of_lt_left hsmall
    have hABX := (v.map_add_eq_of_lt_left (hAB.trans_lt hsmaller)).trans hAB
    exact (v.map_add_eq_of_lt_left (hABX.trans_lt hneg)).trans (hABX.trans hA)
  · refine ⟨0, ?_⟩
    have hapos : 0 < a := by unfold a at *; omega
    have hua : v 1 < v A := by rw [v.map_one, hA, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    have hub : v 1 < v B := by rw [v.map_one, hB, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    have hux : v 1 < v X := by
      rw [v.map_one, ht, ← WithTop.coe_zero, WithTop.coe_lt_coe]; unfold a at *; omega
    rw [v.map_add_eq_of_lt_right (v.map_lt_add (v.map_lt_add hua hub) hux)]
    simp

theorem prop_3_1_test_p2mod3_proof (p : ℕ) [CharP K p] (hp : p.Prime) (hp5 : 5 ≤ p) (c lam₁ lam₂ : K)
    (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (ho₁ : Odd n₁) (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0)
    (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m) (z X Y : K) :
    c * z ^ 2 ≠ fP2mod3 lam₁ X * fP2mod3 lam₂ Y := by
  have h12 := pv_twelve v p hp hp5
  obtain ⟨r, hr⟩ := pv_quartic v h12 lam₁ X n₁ h₁ hn₁ ho₁
  obtain ⟨s, hs⟩ := pv_quartic v h12 lam₂ Y n₂ h₂ hn₂ ho₂
  intro eq
  have h := congrArg v eq
  rw [v.map_mul, v.map_mul, hr, hs, hc, ← WithTop.coe_add] at h
  by_cases hz : z = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), v.map_zero, add_top] at h
    exact WithTop.coe_ne_top h.symm
  obtain ⟨t, ht⟩ := pv_order v hz
  rw [pv_pow v ht, ← WithTop.coe_add, WithTop.coe_inj] at h
  rw [Int.odd_iff] at hm
  norm_num at h
  omega

end H10FunctionFields
