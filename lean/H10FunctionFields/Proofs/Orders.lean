-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq

/-!
# Orders of the auxiliary elements in the pole tests

Elementary order computations for an additive valuation `v : AddValuation K (WithTop ℤ)`,
all resting on the ultrametric rule `v (x + y) = min (v x) (v y)` when `v x ≠ v y`.
-/

@[expose] public section

namespace H10FunctionFields

section Orders

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- The order of a power: `v (x ^ k) = k * v x`. -/
theorem h1_val_pow (x : K) (k : ℕ) (a : ℤ) (h : v x = a) :
    v (x ^ k) = ((k * a : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_pow, h, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- The order of a product: `v (x * y) = v x + v y`. -/
theorem h1_val_mul (x y : K) (a b : ℤ) (hx : v x = a) (hy : v y = b) :
    v (x * y) = ((a + b : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_mul, hx, hy, WithTop.coe_add]

/-- A nonzero element has an integer order. -/
theorem h1_exists_val (x : K) (hx : x ≠ 0) : ∃ a : ℤ, v x = a := by
  have hne : v x ≠ ⊤ := (AddValuation.ne_top_iff v).mpr hx
  exact WithTop.ne_top_iff_exists.mp hne |>.imp fun _ h => h.symm

/-- `σ = ±1` has order `0`. -/
theorem h1_val_sign (σ : K) (hσ : σ = 1 ∨ σ = -1) : v σ = ((0 : ℤ) : WithTop ℤ) := by
  rcases hσ with rfl | rfl
  · simp
  · rw [AddValuation.map_neg]; simp

/-- Shift: if `v s ≥ 0` and `v b = n < 0`, then `v (b + s ^ ℓ) = n`. -/
theorem prop_3_1_shift_proof (ℓ : ℕ) (b s : K) (n : ℤ) (hb : v b = n) (hn : n < 0)
    (hs : 0 ≤ v s) : v (b + s ^ ℓ) = n := by
  have hpow : (0 : WithTop ℤ) ≤ v (s ^ ℓ) := by
    rw [AddValuation.map_pow]; exact nsmul_nonneg hs ℓ
  have hlt : v b < v (s ^ ℓ) := by
    refine lt_of_lt_of_le ?_ hpow
    rw [hb]; exact_mod_cast hn
  rw [AddValuation.map_add_eq_of_lt_left v hlt, hb]

/-- If `v c = n < 0` and `N ≥ 2`, then `v (c ^ N - c) = N n`. -/
theorem prop_3_1_frob_order_proof (N : ℕ) (hN : 2 ≤ N) (c : K) (n : ℤ) (hc : v c = n)
    (hn : n < 0) : v (c ^ N - c) = ((N * n : ℤ) : WithTop ℤ) := by
  have hpow := h1_val_pow v c N n hc
  have hlt : v (c ^ N) < v c := by
    rw [hpow, hc, WithTop.coe_lt_coe]
    have hN' : (2 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  rw [AddValuation.map_sub_eq_of_lt_left v hlt, hpow]

/-- If `v D = n` is negative and odd and `σ = ±1`, then `D + σ D³ w⁴` has negative odd order. -/
theorem prop_3_1_lambda_quad_proof (D w σ : K) (hσ : σ = 1 ∨ σ = -1) (n : ℤ) (hD : v D = n)
    (hn : n < 0) (hodd : Odd n) :
    ∃ m : ℤ, m < 0 ∧ Odd m ∧ v (D + σ * D ^ 3 * w ^ 4) = m := by
  by_cases hw : w = 0
  · exact ⟨n, hn, hodd, by simp [hw, hD]⟩
  obtain ⟨k, hk⟩ := h1_exists_val v w hw
  obtain ⟨j, hj⟩ := hodd
  have hterm : v (σ * D ^ 3 * w ^ 4) = ((0 + 3 * n + 4 * k : ℤ) : WithTop ℤ) := by
    rw [h1_val_mul v _ _ (0 + 3 * n) (4 * k)
      (h1_val_mul v _ _ 0 (3 * n) (h1_val_sign v σ hσ) (by
        rw [h1_val_pow v D 3 n hD]; norm_num))
      (by rw [h1_val_pow v w 4 k hk]; norm_num)]
  rcases lt_or_gt_of_ne (show 0 + 3 * n + 4 * k ≠ n by omega) with hlt | hgt
  · refine ⟨0 + 3 * n + 4 * k, by omega, ⟨3 * j + 2 * k + 1, by omega⟩, ?_⟩
    have hlt' : v (σ * D ^ 3 * w ^ 4) < v D := by
      rw [hterm, hD]; exact_mod_cast hlt
    rw [AddValuation.map_add_eq_of_lt_right v hlt', hterm]
  · refine ⟨n, hn, ⟨j, hj⟩, ?_⟩
    have hlt' : v D < v (σ * D ^ 3 * w ^ 4) := by
      rw [hterm, hD]; exact_mod_cast hgt
    rw [AddValuation.map_add_eq_of_lt_left v hlt', hD]

/-- If `v c = n < 0` and `ℓ ∤ n`, then `c (1 + c w^ℓ)^ℓ` has negative order congruent to `n`
modulo `ℓ`. -/
theorem prop_3_1_lambda_ell_proof (ℓ : ℕ) (c w : K) (n : ℤ) (hc : v c = n) (hn : n < 0)
    (hℓn : ¬ (ℓ : ℤ) ∣ n) :
    ∃ m : ℤ, m < 0 ∧ m ≡ n [ZMOD ℓ] ∧ v (c * (1 + c * w ^ ℓ) ^ ℓ) = m := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    exact ⟨n, hn, Int.ModEq.refl n, by simp [hc]⟩
  by_cases hw : w = 0
  · refine ⟨n, hn, Int.ModEq.refl n, ?_⟩
    simp [hw, zero_pow hℓ.ne', hc]
  obtain ⟨k, hk⟩ := h1_exists_val v w hw
  have hcw : v (c * w ^ ℓ) = ((n + ℓ * k : ℤ) : WithTop ℤ) :=
    h1_val_mul v _ _ n (ℓ * k) hc (h1_val_pow v w ℓ k hk)
  have ht : n + ℓ * k ≠ 0 := by
    intro h0
    exact hℓn ⟨-k, by linarith⟩
  have hone : v (1 : K) = ((0 : ℤ) : WithTop ℤ) := by simp
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · -- `v (c w^ℓ) < 0 = v 1`, so `1 + c w^ℓ` has order `t = n + ℓ k`.
    have hlt : v (c * w ^ ℓ) < v (1 : K) := by
      rw [hcw, hone]; exact_mod_cast hneg
    have hu : v (1 + c * w ^ ℓ) = ((n + ℓ * k : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_add_eq_of_lt_right v hlt, hcw]
    have hℓt : (ℓ : ℤ) * (n + ℓ * k) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    refine ⟨n + ℓ * (n + ℓ * k), by omega, ?_, ?_⟩
    · exact (Int.modEq_iff_dvd.mpr ⟨-(n + ℓ * k), by ring⟩)
    · exact h1_val_mul v _ _ n _ hc (h1_val_pow v _ ℓ _ hu)
  · -- `v (c w^ℓ) > 0 = v 1`, so `1 + c w^ℓ` has order `0`.
    have hlt : v (1 : K) < v (c * w ^ ℓ) := by
      rw [hcw, hone]; exact_mod_cast hpos
    have hu : v (1 + c * w ^ ℓ) = ((0 : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_add_eq_of_lt_left v hlt, hone]
    refine ⟨n, hn, Int.ModEq.refl n, ?_⟩
    rw [h1_val_mul v _ _ n _ hc (h1_val_pow v _ ℓ _ hu)]
    simp

end Orders

end H10FunctionFields
