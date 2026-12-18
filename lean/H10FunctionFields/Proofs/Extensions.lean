-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.Quadratic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

/-! # The two pole tests using extensions of the completion -/

@[expose] public section

namespace H10FunctionFields

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- The leading term strictly dominates for a pole or unit. At a zero of
the argument it cannot tie the constant term, by the divisibility condition. -/
private theorem pv_leading (p : ℕ) (hp : 0 < p) (A X : K) (n : ℤ)
    (hA : v A = n) (hn : n < 0) (hne : ¬ ((p : ℤ) + 1) ∣ n) :
    ∃ r : ℤ, v (A * X ^ (p + 1) + X ^ p + 2 * X + 1) = r ∧
      (r = 0 ∨ ∃ t : ℤ, r = n + ((p : ℤ) + 1) * t) := by
  by_cases hX : X = 0
  · refine ⟨0, ?_, Or.inl rfl⟩
    simp [hX, zero_pow hp.ne']
  obtain ⟨t, ht⟩ := pv_order v hX
  let a := n + ((p : ℤ) + 1) * t
  have ha : a ≠ 0 := by
    intro h
    apply hne
    exact ⟨-t, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
  let U := A * X ^ (p + 1)
  have hU : v U = (a : WithTop ℤ) := by
    unfold U a
    rw [v.map_mul, hA, pv_pow v ht, ← WithTop.coe_add, Nat.cast_add,
      Nat.cast_one]
  have hP := pv_pow v ht p
  have h2 : 0 ≤ v 2 := by
    rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
    exact v.map_le_add v.map_one.ge v.map_one.ge
  have h2X : v X ≤ v (2 * X) := by rw [v.map_mul]; exact le_add_of_nonneg_left h2
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · refine ⟨a, ?_, Or.inr ⟨t, rfl⟩⟩
    have h₁ : v U < v (X ^ p) := by
      rw [hU, hP, WithTop.coe_lt_coe]
      by_cases h : t ≤ 0
      · unfold a; linarith
      · exact hneg.trans_le (mul_nonneg (by omega) (by omega))
    have h₂ : v U < v (2 * X) := by
      apply lt_of_lt_of_le _ h2X
      rw [hU, ht, WithTop.coe_lt_coe]
      by_cases h : t ≤ 0
      · unfold a; linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ) by omega) h]
      · omega
    have h₃ : v U < v 1 := by
      rw [hU, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hneg
    have hUX := v.map_add_eq_of_lt_left h₁
    have hUX2 := (v.map_add_eq_of_lt_left (hUX.trans_lt h₂)).trans hUX
    exact (v.map_add_eq_of_lt_left (hUX2.trans_lt h₃)).trans (hUX2.trans hU)
  · refine ⟨0, ?_, Or.inl rfl⟩
    have htpos : 0 < t := by
      by_contra! h
      have h' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ) + 1 by omega) h
      unfold a at hpos
      omega
    have h₁ : v 1 < v U := by
      rw [hU, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]; exact hpos
    have h₂ : v 1 < v (X ^ p) := by
      rw [hP, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact mul_pos (by omega) htpos
    have h₃ : v 1 < v (2 * X) := by
      apply lt_of_lt_of_le _ h2X
      rw [ht, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]; exact htpos
    exact (v.map_add_eq_of_lt_right (v.map_lt_add (v.map_lt_add h₁ h₂) h₃)).trans v.map_one

private theorem pv_cancel {ℓ : ℕ} (hℓ : ℓ.Prime) {e a b : ℤ} (he : ¬ (ℓ : ℤ) ∣ e)
    (h : e * a ≡ e * b [ZMOD ℓ]) : a ≡ b [ZMOD ℓ] := by
  have hd := h.dvd
  rw [← mul_sub] at hd
  exact Int.modEq_iff_dvd.mpr
    (((Nat.prime_iff_prime_int.mp hℓ).dvd_mul.mp hd).resolve_left he)

/-- Each equation restricts the valuation in the ground field, since the
ramification index is invertible modulo the exponent. -/
private theorem pv_read_order {E : Type*} [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℤ)) (e : ℤ)
    (hw : ∀ (x : K) (k : ℤ), v x = k → w (algebraMap K E x) = ((e * k : ℤ) : WithTop ℤ))
    (p ℓ : ℕ) (hp : 0 < p) (hl : ℓ.Prime) (hd : (ℓ : ℤ) ∣ (p : ℤ) + 1)
    (he : ¬ (ℓ : ℤ) ∣ e) (δ : K) (Y A X C : E) (b n : ℤ)
    (hC : w C = ((e * b : ℤ) : WithTop ℤ)) (hA : w A = ((e * n : ℤ) : WithTop ℤ))
    (hn : e * n < 0) (hne : ¬ ((p : ℤ) + 1) ∣ e * n)
    (heq : algebraMap K E δ * Y ^ ℓ = C * (A * X ^ (p + 1) + X ^ p + 2 * X + 1)) :
    ∃ k : ℤ, v δ = k ∧ (k ≡ b [ZMOD ℓ] ∨ k ≡ b + n [ZMOD ℓ]) := by
  obtain ⟨r, hr, hcases⟩ := pv_leading w p hp A X (e * n) hA hn hne
  have hprod := congrArg w heq
  rw [w.map_mul, w.map_mul, hC, hr, ← WithTop.coe_add] at hprod
  have hδ : δ ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, w.map_zero, top_add] at hprod
    exact WithTop.coe_ne_top hprod.symm
  have hY : Y ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hl.ne_zero, w.map_zero, add_top] at hprod
    exact WithTop.coe_ne_top hprod.symm
  obtain ⟨k, hk⟩ := pv_order v hδ
  obtain ⟨y, hy⟩ := pv_order w hY
  rw [hw _ _ hk, pv_pow w hy, ← WithTop.coe_add, WithTop.coe_inj] at hprod
  refine ⟨k, hk, ?_⟩
  have hmod : e * k ≡ e * b + r [ZMOD ℓ] := by
    rw [← hprod, Int.modEq_iff_dvd, add_sub_cancel_left]
    exact dvd_mul_right _ _
  rcases hcases with rfl | ⟨t, rfl⟩
  · rw [add_zero] at hmod
    exact Or.inl (pv_cancel hl he hmod)
  · right
    apply pv_cancel hl he
    rw [mul_add]
    apply hmod.trans
    apply Int.ModEq.add_left
    symm
    rw [Int.modEq_iff_dvd, add_sub_cancel_left]
    exact hd.trans (dvd_mul_right _ _)


private theorem pv_four {p : ℕ} (hp7 : p % 12 = 7) {e n : ℤ}
    (he : Odd e) (hn : Odd n) : ¬ ((p : ℤ) + 1) ∣ e * (2 * n) := by
  intro h
  have h4 : (4 : ℤ) ∣ (p : ℤ) + 1 := by omega
  have hd := h4.trans h
  have hod := Int.odd_iff.mp (he.mul hn)
  rw [show e * (2 * n) = 2 * (e * n) by ring] at hd
  omega

private theorem pv_sq_order {E : Type*} [Field E] (w : AddValuation E (WithTop ℤ))
    {x : E} {e n : ℤ} (h : w x = ((e * n : ℤ) : WithTop ℤ)) :
    w (x ^ 2) = ((e * (2 * n) : ℤ) : WithTop ℤ) := by
  rw [pv_pow w h, WithTop.coe_inj]
  push_cast
  ring

theorem prop_3_1_test_p7mod12_proof (p : ℕ) [CharP K p] (hp : p.Prime) (hp7 : p % 12 = 7)
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra K K₁] [Algebra K K₂]
    (w₁ : AddValuation K₁ (WithTop ℤ)) (w₂ : AddValuation K₂ (WithTop ℤ)) (e₁ e₂ : ℤ)
    (he₁ : 0 < e₁) (hoe₁ : Odd e₁) (he₂ : 0 < e₂) (hoe₂ : Odd e₂)
    (hw₁ : ∀ (x : K) (k : ℤ), v x = k → w₁ (algebraMap K K₁ x) = ((e₁ * k : ℤ) : WithTop ℤ))
    (hw₂ : ∀ (x : K) (k : ℤ), v x = k → w₂ (algebraMap K K₂ x) = ((e₂ * k : ℤ) : WithTop ℤ))
    (c lam₁ lam₂ δ : K) (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (ho₁ : Odd n₁)
    (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m)
    (X₁ Y₁ : K₁) (X₂ Y₂ : K₂) :
    ¬ (algebraMap K K₁ δ * Y₁ ^ 2 = fP7mod12 p (algebraMap K K₁ lam₁) X₁ ∧
      algebraMap K K₂ δ * Y₂ ^ 2 = algebraMap K K₂ c * fP7mod12 p (algebraMap K K₂ lam₂) X₂) := by
  rintro ⟨hX, hY⟩
  have hd : ((2 : ℕ) : ℤ) ∣ (p : ℤ) + 1 := by omega
  have he₁' : ¬ ((2 : ℕ) : ℤ) ∣ e₁ := by have := Int.odd_iff.mp hoe₁; omega
  have he₂' : ¬ ((2 : ℕ) : ℤ) ∣ e₂ := by have := Int.odd_iff.mp hoe₂; omega
  obtain ⟨k₁, hk₁, hres₁⟩ := pv_read_order v w₁ e₁ hw₁ p 2 hp.pos Nat.prime_two hd he₁' δ
    Y₁ (algebraMap K K₁ lam₁ ^ 2) X₁ 1 0 (2 * n₁) (by simp)
    (pv_sq_order w₁ (hw₁ _ _ h₁)) (mul_neg_of_pos_of_neg he₁ (by omega))
    (pv_four hp7 hoe₁ ho₁) (by rw [one_mul]; exact hX)
  obtain ⟨k₂, hk₂, hres₂⟩ := pv_read_order v w₂ e₂ hw₂ p 2 hp.pos Nat.prime_two hd he₂' δ
    Y₂ (algebraMap K K₂ lam₂ ^ 2) X₂ (algebraMap K K₂ c) m (2 * n₂) (hw₂ _ _ hc)
    (pv_sq_order w₂ (hw₂ _ _ h₂)) (mul_neg_of_pos_of_neg he₂ (by omega))
    (pv_four hp7 hoe₂ ho₂) hY
  have heq := WithTop.coe_inj.mp (hk₁.symm.trans hk₂)
  rw [Int.odd_iff] at hm
  simp only [Int.ModEq, Nat.cast_ofNat] at hres₁ hres₂
  omega

private theorem pv_nonmultiple {ℓ p : ℕ} (hl : ℓ.Prime) (hd : (ℓ : ℤ) ∣ (p : ℤ) + 1)
    {e n m : ℤ} (he : ¬ (ℓ : ℤ) ∣ e) (hm : ¬ (ℓ : ℤ) ∣ m)
    (hn : n ≡ m [ZMOD ℓ]) : ¬ ((p : ℤ) + 1) ∣ e * n := by
  intro h
  have hdiv := ((Nat.prime_iff_prime_int.mp hl).dvd_mul.mp (hd.trans h)).resolve_left he
  exact hm (Int.modEq_zero_iff_dvd.mp (hn.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv)))

private theorem pv_separate {ℓ : ℕ} (hl : ℓ.Prime) (h4 : 3 < ℓ) {m a b : ℤ}
    (hm : ¬ (ℓ : ℤ) ∣ m) (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3) :
    ¬ a * m ≡ b * m [ZMOD ℓ] := by
  intro h
  rw [mul_comm a, mul_comm b] at h
  have hd := (pv_cancel hl hm h).dvd
  have hle := Int.le_of_dvd (by omega : 0 < b - a) hd
  omega

theorem prop_3_1_test_p1mod12_proof (p ℓ : ℕ) [CharP K p] (hp : p.Prime) (hp1 : p % 12 = 1)
    (hℓ : ℓ.Prime) (hℓp : ℓ ∣ (p + 1) / 2)
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra K K₁] [Algebra K K₂]
    (w₁ : AddValuation K₁ (WithTop ℤ)) (w₂ : AddValuation K₂ (WithTop ℤ)) (e₁ e₂ : ℤ)
    (he₁ : 0 < e₁) (hℓe₁ : ¬ (ℓ : ℤ) ∣ e₁) (he₂ : 0 < e₂) (hℓe₂ : ¬ (ℓ : ℤ) ∣ e₂)
    (hw₁ : ∀ (x : K) (k : ℤ), v x = k → w₁ (algebraMap K K₁ x) = ((e₁ * k : ℤ) : WithTop ℤ))
    (hw₂ : ∀ (x : K) (k : ℤ), v x = k → w₂ (algebraMap K K₂ x) = ((e₂ * k : ℤ) : WithTop ℤ))
    (c lam₁ lam₂ δ : K) (n₁ n₂ m : ℤ) (hc : v c = m) (hℓm : ¬ (ℓ : ℤ) ∣ m)
    (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0) (hm₁ : n₁ ≡ m [ZMOD ℓ])
    (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (hm₂ : n₂ ≡ m [ZMOD ℓ])
    (X₁ Y₁ : K₁) (X₂ Y₂ : K₂) :
    ¬ (algebraMap K K₁ δ * Y₁ ^ ℓ = fP1mod12 p (algebraMap K K₁ lam₁) X₁ ∧
      algebraMap K K₂ δ * Y₂ ^ ℓ =
        algebraMap K K₂ c ^ 2 * fP1mod12 p (algebraMap K K₂ lam₂) X₂) := by
  rintro ⟨hX, hY⟩
  have hd : (ℓ : ℤ) ∣ (p : ℤ) + 1 := by
    have hd' : ℓ ∣ p + 1 := hℓp.trans ⟨2, by omega⟩
    exact_mod_cast hd'
  have h4 : 3 < ℓ := by
    have h2 := hℓ.two_le
    by_contra! h
    rcases (show ℓ = 2 ∨ ℓ = 3 by omega) with rfl | rfl <;> omega
  obtain ⟨k₁, hk₁, hres₁⟩ := pv_read_order v w₁ e₁ hw₁ p ℓ hp.pos hℓ hd hℓe₁ δ
    Y₁ (algebraMap K K₁ lam₁) X₁ 1 0 n₁ (by simp)
    (hw₁ _ _ h₁) (mul_neg_of_pos_of_neg he₁ hn₁)
    (pv_nonmultiple hℓ hd hℓe₁ hℓm hm₁) (by rw [one_mul]; exact hX)
  obtain ⟨k₂, hk₂, hres₂⟩ := pv_read_order v w₂ e₂ hw₂ p ℓ hp.pos hℓ hd hℓe₂ δ
    Y₂ (algebraMap K K₂ lam₂) X₂ (algebraMap K K₂ c ^ 2) (2 * m) n₂
    (pv_sq_order w₂ (hw₂ _ _ hc)) (hw₂ _ _ h₂) (mul_neg_of_pos_of_neg he₂ hn₂)
    (pv_nonmultiple hℓ hd hℓe₂ hℓm hm₂) hY
  have heq := WithTop.coe_inj.mp (hk₁.symm.trans hk₂)
  subst k₂
  obtain ⟨a, ha, hka⟩ : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ k₁ ≡ a * m [ZMOD ℓ] := by
    rcases hres₁ with h | h
    · exact ⟨0, Or.inl rfl, by rw [zero_mul]; exact h⟩
    · rw [zero_add] at h
      exact ⟨1, Or.inr rfl, by rw [one_mul]; exact h.trans hm₁⟩
  obtain ⟨b, hb, hkb⟩ : ∃ b : ℤ, (b = 2 ∨ b = 3) ∧ k₁ ≡ b * m [ZMOD ℓ] := by
    rcases hres₂ with h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [show 3 * m = 2 * m + m by ring]
      exact h.trans (hm₂.add_left _)
  exact pv_separate hℓ h4 hℓm ha hb (hka.symm.trans hkb)

end H10FunctionFields
