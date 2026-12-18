-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Defs.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Two pole tests

For a field `K` with an additive valuation `v : AddValuation K (WithTop ℤ)`:

* `f(X) = (1 + λ²) X⁴ + X + 1` with `v λ` negative and odd never vanishes and always has even order;
  hence `c z² = f_{λ₁}(X) f_{λ₂}(Y)` is impossible when `v c` is odd.
* `f(X) = λ X³ + X² + 1` with `v λ = n < 0`, `3 ∤ n` never vanishes and has order `≡ 0` or `≡ n`
  modulo `3`; hence the three equations `δ y_i³ = c^i f_{λ_i}(x_i)` are incompatible when
  `v c = m`, `3 ∤ m` and every `v λ_i ≡ m (mod 3)`.
-/

@[expose] public section

namespace H10FunctionFields

section TestsK

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- A nonzero element has an integer order. -/
theorem h2_exists_int_of_ne_zero {x : K} (hx : x ≠ 0) : ∃ k : ℤ, v x = k := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hx)
  exact ⟨k, hk.symm⟩

/-- An element of integer order is nonzero. -/
theorem h2_ne_zero_of_int {x : K} {k : ℤ} (hx : v x = k) : x ≠ 0 := by
  intro h0
  rw [h0, AddValuation.map_zero] at hx
  exact WithTop.top_ne_coe hx

/-- Orders add under multiplication. -/
theorem h2_val_mul {x y : K} {a b : ℤ} (hx : v x = a) (hy : v y = b) :
    v (x * y) = ((a + b : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_mul, hx, hy]
  norm_cast

/-- Order of a power. -/
theorem h2_val_pow {x : K} {k : ℤ} (hx : v x = k) (N : ℕ) :
    v (x ^ N) = ((N * k : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- If `v x = a` is strictly smaller than `v y`, then `v (x + y) = a`. -/
theorem h2_val_add_lt {x y : K} {a : ℤ} (hx : v x = a) (hy : (a : WithTop ℤ) < v y) :
    v (x + y) = a := by
  have h : v x < v y := by rw [hx]; exact hy
  rw [AddValuation.map_add_eq_of_lt_left v h, hx]

/-- The quartic test polynomial never vanishes and has even order. -/
theorem h2_fP3_val {lam : K} {n : ℤ} (hl : v lam = n) (hn : n < 0) (ho : Odd n) (X : K) :
    ∃ e : ℤ, Even e ∧ v (fP3 lam X) = e := by
  obtain ⟨r, hr⟩ := ho
  have hl2 : v (lam ^ 2) = ((2 * n : ℤ) : WithTop ℤ) := by
    rw [h2_val_pow v hl 2]; norm_num
  have ha : v (1 + lam ^ 2) = ((2 * n : ℤ) : WithTop ℤ) := by
    rw [add_comm]
    apply h2_val_add_lt v hl2
    rw [AddValuation.map_one]
    exact_mod_cast (by omega : 2 * n < 0)
  by_cases hX : X = 0
  · exact ⟨0, ⟨0, by ring⟩, by simp [fP3, hX]⟩
  obtain ⟨k, hk⟩ := h2_exists_int_of_ne_zero v hX
  have hlead : v ((1 + lam ^ 2) * X ^ 4) = ((2 * n + 4 * k : ℤ) : WithTop ℤ) := by
    rw [h2_val_mul v ha (h2_val_pow v hk 4)]; norm_num
  have hf : fP3 lam X = (1 + lam ^ 2) * X ^ 4 + (X + 1) := by unfold fP3; ring
  rw [hf]
  rcases le_or_gt k 0 with hk0 | hk0
  · refine ⟨2 * n + 4 * k, ⟨n + 2 * k, by ring⟩, ?_⟩
    apply h2_val_add_lt v hlead
    have h1 : (k : WithTop ℤ) ≤ v (X + 1) := by
      have := AddValuation.map_add v X 1
      rw [hk, AddValuation.map_one,
        min_eq_left (by exact_mod_cast hk0 : (k : WithTop ℤ) ≤ 0)] at this
      exact this
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * n + 4 * k < k)) h1
  · have hX1 : v (X + 1) = 0 := by
      rw [AddValuation.map_add_eq_of_lt_right v
        (by rw [hk, AddValuation.map_one]; exact_mod_cast hk0), AddValuation.map_one]
    rcases lt_or_gt_of_ne (show 2 * n + 4 * k ≠ 0 by omega) with hL | hL
    · refine ⟨2 * n + 4 * k, ⟨n + 2 * k, by ring⟩, ?_⟩
      apply h2_val_add_lt v hlead
      rw [hX1]; exact_mod_cast hL
    · refine ⟨0, ⟨0, by ring⟩, ?_⟩
      rw [AddValuation.map_add_eq_of_lt_right v (by rw [hX1, hlead]; exact_mod_cast hL), hX1]
      simp

/-- First quadratic test: `c z² = f_{λ₁}(X) f_{λ₂}(Y)` has no solution when `v λ₁, v λ₂` are
negative and odd and `v c` is odd. -/
theorem prop_3_1_test_p3_proof (c lam₁ lam₂ : K) (n₁ n₂ m : ℤ) (h₁ : v lam₁ = n₁) (hn₁ : n₁ < 0)
    (ho₁ : Odd n₁) (h₂ : v lam₂ = n₂) (hn₂ : n₂ < 0) (ho₂ : Odd n₂) (hc : v c = m) (hm : Odd m)
    (z X Y : K) : c * z ^ 2 ≠ fP3 lam₁ X * fP3 lam₂ Y := by
  intro heq
  obtain ⟨e₁, he₁, hv₁⟩ := h2_fP3_val v h₁ hn₁ ho₁ X
  obtain ⟨e₂, he₂, hv₂⟩ := h2_fP3_val v h₂ hn₂ ho₂ Y
  have hR := h2_val_mul v hv₁ hv₂
  rw [← heq] at hR
  have hz : z ≠ 0 := by
    rintro rfl
    exact h2_ne_zero_of_int v hR (by simp)
  obtain ⟨t, ht⟩ := h2_exists_int_of_ne_zero v hz
  rw [h2_val_mul v hc (h2_val_pow v ht 2)] at hR
  have hZ : m + 2 * t = e₁ + e₂ := by exact_mod_cast hR
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b₁, hb₁⟩ := he₁
  obtain ⟨b₂, hb₂⟩ := he₂
  omega

/-- The cubic test polynomial never vanishes and has order `≡ 0` or `≡ n` modulo `3`. -/
theorem h2_fP2_val {lam : K} {n : ℤ} (hl : v lam = n) (hn : n < 0) (h3 : ¬ (3 : ℤ) ∣ n) (X : K) :
    ∃ e : ℤ, (e % 3 = 0 ∨ e % 3 = n % 3) ∧ v (fP2 lam X) = e := by
  by_cases hX : X = 0
  · exact ⟨0, Or.inl rfl, by simp [fP2, hX]⟩
  obtain ⟨k, hk⟩ := h2_exists_int_of_ne_zero v hX
  have hlead : v (lam * X ^ 3) = ((n + 3 * k : ℤ) : WithTop ℤ) := by
    rw [h2_val_mul v hl (h2_val_pow v hk 3)]; norm_num
  have hX2 : v (X ^ 2) = ((2 * k : ℤ) : WithTop ℤ) := by
    rw [h2_val_pow v hk 2]; norm_num
  have hf : fP2 lam X = lam * X ^ 3 + (X ^ 2 + 1) := by unfold fP2; ring
  rw [hf]
  rcases le_or_gt k 0 with hk0 | hk0
  · refine ⟨n + 3 * k, Or.inr (by omega), ?_⟩
    apply h2_val_add_lt v hlead
    have h1 : ((2 * k : ℤ) : WithTop ℤ) ≤ v (X ^ 2 + 1) := by
      have := AddValuation.map_add v (X ^ 2) 1
      rw [hX2, AddValuation.map_one,
        min_eq_left (by exact_mod_cast (by omega : 2 * k ≤ 0) : ((2 * k : ℤ) : WithTop ℤ) ≤ 0)]
        at this
      exact this
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : n + 3 * k < 2 * k)) h1
  · have hX21 : v (X ^ 2 + 1) = 0 := by
      rw [AddValuation.map_add_eq_of_lt_right v (by
        rw [hX2, AddValuation.map_one]; exact_mod_cast (by omega : (0 : ℤ) < 2 * k)),
        AddValuation.map_one]
    rcases lt_or_gt_of_ne (show n + 3 * k ≠ 0 by omega) with hL | hL
    · refine ⟨n + 3 * k, Or.inr (by omega), ?_⟩
      apply h2_val_add_lt v hlead
      rw [hX21]; exact_mod_cast hL
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [AddValuation.map_add_eq_of_lt_right v (by rw [hX21, hlead]; exact_mod_cast hL), hX21]
      simp

/-- One equation `δ y³ = c^j f_λ(x)` forces `v δ ≡ j m + (0 or m)` modulo `3`. -/
theorem h2_cubic_eq_val (c δ lam x y : K) (m n : ℤ) (j : ℕ) (hc : v c = m) (h3m : ¬ (3 : ℤ) ∣ m)
    (hl : v lam = n) (hn : n < 0) (hnm : n ≡ m [ZMOD 3])
    (heq : δ * y ^ 3 = c ^ j * fP2 lam x) :
    ∃ d t e : ℤ, v δ = d ∧ (e % 3 = 0 ∨ e % 3 = m % 3) ∧ d + 3 * t = j * m + e := by
  rw [Int.ModEq] at hnm
  have h3n : ¬ (3 : ℤ) ∣ n := by omega
  obtain ⟨e, he, hv⟩ := h2_fP2_val v hl hn h3n x
  have hR := h2_val_mul v (h2_val_pow v hc j) hv
  rw [← heq] at hR
  have hne : δ * y ^ 3 ≠ 0 := h2_ne_zero_of_int v hR
  have hδ : δ ≠ 0 := left_ne_zero_of_mul hne
  have hy : y ≠ 0 := by
    intro h0
    apply hne
    rw [h0]
    ring
  obtain ⟨d, hd⟩ := h2_exists_int_of_ne_zero v hδ
  obtain ⟨t, ht⟩ := h2_exists_int_of_ne_zero v hy
  rw [h2_val_mul v hd (h2_val_pow v ht 3)] at hR
  have hZ : d + 3 * t = j * m + e := by exact_mod_cast hR
  exact ⟨d, t, e, hd, by omega, hZ⟩

/-- Fifth test: the three equations `δ y_i³ = c^i f_{λ_i}(x_i)` have no common solution. -/
theorem prop_3_1_test_p2_proof (c δ : K) (lam : Fin 3 → K) (n : Fin 3 → ℤ) (m : ℤ) (hc : v c = m)
    (h3m : ¬ (3 : ℤ) ∣ m) (hl : ∀ i, v (lam i) = n i) (hn : ∀ i, n i < 0)
    (hnm : ∀ i, n i ≡ m [ZMOD 3]) (x y : Fin 3 → K) :
    ¬ ∀ i : Fin 3, δ * y i ^ 3 = c ^ (i : ℕ) * fP2 (lam i) (x i) := by
  intro hall
  obtain ⟨d₀, t₀, e₀, hd₀, he₀, hr₀⟩ :=
    h2_cubic_eq_val v c δ (lam 0) (x 0) (y 0) m (n 0) 0 hc h3m (hl 0) (hn 0) (hnm 0) (hall 0)
  obtain ⟨d₁, t₁, e₁, hd₁, he₁, hr₁⟩ :=
    h2_cubic_eq_val v c δ (lam 1) (x 1) (y 1) m (n 1) 1 hc h3m (hl 1) (hn 1) (hnm 1) (hall 1)
  obtain ⟨d₂, t₂, e₂, hd₂, he₂, hr₂⟩ :=
    h2_cubic_eq_val v c δ (lam 2) (x 2) (y 2) m (n 2) 2 hc h3m (hl 2) (hn 2) (hnm 2) (hall 2)
  have h01 : d₀ = d₁ := by
    have h : ((d₀ : ℤ) : WithTop ℤ) = d₁ := by rw [← hd₀, hd₁]
    exact_mod_cast h
  have h02 : d₀ = d₂ := by
    have h : ((d₀ : ℤ) : WithTop ℤ) = d₂ := by rw [← hd₀, hd₂]
    exact_mod_cast h
  push_cast at hr₀ hr₁ hr₂
  omega

end TestsK

end H10FunctionFields
