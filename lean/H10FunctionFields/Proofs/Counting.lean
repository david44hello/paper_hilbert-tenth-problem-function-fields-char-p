-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Counting lemmas

Elementary counting and arithmetic behind the ramification count (Riemann–Hurwitz), the degree
comparison, and the height estimate.

* `lem_4_1_proof`: if every fibre over `Ys` has total multiplicity `D` and `∑ (e - 1) ≤ 2D + 2g - 2`,
  then at least `(|Ys| - (4 + 4g)) D` points over `Ys` are unramified, and at most `(2 + 2g) D` points
  are ramified.
* `prop_4_2_count_proof`: the two degree inequalities are incompatible for `q ≥ Q ≥ 10H + 25`.
* `prop_4_3_height_proof`: the height inequality `h(x) ≤ M h(u)`.
-/

@[expose] public section

namespace H10FunctionFields

section Counting

/-- Summing the fibre multiplicities over `Ys`: the points of `S` lying over `Ys` carry total
multiplicity `|Ys| D`. -/
theorem h3_sum_over_fibres {P Y : Type*} [DecidableEq Y] (D : ℕ) (S : Finset P)
    (Ys : Finset Y) (f : P → Y) (e : P → ℕ)
    (hfib : ∀ y ∈ Ys, ∑ x ∈ S.filter (fun x => f x = y), e x = D) :
    ∑ x ∈ S.filter (fun x => f x ∈ Ys), e x = Ys.card * D := by
  rw [← Finset.sum_fiberwise_eq_sum_filter S Ys f e]
  exact Finset.sum_const_nat hfib

/-- Pointwise bound: a multiplicity `e ≥ 1` is at most `[e = 1] + 2 (e - 1)`. -/
theorem h3_pointwise_le (n : ℕ) (hn : 1 ≤ n) :
    n ≤ (if n = 1 then 1 else 0) + 2 * (n - 1) := by
  split_ifs <;> omega

/-- Pointwise bound: for `e ≥ 1`, the indicator of `e ≠ 1` is at most `e - 1`. -/
theorem h3_indicator_le (n : ℕ) (hn : 1 ≤ n) :
    (if n ≠ 1 then 1 else 0) ≤ n - 1 := by
  split_ifs <;> omega

/-- The total multiplicity over `Ys` is at most the number of unramified points over `Ys` plus twice
the total ramification `∑ (e - 1)`. -/
theorem h3_total_le {P Y : Type*} [DecidableEq Y] (S : Finset P) (Ys : Finset Y) (f : P → Y)
    (e : P → ℕ) (he : ∀ x ∈ S, 1 ≤ e x) :
    ∑ x ∈ S.filter (fun x => f x ∈ Ys), e x ≤
      (S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card + 2 * ∑ x ∈ S, (e x - 1) := by
  have hsub : S.filter (fun x => f x ∈ Ys) ⊆ S := Finset.filter_subset _ _
  calc ∑ x ∈ S.filter (fun x => f x ∈ Ys), e x
      ≤ ∑ x ∈ S.filter (fun x => f x ∈ Ys), ((if e x = 1 then 1 else 0) + 2 * (e x - 1)) :=
        Finset.sum_le_sum fun x hx => h3_pointwise_le (e x) (he x (hsub hx))
    _ = ((S.filter (fun x => f x ∈ Ys)).filter (fun x => e x = 1)).card +
          2 * ∑ x ∈ S.filter (fun x => f x ∈ Ys), (e x - 1) := by
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.mul_sum]
    _ ≤ (S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card + 2 * ∑ x ∈ S, (e x - 1) := by
        rw [Finset.filter_filter]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hsub)) _

/-- The number of ramified points is at most the total ramification `∑ (e - 1)`. -/
theorem h3_card_ramified_le {P : Type*} (S : Finset P) (e : P → ℕ) (he : ∀ x ∈ S, 1 ≤ e x) :
    (S.filter (fun x => e x ≠ 1)).card ≤ ∑ x ∈ S, (e x - 1) := by
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun x hx => h3_indicator_le (e x) (he x hx)

/-- Counting from the Riemann–Hurwitz bound: many unramified points over `Ys`, few ramified points. -/
theorem lem_4_1_proof {P Y : Type*} [DecidableEq Y] (g D : ℕ) (hD : 0 < D) (S : Finset P)
    (Ys : Finset Y) (f : P → Y) (e : P → ℕ) (he : ∀ x ∈ S, 1 ≤ e x)
    (hfib : ∀ y ∈ Ys, ∑ x ∈ S.filter (fun x => f x = y), e x = D)
    (hRH : ∑ x ∈ S, (e x - 1) ≤ 2 * D + 2 * g - 2) :
    ((Ys.card : ℤ) - (4 + 4 * g)) * D ≤ ((S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card : ℤ) ∧
      (S.filter (fun x => e x ≠ 1)).card ≤ (2 + 2 * g) * D := by
  have hgD : g ≤ g * D := Nat.le_mul_of_pos_right g hD
  have hRH' : ∑ x ∈ S, (e x - 1) ≤ 2 * D + 2 * (g * D) := by omega
  constructor
  · have htot := h3_total_le S Ys f e he
    rw [h3_sum_over_fibres D S Ys f e hfib] at htot
    have hN : Ys.card * D ≤ (S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card +
        (4 + 4 * g) * D := by
      nlinarith
    have hZ : ((Ys.card * D : ℕ) : ℤ) ≤
        (((S.filter (fun x => f x ∈ Ys ∧ e x = 1)).card + (4 + 4 * g) * D : ℕ) : ℤ) := by
      exact_mod_cast hN
    push_cast at hZ
    linarith
  · have hram := h3_card_ramified_le S e he
    nlinarith

/-- The two degree inequalities are incompatible for positive degrees when `q ≥ Q ≥ 10H + 25`. -/
theorem prop_4_2_count_proof (g Q q Dx Du : ℕ) (hQ : 10 * (4 + 4 * g) + 25 ≤ Q) (hq : Q ≤ q)
    (hDx : 0 < Dx) (hDu : 0 < Du) (h₁ : (Q - (4 + 4 * g)) * Dx ≤ (q + 1) * Du)
    (h₂ : (q - (4 + 4 * g)) * Du ≤ (2 + 2 * g) * Dx) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, Q = (4 + 4 * g) + a := ⟨Q - (4 + 4 * g), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = (4 + 4 * g) + b := ⟨q - (4 + 4 * g), by omega⟩
  rw [Nat.add_sub_cancel_left] at h₁ h₂
  have ha : 9 * (4 + 4 * g) + 25 ≤ a := by omega
  have hab : a ≤ b := by omega
  have key : a * b * Dx ≤ (4 + 4 * g + b + 1) * (2 + 2 * g) * Dx := by
    calc a * b * Dx = (a * Dx) * b := by ring
      _ ≤ ((4 + 4 * g + b + 1) * Du) * b := Nat.mul_le_mul_right _ h₁
      _ = (4 + 4 * g + b + 1) * (b * Du) := by ring
      _ ≤ (4 + 4 * g + b + 1) * ((2 + 2 * g) * Dx) := Nat.mul_le_mul_left _ h₂
      _ = (4 + 4 * g + b + 1) * (2 + 2 * g) * Dx := by ring
  have key2 : a * b ≤ (4 + 4 * g + b + 1) * (2 + 2 * g) := Nat.le_of_mul_le_mul_right key hDx
  have hb : (9 * (4 + 4 * g) + 25) * b ≤ a * b := Nat.mul_le_mul_right b ha
  have hgb : g * a ≤ g * b := Nat.mul_le_mul_left g hab
  have hga : g * (9 * (4 + 4 * g) + 25) ≤ g * a := Nat.mul_le_mul_left g ha
  nlinarith

/-- The height estimate `h(x) ≤ M h(u)`. -/
theorem prop_4_3_height_proof (g Q q M p hx hu hB : ℕ) (hQ : 10 * (4 + 4 * g) + 25 ≤ Q)
    (hqQ : Q ≤ q) (hqM : q ≤ M) (hp : 1 ≤ p) (h₁ : (Q - (4 + 4 * g)) * hB ≤ (q + 1) * hu)
    (h₂ : p * hx ≤ hB + hu) : hx ≤ M * hu := by
  have hQH : 2 ≤ Q - (4 + 4 * g) := by omega
  have hB2 : 2 * hB ≤ (q + 1) * hu := le_trans (Nat.mul_le_mul_right hB hQH) h₁
  have hxp : hx ≤ p * hx := Nat.le_mul_of_pos_left hx hp
  have hqhu : (q + 3) * hu ≤ 2 * q * hu := Nat.mul_le_mul_right hu (by omega)
  have hMhu : q * hu ≤ M * hu := Nat.mul_le_mul_right hu hqM
  nlinarith

end Counting

end H10FunctionFields
