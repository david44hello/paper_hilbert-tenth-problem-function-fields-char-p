-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import H10FunctionFields.Proofs.Expansion
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic

/-! # Filling the required residue classes with powers

For a modulus `D * N`, the residues congruent to one modulo `D` are
distinguished by the quotient of their least representatives by `D`.
A power sequence of order `N` must therefore attain them all.
-/

@[expose] public section

namespace H10FunctionFields

private theorem pv_count_residues {D N g : ℕ} (hD : 0 < D) (hN : 0 < N)
    (hg : g ≡ 1 [MOD D]) (ho : orderOf (g : ZMod (D * N)) = N)
    (x : ℕ) (hx : x ≡ 1 [MOD D]) : ∃ e : ℕ, g ^ e ≡ x [MOD D * N] := by
  let q (z : ℕ) : Fin N := ⟨z % (D * N) / D, by
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm N D]
    exact Nat.mod_lt z (mul_pos hD hN)⟩
  have hq (a b : ℕ) (hab : a ≡ b [MOD D]) (he : q a = q b) : a ≡ b [MOD D * N] := by
    have he' : a % (D * N) / D = b % (D * N) / D := congrArg Fin.val he
    have he'' : a % (D * N) % D = b % (D * N) % D := by
      rw [Nat.mod_mod_of_dvd a (dvd_mul_right D N), Nat.mod_mod_of_dvd b (dvd_mul_right D N)]
      exact hab
    exact (Nat.mod_add_div _ D).symm.trans
      ((congrArg₂ (· + ·) he'' (congrArg (D * ·) he')).trans (Nat.mod_add_div _ D))
  have hp (e : ℕ) : g ^ e ≡ 1 [MOD D] := by simpa using hg.pow e
  let f (i : Fin N) := q (g ^ i.val)
  have hinj : Function.Injective f := by
    intro i j h
    have he := hq _ _ ((hp i.val).trans (hp j.val).symm) h
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow] at he
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := (g : ZMod (D * N))) _ _ he
    · exact show i.val < orderOf (g : ZMod (D * N)) from ho.symm ▸ i.isLt
    · exact show j.val < orderOf (g : ZMod (D * N)) from ho.symm ▸ j.isLt
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj (q x)
  exact ⟨i.val, hq _ _ ((hp _).trans hx.symm) hi⟩

private theorem pv_fill {ℓ g s : ℕ} [hℓ : Fact ℓ.Prime] (hg : 1 < g)
    (hlift : ∀ a : ℕ, padicValNat ℓ (g ^ (ℓ ^ a) - 1) = s + a)
    (j x : ℕ) (hx : x ≡ 1 [MOD ℓ ^ s]) : ∃ e : ℕ, g ^ e ≡ x [MOD ℓ ^ j] := by
  have hl := hℓ.out.pos
  have hpow (a k : ℕ) : g ^ (ℓ ^ a) ≡ 1 [MOD ℓ ^ k] ↔ k ≤ s + a := by
    have h := Nat.one_lt_pow (pow_ne_zero a hl.ne') hg
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h.le, padicValNat_dvd_iff_le (by omega), hlift]
  by_cases hj : j ≤ s
  · exact ⟨0, by rw [pow_zero]; exact hx.symm.of_dvd (pow_dvd_pow ℓ hj)⟩
  obtain ⟨a, rfl⟩ : ∃ a, j = s + (a + 1) := ⟨j - s - 1, by omega⟩
  have hbase : g ≡ 1 [MOD ℓ ^ s] := by simpa using (hpow 0 s).mpr (by omega)
  rw [pow_add]
  apply pv_count_residues (pow_pos hl s) (pow_pos hl (a + 1)) hbase _ x hx
  rw [← pow_add]
  apply orderOf_eq_prime_pow
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff, hpow]
    omega
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff, hpow]

theorem sec_5_3_units_fill_odd_proof (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j x : ℕ)
    (hx : x ≡ 1 [MOD 2 ^ padicValNat 2 (p ^ 2 - 1)]) :
    ∃ e : ℕ, (p ^ 2) ^ e ≡ x [MOD 2 ^ j] := by
  exact pv_fill (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt)
    (sec_5_3_lte_odd_proof p hp hp2) j x hx

theorem sec_5_3_units_fill_two_proof (j x : ℕ) (hx : x ≡ 1 [MOD 3]) :
    ∃ e : ℕ, 4 ^ e ≡ x [MOD 3 ^ j] := by
  exact pv_fill (ℓ := 3) (s := 1) (g := 4) (by decide)
    sec_5_3_lte_two_proof j x (by simpa using hx)

end H10FunctionFields
