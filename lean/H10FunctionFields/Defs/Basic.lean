-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Basic definitions

* `fP3`, `fP2mod3`, `fP7mod12`, `fP1mod12`, `fP2`: the polynomials `f_λ` of the five pole tests in the
  proof of Proposition 3.1, in the order of the paper (characteristic `3`; `p > 3`, `p ≡ 2 mod 3`;
  `p ≡ 7 mod 12`; `p ≡ 1 mod 12`; `p = 2`).
* `pairCombine u m [h₁, ..., hₙ]`: the iterated pairing `h₁^m - u (h₂^m - u (⋯)^m)^m` used in the proof of
  Corollary 6.6 to replace a conjunction of equations by one equation.
-/

@[expose] public section

namespace H10FunctionFields

variable {K : Type*} [Field K]

/-- First quadratic test (`p = 3`): `f_λ(X) = (1 + λ²) X⁴ + X + 1`. -/
def fP3 (lam X : K) : K := (1 + lam ^ 2) * X ^ 4 + X + 1

/-- Second quadratic test (`p > 3`, `p ≡ 2 mod 3`): `f_λ(X) = -λ² X⁴ / 12 + λ X² + X + 1`. -/
def fP2mod3 (lam X : K) : K := -(lam ^ 2 * X ^ 4) / 12 + lam * X ^ 2 + X + 1

/-- Third quadratic test (`p ≡ 7 mod 12`): `f_λ(X) = λ² X^(p+1) + X^p + 2X + 1`. -/
def fP7mod12 (p : ℕ) (lam X : K) : K := lam ^ 2 * X ^ (p + 1) + X ^ p + 2 * X + 1

/-- Fourth test (`p ≡ 1 mod 12`): `f_λ(X) = λ X^(p+1) + X^p + 2X + 1`. -/
def fP1mod12 (p : ℕ) (lam X : K) : K := lam * X ^ (p + 1) + X ^ p + 2 * X + 1

/-- Fifth test (`p = 2`): `f_λ(X) = λ X³ + X² + 1`. -/
def fP2 (lam X : K) : K := lam * X ^ 3 + X ^ 2 + 1

/-- The iterated pairing of Corollary 6.6: `pairCombine u m [] = 0` and
`pairCombine u m (h :: t) = h^m - u * (pairCombine u m t)^m`. -/
def pairCombine (u : K) (m : ℕ) : List K → K
  | [] => 0
  | h :: t => h ^ m - u * pairCombine u m t ^ m

end H10FunctionFields
