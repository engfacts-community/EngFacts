/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savings with compound interest

A sum `P` at a rate `r` a year grows to `P (1 + r)ⁿ` with compounding, `P (1 + n r)` without.

## Main definitions

* `Savings.compound`, `Savings.simple`.

## Main statements

* `Savings.simple_le_compound`: **compound interest is never less than simple interest**.
* `Savings.compound_mono`: a higher rate gives more.

## Tags

compound interest, savings, financial literacy
-/

namespace Englib

namespace Savings

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Compound growth. -/
def compound (P r : K) (n : ℕ) : K := P * (1 + r) ^ n

/-- Simple growth. -/
def simple (P r : K) (n : ℕ) : K := P * (1 + n * r)

/-- **Compound interest is never less than simple interest.** -/
theorem simple_le_compound {P r : K} (hP : 0 ≤ P) (hr : 0 ≤ r) (n : ℕ) :
    simple P r n ≤ compound P r n :=
  mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) hP

/-- A higher rate gives more. -/
theorem compound_mono {P r r' : K} (hP : 0 ≤ P) (hr : 0 ≤ r) (h : r ≤ r') (n : ℕ) :
    compound P r n ≤ compound P r' n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) hP

end Savings

end Englib
