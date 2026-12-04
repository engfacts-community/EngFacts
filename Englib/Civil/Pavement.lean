/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pavement damage from axle loads

One pass of an axle of load `P` does `(P / Ps)ⁿ` times the damage of a standard axle `Ps`. The
exponent `n` comes from the road test the user relies on; 4 (the "fourth power law" of the AASHO
Road Test) is common.

## Main definitions

* `Pavement.factor`: `(P / Ps)ⁿ`.

## Main statements

* `Pavement.factor_mul`: `k` times the load, `kⁿ` times the damage.
* `Pavement.split_le`: **for `n ≥ 1`, two axles of half the load do no more damage than one**.

## Implementation notes

An empirical law; the design method of the road owner decides.

## Tags

pavement, axle load, equivalent standard axle, fourth power law
-/

namespace Englib

namespace Pavement

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Damage of one pass relative to the standard axle. -/
def factor (P Ps : K) (n : ℕ) : K := (P / Ps) ^ n

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `k` times the load, `kⁿ` times the damage. -/
theorem factor_mul (k P Ps : K) (n : ℕ) : factor (k * P) Ps n = k ^ n * factor P Ps n := by
  unfold factor
  rw [mul_div_assoc, mul_pow]

/-- **Two axles of half the load do no more damage than one.** -/
theorem split_le {P Ps : K} {n : ℕ} (h : 0 ≤ P / Ps) (hn : 1 ≤ n) :
    2 * factor (P / 2) Ps n ≤ factor P Ps n := by
  unfold factor
  have e : (P / 2 / Ps) ^ n = (P / Ps) ^ n / 2 ^ n := by rw [div_right_comm, div_pow]
  have h2 : (2 : K) ≤ 2 ^ n := by
    calc (2 : K) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hx : 0 ≤ (P / Ps) ^ n := pow_nonneg h n
  rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Pavement

end Englib
