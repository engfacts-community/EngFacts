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
# Slow steaming

A ship burns about `k V³` of fuel per hour at speed `V` (the cube law, with `k` fitted to the ship).
A voyage of length `d` takes `d / V` hours, so it uses `k V² d`.

## Main definitions

* `SlowSteaming.rate`: fuel per hour `k V³`.
* `SlowSteaming.trip`: fuel for a voyage, `rate × d / V`.

## Main statements

* `SlowSteaming.trip_eq`: **`trip = k V² d`**.
* `SlowSteaming.trip_mono`: a slower voyage never uses more fuel.

## Implementation notes

The cube law is an approximation near the design speed; `k` changes with draught, fouling and
weather. A slower voyage takes longer: the time cost is not counted.

## Tags

marine engineering, fuel, slow steaming
-/

namespace Englib

namespace SlowSteaming

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fuel per hour `k V³` at speed `V` (`k` fitted to the ship). -/
def rate (k V : K) : K := k * V ^ 3

/-- Fuel for a voyage of length `d` at speed `V`: `rate k V × d / V`. -/
def trip (k V d : K) : K := rate k V * (d / V)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A voyage uses `k V² d`.** -/
theorem trip_eq {k V d : K} (hV : V ≠ 0) : trip k V d = k * V ^ 2 * d := by
  unfold trip rate
  rw [mul_div_assoc', div_eq_iff hV]
  ring

/-- **Slower is cheaper per voyage**: `0 < V' ≤ V` uses no more fuel. -/
theorem trip_mono {k V V' d : K} (hk : 0 ≤ k) (hd : 0 ≤ d) (h0 : 0 < V') (h : V' ≤ V) :
    trip k V' d ≤ trip k V d := by
  rw [trip_eq h0.ne', trip_eq (h0.trans_le h).ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h 2) hk) hd

end SlowSteaming

end Englib
