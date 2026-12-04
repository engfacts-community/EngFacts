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
# Draught and water density

A wall-sided ship floating at the draught `T` in water of density `ρ` floats at `T ρ / ρ'` in
water of density `ρ'`: it displaces the same mass.

## Main definitions

* `FreshWater.draught`: `T ρ / ρ'`.

## Main statements

* `FreshWater.same_mass`: the displaced mass is the same.
* `FreshWater.deeper`: **in less dense water, the ship floats deeper**.

## Implementation notes

Wall-sided hull near the waterline (a usual approximation for small changes).

## Tags

maritime, draught, fresh water allowance, density
-/

namespace Englib

namespace FreshWater

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Draught in the water of density `ρ'`. -/
def draught (T ρ ρ' : K) : K := T * ρ / ρ'

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The displaced mass is the same (waterplane area `A`). -/
theorem same_mass (A T ρ : K) {ρ' : K} (hρ' : ρ' ≠ 0) :
    ρ' * (A * draught T ρ ρ') = ρ * (A * T) := by
  unfold draught
  field_simp

/-- **In less dense water, the ship floats deeper.** -/
theorem deeper {T ρ ρ' : K} (hT : 0 < T) (hρ' : 0 < ρ') (h : ρ' < ρ) : T < draught T ρ ρ' := by
  unfold draught
  rw [lt_div_iff₀ hρ']
  nlinarith

end FreshWater

end Englib
