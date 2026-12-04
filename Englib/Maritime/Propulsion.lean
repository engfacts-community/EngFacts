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
# Engine power for a ship

The hull needs the effective power `R v`. The engine gives more, because of the hull, propeller,
rotation and shaft efficiencies.

## Main definitions

* `Propulsion.effective`: `R v`.
* `Propulsion.brake`: `R v / (ηH ηO ηR ηS)`.
* `Propulsion.cube`: the cube law `c v³` (resistance grows as `v²`).

## Main statements

* `Propulsion.effective_le_brake`: the engine gives at least the effective power.
* `Propulsion.cube_speed`: **10 % more speed costs 33.1 % more power** under the cube law.

## Implementation notes

`ηH` alone can exceed 1; only the product is assumed at most 1.

## Tags

ship propulsion, effective power, brake power, admiralty
-/

namespace Englib

namespace Propulsion

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Effective power (W): resistance `R` (N), speed `v` (m/s). -/
def effective (R v : K) : K := R * v

/-- Brake power (W) with hull `ηH`, open-water `ηO`, relative rotative `ηR`, shaft `ηS`
efficiencies. -/
def brake (R v ηH ηO ηR ηS : K) : K := effective R v / (ηH * ηO * ηR * ηS)

/-- Cube law: power at speed `v`. -/
def cube (c v : K) : K := c * v ^ 3

/-- The engine gives at least the effective power. -/
theorem effective_le_brake {R v ηH ηO ηR ηS : K} (hP : 0 ≤ effective R v)
    (h0 : 0 < ηH * ηO * ηR * ηS) (h1 : ηH * ηO * ηR * ηS ≤ 1) :
    effective R v ≤ brake R v ηH ηO ηR ηS := by
  unfold brake
  rw [le_div_iff₀ h0]
  nlinarith

/-- **10 % more speed, 33.1 % more power.** -/
theorem cube_speed (c v : K) : cube c (11 / 10 * v) = 1331 / 1000 * cube c v := by
  unfold cube
  ring

end Propulsion

end Englib
