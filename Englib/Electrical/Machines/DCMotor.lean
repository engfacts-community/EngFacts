/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct current motors

## Main definitions

* `DCMotor.IsSteady`: motor at constant speed.

## Main statements

* `DCMotor.IsSteady.energy`: electric power is mechanical power plus heat.
* `DCMotor.IsSteady.speed_eq`: speed and torque.
* `DCMotor.IsSteady.power_le`: **largest mechanical power**.

## Implementation notes

Constant field, no iron losses nor friction.

## Tags

motor, torque, efficiency
-/

namespace Englib

namespace DCMotor

variable {K : Type} [Field K]

/-- Voltage `V`, resistance `R`, constant `k`, current `I`, speed `w`, torque `T`. -/
structure IsSteady (V R k I w T : K) : Prop where
  /-- Voltage balance. -/
  voltage : V = R * I + k * w
  /-- Torque. -/
  torque : T = k * I

namespace IsSteady

variable {V R k I w T : K}

/-- **Electric power is mechanical power plus heat.** -/
theorem energy (h : IsSteady V R k I w T) : V * I = T * w + R * I ^ 2 := by
  rw [h.voltage, h.torque]
  ring

/-- Speed and torque. -/
theorem speed_eq (h : IsSteady V R k I w T) (hk : k ≠ 0) : w = V / k - R * T / k ^ 2 := by
  rw [h.voltage, h.torque]
  field_simp
  ring

/-- **Largest mechanical power.** -/
theorem power_le [LinearOrder K] [IsStrictOrderedRing K] (h : IsSteady V R k I w T) (hR : 0 < R) :
    T * w ≤ V ^ 2 / (4 * R) := by
  rw [le_div_iff₀ (by linarith), h.voltage, h.torque]
  linarith [sq_nonneg (R * I - k * w),
    show (R * I + k * w) ^ 2 - k * I * w * (4 * R) = (R * I - k * w) ^ 2 by ring]

end IsSteady

end DCMotor

end Englib
