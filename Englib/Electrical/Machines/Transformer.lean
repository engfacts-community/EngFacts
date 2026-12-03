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
# Transformers with losses and induction motors

## Main definitions

* `Transformer.efficiency`: share of the power delivered.
* `InductionMotor.torque`: torque as a function of the slip.

## Main statements

* `Transformer.efficiency_le`: **best load**: copper losses equal iron losses.
* `InductionMotor.torque_le`: **largest torque**; it does not depend on the resistance of the rotor.
* `InductionMotor.rotor_power`: heat in the rotor.

## Implementation notes

Steady state. Iron losses constant, copper losses grow with the square of the load.

## Tags

transformer, efficiency, induction motor, slip
-/

namespace Englib

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Efficiency at the load `x`: power delivered `S x`, iron losses `i`, copper losses `c x²`. -/
def Transformer.efficiency (S i c x : K) : K := S * x / (S * x + i + c * x ^ 2)

/-- **Best load**: the one where copper losses equal iron losses, `c b² = i`. -/
theorem Transformer.efficiency_le {S i c x b : K} (hS : 0 < S) (hi : 0 < i) (hc : 0 < c)
    (hx : 0 < x) (hb : 0 < b) (he : c * b ^ 2 = i) :
    efficiency S i c x ≤ efficiency S i c b := by
  unfold efficiency
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← he]
  have : S * b * (S * x + c * b ^ 2 + c * x ^ 2) - S * x * (S * b + c * b ^ 2 + c * b ^ 2) =
      S * b * c * (x - b) ^ 2 := by ring
  have : 0 ≤ S * b * c * (x - b) ^ 2 := by positivity
  linarith

/-- Torque at the slip `s`, up to a constant factor: rotor resistance `R`, reactance `X`. -/
def InductionMotor.torque (R X s : K) : K := s * R / (R ^ 2 + (s * X) ^ 2)

/-- **Largest torque**: `1 / (2 X)`, whatever the resistance. -/
theorem InductionMotor.torque_le {R X : K} (hR : 0 < R) (hX : 0 < X) (s : K) :
    torque R X s ≤ 1 / (2 * X) := by
  unfold torque
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg (R - s * X), show (R - s * X) ^ 2 = R ^ 2 + (s * X) ^ 2 - s * R * (2 * X) by
    ring]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- It is reached at the slip `R / X`. -/
theorem InductionMotor.torque_best {R X : K} (hR : R ≠ 0) (hX : X ≠ 0) (h2 : (2 : K) ≠ 0) :
    torque R X (R / X) = 1 / (2 * X) := by
  unfold torque
  rw [div_mul_cancel₀ _ hX, ← two_mul]
  field_simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Heat in the rotor** is the slip times the power that crosses the air gap: torque `T`, speed of
the field `w`, speed of the rotor `(1 - s) w`. -/
theorem InductionMotor.rotor_power (T w s : K) : T * w - T * ((1 - s) * w) = s * (T * w) := by
  ring

end Englib
