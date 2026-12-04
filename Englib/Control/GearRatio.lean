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
# Choosing a gear ratio for a motor

A motor of inertia `Jm` and torque `T` drives a load of inertia `JL` through a gear of ratio `n`
(motor turns per load turn). The load accelerates at `n T / (JL + n² Jm)`.

## Main definitions

* `GearRatio.accel`: acceleration of the load.

## Main statements

* `GearRatio.best_ratio`: **the ratio with `n₀² Jm = JL` (inertia matching) gives the highest
  acceleration**.

## Implementation notes

Rigid, lossless gear; friction and the inertia of the gear itself are not included.

## Tags

gear ratio, inertia matching, servo motor, mechatronics
-/

namespace Englib

namespace GearRatio

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Load acceleration (rad/s²): torque `T` (N m), inertias `JL`, `Jm` (kg m²), ratio `n`. -/
def accel (T JL Jm n : K) : K := n * T / (JL + n ^ 2 * Jm)

/-- **Inertia matching gives the highest acceleration.** -/
theorem best_ratio {T JL Jm n₀ n : K} (hT : 0 ≤ T) (hJm : 0 < Jm) (hn₀ : 0 < n₀)
    (h : n₀ ^ 2 * Jm = JL) : accel T JL Jm n ≤ accel T JL Jm n₀ := by
  unfold accel
  rw [← h, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hT hJm.le) hn₀.le) (sq_nonneg (n - n₀))]

end GearRatio

end Englib
