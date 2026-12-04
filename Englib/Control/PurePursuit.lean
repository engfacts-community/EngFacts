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
# Steering to a point (pure pursuit)

A vehicle at the origin, heading along `x`, aims at a point `(x, y)` ahead. Pure pursuit steers on
the circle tangent to the heading that passes through that point.

## Main definitions

* `PurePursuit.curvature`: `2 y / (x² + y²)`.
* `PurePursuit.steerTan`: tangent of the steering angle for a wheelbase `L` (bicycle model).

## Main statements

* `PurePursuit.on_circle`: **the arc passes exactly through the goal**.

## Implementation notes

Geometry only: no tyre slip, no speed limit on the steering.

## Tags

pure pursuit, path tracking, autonomous vehicle, curvature
-/

namespace Englib

namespace PurePursuit

variable {K : Type} [Field K] [CharZero K]

/-- Curvature (1/m) of the arc to `(x, y)` (m), in the vehicle frame. -/
def curvature (x y : K) : K := 2 * y / (x ^ 2 + y ^ 2)

omit [CharZero K] in
/-- Tangent of the steering angle for a wheelbase `L` (m). -/
def steerTan (L κ : K) : K := L * κ

/-- **The circle of radius `1 / κ`, centred on the side of the goal, passes through it.** -/
theorem on_circle {x y : K} (hy : y ≠ 0) :
    x ^ 2 + (y - 1 / curvature x y) ^ 2 = (1 / curvature x y) ^ 2 := by
  unfold curvature
  field_simp
  ring

end PurePursuit

end Englib
