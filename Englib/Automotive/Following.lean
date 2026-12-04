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
# Keeping a safe gap

The car ahead brakes at once with a deceleration `aL`; the car behind, at the same speed `v`, reacts
after a time `t` and brakes with `aF`.

## Main definitions

* `Following.stopAt`: where a car stops.

## Main statements

* `Following.no_collision`: **if the gap is at least `v t` and the car behind brakes at least as
  hard, it stops behind the car ahead**.

## Implementation notes

Straight road, constant decelerations, same speed at the start. Lengths of the cars are inside the
positions.

## Tags

following distance, time gap, autonomous driving, ACC
-/

namespace Englib

namespace Following

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stopping position (m): position `x`, speed `v` (m/s), reaction time `t` (s), deceleration `a`
(m/s²). -/
def stopAt (x v t a : K) : K := x + v * t + v ^ 2 / (2 * a)

/-- **A gap of one reaction distance is enough if you brake at least as hard.** -/
theorem no_collision {xL xF v t aL aF : K} (haL : 0 < aL) (h : aL ≤ aF)
    (hgap : v * t ≤ xL - xF) : stopAt xF v t aF ≤ stopAt xL v 0 aL := by
  unfold stopAt
  have : v ^ 2 / (2 * aF) ≤ v ^ 2 / (2 * aL) :=
    div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  linarith

end Following

end Englib
