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
# Moving an axis from A to B

A trapezoidal move accelerates at `a` up to the speed `v`, cruises, then brakes at `a`.

## Main definitions

* `MotionProfile.distance`: `v² / a + v tc` for a cruise time `tc`.
* `MotionProfile.cruise`: cruise time to cover `d`.
* `MotionProfile.time`: total time.

## Main statements

* `MotionProfile.distance_cruise`: **the move covers exactly `d`**.
* `MotionProfile.cruise_nonneg_iff`: the cruise exists exactly when `d ≥ v² / a` (otherwise the
  profile is a triangle).
* `MotionProfile.time_cruise`: the total time is `d / v + v / a`.

## Implementation notes

Same acceleration and deceleration; jerk is not limited.

## Tags

motion profile, trapezoidal, robot, servo axis
-/

namespace Englib

namespace MotionProfile

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Distance (m): speed `v` (m/s), acceleration `a` (m/s²), cruise time `tc` (s). -/
def distance (v a tc : K) : K := v ^ 2 / a + v * tc

/-- Total time (s). -/
def time (v a tc : K) : K := 2 * v / a + tc

/-- Cruise time to cover `d`. -/
def cruise (d v a : K) : K := d / v - v / a

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The move covers exactly `d`.** -/
theorem distance_cruise {d v a : K} (hv : v ≠ 0) (ha : a ≠ 0) : distance v a
    (cruise d v a) = d := by
  unfold distance cruise
  field_simp
  ring

/-- The cruise exists exactly when `d ≥ v² / a`. -/
theorem cruise_nonneg_iff {d v a : K} (hv : 0 < v) (ha : 0 < a) :
    0 ≤ cruise d v a ↔ v ^ 2 / a ≤ d := by
  unfold cruise
  rw [sub_nonneg, div_le_div_iff₀ ha hv, div_le_iff₀ ha, sq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The total time is `d / v + v / a`. -/
theorem time_cruise {d v a : K} (ha : a ≠ 0) : time v a (cruise d v a) = d / v + v / a := by
  unfold time cruise
  field_simp
  ring

end MotionProfile

end Englib
