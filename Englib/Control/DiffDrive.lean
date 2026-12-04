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
# Steering a robot with two wheels

A robot with two driven wheels of radius `r`, a distance `b` apart. Wheel speeds `ωR`, `ωL` give a
forward speed and a turning rate.

## Main definitions

* `DiffDrive.forward`: `r (ωR + ωL) / 2`.
* `DiffDrive.turn`: `r (ωR - ωL) / b`.
* `DiffDrive.right`, `DiffDrive.left`: wheel speeds for a forward speed `v` and a turning rate
  `Ω`.

## Main statements

* `DiffDrive.forward_wheels`, `DiffDrive.turn_wheels`: **the wheel speeds found give the motion
  asked**.
* `DiffDrive.turn_same`: equal wheel speeds go straight.
* `DiffDrive.forward_opposite`: opposite wheel speeds turn on the spot.

## Implementation notes

No wheel slip.

## Tags

differential drive, mobile robot, kinematics
-/

namespace Englib

namespace DiffDrive

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Forward speed (m/s). -/
def forward (r ωR ωL : K) : K := r * (ωR + ωL) / 2

/-- Turning rate (rad/s). -/
def turn (r b ωR ωL : K) : K := r * (ωR - ωL) / b

/-- Right wheel speed (rad/s) for a forward speed `v` and a turning rate `Ω`. -/
def right (r b v Ω : K) : K := (v + Ω * b / 2) / r

/-- Left wheel speed (rad/s). -/
def left (r b v Ω : K) : K := (v - Ω * b / 2) / r

/-- **The wheel speeds give the forward speed asked.** -/
theorem forward_wheels {r b v Ω : K} (hr : r ≠ 0) : forward r (right r b v Ω)
    (left r b v Ω) = v := by
  unfold forward right left
  field_simp
  ring

/-- **They give the turning rate asked.** -/
theorem turn_wheels {r b v Ω : K} (hr : r ≠ 0) (hb : b ≠ 0) :
    turn r b (right r b v Ω) (left r b v Ω) = Ω := by
  unfold turn right left
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Equal wheel speeds go straight. -/
theorem turn_same (r b ω : K) : turn r b ω ω = 0 := by
  simp [turn]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Opposite wheel speeds turn on the spot. -/
theorem forward_opposite (r ω : K) : forward r ω (-ω) = 0 := by
  simp [forward]

end DiffDrive

end Englib
