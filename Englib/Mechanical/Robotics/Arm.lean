/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robot arm with two links

## Main definitions

* `Arm.x`, `Arm.y`: position of the hand.

## Main statements

* `Arm.dist_sq`: distance of the hand.
* `Arm.reach`: **it lies between the difference and the sum of the lengths**.
* `Arm.jacobian`: the arm loses a direction exactly when it is straight or folded.

## Implementation notes

Plane motion, rigid links, no limits of the joints.

## Tags

robot, kinematics, singularity
-/

open Real

namespace Englib

namespace Arm

/-- Position of the hand: lengths `l` and `m`, angles `a` and `b`. -/
noncomputable def x (l m a b : ℝ) : ℝ := l * cos a + m * cos (a + b)

/-- Position of the hand. -/
noncomputable def y (l m a b : ℝ) : ℝ := l * sin a + m * sin (a + b)

/-- Distance of the hand. -/
theorem dist_sq (l m a b : ℝ) :
    x l m a b ^ 2 + y l m a b ^ 2 = l ^ 2 + m ^ 2 + 2 * l * m * cos b := by
  have h1 := sin_sq_add_cos_sq a
  have h2 := sin_sq_add_cos_sq (a + b)
  have h3 : cos b = cos (a + b) * cos a + sin (a + b) * sin a := by
    rw [← cos_sub, add_sub_cancel_left]
  unfold x y
  rw [h3]
  linear_combination l ^ 2 * h1 + m ^ 2 * h2

/-- **Reach.** -/
theorem reach {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (a b : ℝ) :
    (l - m) ^ 2 ≤ x l m a b ^ 2 + y l m a b ^ 2 ∧
      x l m a b ^ 2 + y l m a b ^ 2 ≤ (l + m) ^ 2 := by
  rw [dist_sq]
  have h := mul_nonneg hl hm
  have h1 := mul_le_mul_of_nonneg_left (cos_le_one b) h
  have h2 := mul_le_mul_of_nonneg_left (neg_one_le_cos b) h
  constructor <;> linarith [show (l - m) ^ 2 = l ^ 2 + m ^ 2 - 2 * (l * m) by ring,
    show (l + m) ^ 2 = l ^ 2 + m ^ 2 + 2 * (l * m) by ring]

/-- **Determinant of the velocities** (of `x`, `y` with respect to `a`, `b`). -/
theorem jacobian (l m a b : ℝ) :
    (-(l * sin a) - m * sin (a + b)) * (m * cos (a + b)) -
      -(m * sin (a + b)) * (l * cos a + m * cos (a + b)) = l * m * sin b := by
  have h3 : sin b = sin (a + b) * cos a - cos (a + b) * sin a := by
    rw [← sin_sub, add_sub_cancel_left]
  rw [h3]
  ring

end Arm

end Englib
