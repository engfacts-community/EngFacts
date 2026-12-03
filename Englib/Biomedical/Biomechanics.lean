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
# Forces in the body

## Main definitions

* `Biomechanics.IsHeld`: forearm that holds a weight.

## Main statements

* `Biomechanics.IsHeld.muscle`: **force of the muscle**; `joint`: force in the joint.
* `Biomechanics.IsHeld.gt`: the muscle pulls more than the weight.

## Implementation notes

One muscle, pulling straight up, steady. Model only, **not medical advice**.

## Tags

biomechanics, lever, joint
-/

namespace Englib

namespace Biomechanics

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Forearm: weight `W` at the distance `b` from the elbow, muscle force `M` at the distance `a`,
force `J` of the joint. -/
structure IsHeld (W a b M J : K) : Prop where
  /-- Balance of turning. -/
  moment : M * a = W * b
  /-- Balance of forces. -/
  force : M = W + J

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Force of the muscle.** -/
theorem IsHeld.muscle {W a b M J : K} (h : IsHeld W a b M J) (ha : a ≠ 0) : M = W * (b / a) := by
  rw [mul_div_assoc', eq_div_iff ha, h.moment]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Force in the joint.** -/
theorem IsHeld.joint {W a b M J : K} (h : IsHeld W a b M J) (ha : a ≠ 0) :
    J = W * (b / a - 1) := by
  linear_combination h.muscle ha - h.force

/-- **The muscle pulls more than the weight** when it is nearer to the elbow. -/
theorem IsHeld.gt {W a b M J : K} (h : IsHeld W a b M J) (hW : 0 < W) (ha : 0 < a) (hb : a < b) :
    W < M ∧ 0 < J := by
  have : W < M := by
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hn) ha.le, mul_lt_mul_of_pos_left hb hW,
      h.moment]
  exact ⟨this, by linarith [h.force]⟩

end Biomechanics

end Englib
