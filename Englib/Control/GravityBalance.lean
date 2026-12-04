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
# Gravity balancing of an assistive arm

An arm of mass `m` with its centre of mass at `l` from the pivot is held by a zero-length spring of
stiffness `k`, fixed at `a` above the pivot and at `b` along the arm. Both torques are proportional
to `c`, the cosine of the angle of the arm from the horizontal.

## Main definitions

* `GravityBalance.weightTorque`: `m g l c`.
* `GravityBalance.springTorque`: `k a b c`.
* `GravityBalance.stiffness`: `m g l / (a b)`.

## Main statements

* `GravityBalance.balanced`: **with `k a b = m g l`, the torques are equal at every angle**.
* `GravityBalance.stiffness_balanced`: the stiffness `stiffness` achieves it.

## Implementation notes

A zero-length spring (its force is `k` times its full length) is built with a cable and pulley.

## Tags

assistive technology, gravity balancing, zero-length spring, exoskeleton
-/

namespace Englib

namespace GravityBalance

variable {K : Type} [Field K]

/-- Torque (N m) of the weight. -/
def weightTorque (m g l c : K) : K := m * g * l * c

/-- Torque (N m) of the spring. -/
def springTorque (k a b c : K) : K := k * a * b * c

/-- Spring stiffness (N/m) that balances the arm. -/
def stiffness (m g l a b : K) : K := m * g * l / (a * b)

/-- **With `k a b = m g l`, the torques are equal at every angle.** -/
theorem balanced {k a b m g l : K} (h : k * a * b = m * g * l) (c : K) :
    springTorque k a b c = weightTorque m g l c := by
  unfold springTorque weightTorque
  rw [h]

/-- The stiffness `stiffness` balances the arm. -/
theorem stiffness_balanced (m g l : K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    stiffness m g l a b * a * b = m * g * l := by
  unfold stiffness
  field_simp

end GravityBalance

end Englib
