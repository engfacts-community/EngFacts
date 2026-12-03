/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gears and bolts

## Main definitions

* `Machine.train`: speed after a train of gears.
* `Machine.Joint`: two parts clamped by a bolt.

## Main statements

* `Machine.train_eq`: the speeds follow the product of the ratios; `torque_power`: power is kept.
* `Machine.Joint.closed_iff`: **the joint stays closed exactly when the preload is large enough**.
* `Machine.Joint.bolt_le`: the bolt feels only a part of the load.

## Implementation notes

Ideal gears without friction; linear springs for bolt and parts, load along the bolt.

## Tags

gears, bolt, preload
-/

namespace Englib

namespace Machine

variable {K : Type} [Field K]

/-- Speed after gear pairs with teeth `(driving, driven)`. Directions are not counted. -/
def train (speed : K) (l : List (K × K)) : K := l.foldl (fun s p => s * (p.1 / p.2)) speed

theorem train_eq (speed : K) (l : List (K × K)) :
    train speed l = speed * (l.map fun p => p.1 / p.2).prod := by
  induction l generalizing speed with
  | nil => simp [train]
  | cons p t ih =>
    change train (speed * (p.1 / p.2)) t = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

/-- **Power is kept**: equal forces at the teeth, radii in proportion to the teeth. -/
theorem torque_power {a b f s : K} (hb : b ≠ 0) : (f * a) * s = (f * b) * (s * (a / b)) := by
  field_simp

/-- A joint: preload `F`, stiffness of the bolt `kb` and of the parts `kp`, load `P`, stretch `x`
caused by the load. -/
structure Joint (F kb kp P x : K) : Prop where
  /-- The bolt force `F + kb x` carries the load and the clamping `F - kp x`. -/
  balance : F + kb * x = P + (F - kp * x)

namespace Joint

variable {F kb kp P x : K}

theorem stretch_eq (h : Joint F kb kp P x) (hk : kb + kp ≠ 0) : x = P / (kb + kp) := by
  rw [eq_div_iff hk]
  linear_combination h.balance

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The joint stays closed exactly when the preload is large enough.** -/
theorem closed_iff (h : Joint F kb kp P x) (hk : 0 < kb + kp) :
    0 ≤ F - kp * x ↔ kp / (kb + kp) * P ≤ F := by
  rw [h.stretch_eq hk.ne', sub_nonneg, mul_div_assoc', div_mul_eq_mul_div]

/-- **The bolt feels only a part of the load.** -/
theorem bolt_le (h : Joint F kb kp P x) (hb : 0 < kb) (hp : 0 ≤ kp) (hP : 0 ≤ P) :
    F + kb * x ≤ F + P := by
  have hk : 0 < kb + kp := by linarith
  rw [h.stretch_eq hk.ne', mul_div_assoc', add_le_add_iff_left, div_le_iff₀ hk]
  have := mul_nonneg hP hp
  linarith

end Joint

end Machine

end Englib
