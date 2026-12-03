/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping a car

## Main definitions

* `Braking.Design`, `Braking.Design.Check`: exact check of a stopping distance.

## Main statements

* `Braking.travel_le`: distance while braking; `Braking.speed_sq`: what is left of the speed.
* `Braking.double`: **twice the speed, four times the braking distance**.
* `Braking.Design.stops`: what the check proves.

## Implementation notes

Straight, flat road; the same grip all along. The grip must come from measurements on the worst road
and tyres.

## Tags

braking, stopping distance
-/

namespace Englib

namespace Braking

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Distance covered after a time `t` of braking: speed `v`, slowing down `a`. -/
def travel (v a t : K) : K := v * t - a * t ^ 2 / 2

/-- **The braking distance** is at most `v² / (2 a)`, reached when the car stops. -/
theorem travel_le {v a : K} (ha : 0 < a) (t : K) : travel v a t ≤ v ^ 2 / (2 * a) := by
  rw [travel, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (v - a * t)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Speed left after the distance `travel`. -/
theorem speed_sq (v a t : K) [NeZero (2 : K)] :
    (v - a * t) ^ 2 = v ^ 2 - 2 * a * travel v a t := by
  have : (2 : K) ≠ 0 := NeZero.ne 2
  unfold travel
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Twice the speed, four times the braking distance.** -/
theorem double (v a : K) : (2 * v) ^ 2 / (2 * a) = 4 * (v ^ 2 / (2 * a)) := by ring

/-- Car to check. -/
structure Design where
  /-- Largest speed. -/
  speed : ℚ
  /-- Longest reaction time. -/
  reaction : ℚ
  /-- Smallest slowing down (grip times gravity). -/
  slowing : ℚ
  /-- Free distance. -/
  distance : ℚ

namespace Design

variable (c : Design)

/-- Longest stopping distance. -/
def stopping : ℚ := c.speed * c.reaction + c.speed ^ 2 / (2 * c.slowing)

/-- **Exact check.** -/
def Check : Prop :=
  0 ≤ c.speed ∧ 0 ≤ c.reaction ∧ 0 < c.slowing ∧ c.stopping ≤ c.distance

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The car stops in time**: at no moment does it go beyond the free distance. -/
theorem stops (h : c.Check) {v r a t : ℝ} (v0 : 0 ≤ v) (hv : v ≤ c.speed) (r0 : 0 ≤ r)
    (hr : r ≤ c.reaction) (ha : (c.slowing : ℝ) ≤ a) : v * r + travel v a t ≤ c.distance := by
  obtain ⟨s0, -, l0, hd⟩ := h
  have l0' : (0 : ℝ) < c.slowing := by exact_mod_cast l0
  have s0' : (0 : ℝ) ≤ c.speed := by exact_mod_cast s0
  have hd' : (c.speed : ℝ) * c.reaction + (c.speed : ℝ) ^ 2 / (2 * c.slowing) ≤ c.distance := by
    have := (Rat.cast_le (K := ℝ)).mpr hd
    simp only [stopping] at this
    push_cast at this
    exact this
  have h1 := travel_le (l0'.trans_le ha) (v := v) t
  have h2 : v ^ 2 / (2 * a) ≤ (c.speed : ℝ) ^ 2 / (2 * c.slowing) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ v0 hv 2) (by linarith) (by linarith)
  have h3 := mul_le_mul hv hr r0 s0'
  linarith

end Design

end Braking

end Englib
