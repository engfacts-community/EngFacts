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
# Changing orbit

## Main definitions

* `Transfer.IsEllipse`: lowest and highest points of an orbit.

## Main statements

* `Transfer.IsEllipse.speed_low`, `speed_high`: **speeds on the way** (Hohmann transfer).
* `Transfer.IsEllipse.faster`: an engine push is needed to leave the low orbit.

## Implementation notes

One round planet, short engine pushes in the direction of flight.

## Tags

orbit, Hohmann transfer
-/

namespace Englib

namespace Transfer

variable {K : Type} [Field K]

/-- Orbit between the distances `r` (speed `v`) and `R` (speed `u`) from the centre of a planet with
gravity parameter `μ`. -/
structure IsEllipse (μ r R v u : K) : Prop where
  /-- Spin is kept. -/
  spin : r * v = R * u
  /-- Energy is kept. -/
  energy : v ^ 2 / 2 - μ / r = u ^ 2 / 2 - μ / R

namespace IsEllipse

variable {μ r R v u : K} [LinearOrder K] [IsStrictOrderedRing K]

/-- **Speed at the low point.** -/
theorem speed_low (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R) :
    v ^ 2 = 2 * μ * R / (r * (r + R)) := by
  have hR0 : 0 < R := hr.trans hR
  have e : u = r * v / R := by
    rw [eq_div_iff hR0.ne', mul_comm u, h.spin]
  have k := h.energy
  rw [e] at k
  have hd : R - r ≠ 0 := (sub_pos.mpr hR).ne'
  rw [eq_div_iff (by positivity)]
  field_simp at k
  refine mul_left_cancel₀ hd ?_
  linear_combination k

/-- **Speed at the high point.** -/
theorem speed_high (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R) :
    u ^ 2 = 2 * μ * r / (R * (r + R)) := by
  have hR0 : 0 < R := hr.trans hR
  have e : u = r * v / R := by
    rw [eq_div_iff hR0.ne', mul_comm u, h.spin]
  rw [e, div_pow, mul_pow, h.speed_low hr hR]
  field_simp

/-- **A push is needed**: the speed is above the one of the round orbit, `μ / r`. -/
theorem faster (h : IsEllipse μ r R v u) (hμ : 0 < μ) (hr : 0 < r) (hR : r < R) :
    μ / r < v ^ 2 := by
  have hR0 : 0 < R := hr.trans hR
  rw [h.speed_low hr hR, div_lt_div_iff₀ hr (by positivity)]
  nlinarith [mul_pos (mul_pos hμ hr) (sub_pos.mpr hR)]

end IsEllipse

end Transfer

end Englib
