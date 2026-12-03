/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rockets, orbits and level flight

## Main definitions

* `Flight.IsRocket`: thrust by throwing mass backwards.
* `Flight.drag`: drag in level flight.

## Main statements

* `Flight.IsRocket.speed_eq`: **the rocket equation**; `stages`: stages add up.
* `Flight.orbit_speed`: speed at the lowest point of an orbit.
* `Flight.escape`: escape speed.
* `Flight.drag_sq_le`: least drag in level flight.

## Implementation notes

No gravity nor air for the rocket; two bodies for orbits; parabolic polar for drag.

## Tags

rocket equation, orbit, drag
-/

namespace Englib

namespace Flight

/-- A rocket of mass `m` with the exhaust speed `u`: `m dv = -u dm`. -/
structure IsRocket (u : ℝ) (m m' v : ℝ → ℝ) : Prop where
  /-- Mass. -/
  pos : ∀ t, 0 < m t
  /-- Rate of mass. -/
  mass : ∀ t, HasDerivAt m (m' t) t
  /-- Momentum. -/
  speed : ∀ t, HasDerivAt v (-(u * (m' t / m t))) t

/-- **Rocket equation.** -/
theorem IsRocket.speed_eq {u : ℝ} {m m' v : ℝ → ℝ} (h : IsRocket u m m' v) (s t : ℝ) :
    v t - v s = u * Real.log (m s / m t) := by
  have hd : ∀ t, HasDerivAt (fun t => v t + u * Real.log (m t)) 0 t := fun t =>
    ((h.speed t).add (((h.mass t).log (h.pos t).ne').const_mul u)).congr_deriv (by ring)
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s
  rw [Real.log_div (h.pos s).ne' (h.pos t).ne']
  linarith

/-- **Stages add up**, for the same exhaust speed: the mass ratios multiply. -/
theorem stages {u a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    u * Real.log a + u * Real.log b = u * Real.log (a * b) := by
  rw [Real.log_mul ha.ne' hb.ne']
  ring

/-- **Speed at one end of an orbit** with extreme distances `r` and `s`: energy and angular momentum
are the same at both ends. `μ` is the constant of the planet. -/
theorem orbit_speed {μ r s v w : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hm : r * v = s * w) (he : v ^ 2 / 2 - μ / r = w ^ 2 / 2 - μ / s) :
    v ^ 2 = 2 * μ * s / (r * (r + s)) := by
  have hw : w = r * v / s := by
    rw [eq_div_iff hs.ne']
    linarith
  rw [hw] at he
  field_simp at he
  rw [eq_div_iff (by positivity)]
  refine mul_left_cancel₀ (sub_ne_zero.mpr hrs) ?_
  linear_combination (-1) * he

/-- **Escape**: the total energy is not negative exactly when `v² ≥ 2 μ / r`. -/
theorem escape {μ r v : ℝ} : 0 ≤ v ^ 2 / 2 - μ / r ↔ 2 * μ / r ≤ v ^ 2 := by
  rw [mul_div_assoc]
  constructor <;> intro h <;> linarith

/-- Drag in level flight: friction grows with the speed, the cost of lift falls. -/
noncomputable def drag (a b v : ℝ) : ℝ := a * v ^ 2 + b / v ^ 2

/-- **Least drag.** -/
theorem drag_sq_le {a b v : ℝ} (hv : v ≠ 0) : 4 * a * b ≤ drag a b v ^ 2 := by
  have e : drag a b v ^ 2 - 4 * a * b = (a * v ^ 2 - b / v ^ 2) ^ 2 := by
    unfold drag
    field_simp
    ring
  linarith [sq_nonneg (a * v ^ 2 - b / v ^ 2)]

/-- It is reached when both parts are equal. -/
theorem drag_sq_eq {a b v : ℝ} (hv : v ≠ 0) (h : a * v ^ 4 = b) : drag a b v ^ 2 = 4 * a * b := by
  unfold drag
  rw [← h]
  field_simp
  ring

end Flight

end Englib
