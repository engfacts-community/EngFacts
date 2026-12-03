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
# Wind turbines: the Betz limit

## Main definitions

* `Wind.Turbine`: ideal turbine in a steady wind.

## Main statements

* `Wind.Turbine.speed_eq`: the air passes the rotor at the mean of the speeds before and after.
* `Wind.Turbine.power_le`: **no ideal turbine takes more than 16/27 of the wind power**.
* `Wind.betz_attained`: the limit is reached when the speed behind is a third.

## Implementation notes

Actuator disc: one tube of air, no rotation, no duct, constant density, steady wind.

## Tags

wind turbine, Betz limit, actuator disc
-/

namespace Englib

namespace Wind

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An ideal turbine: speeds before, at and behind the rotor, air mass flow and power. -/
structure Turbine (K : Type) [Field K] [LinearOrder K] where
  /-- Density of the air. -/
  density : K
  /-- Area of the rotor. -/
  area : K
  /-- Speed of the wind. -/
  before : K
  /-- Speed at the rotor. -/
  rotor : K
  /-- Speed far behind. -/
  behind : K
  /-- Power taken. -/
  power : K
  /-- Positive density. -/
  density_pos : 0 < density
  /-- Positive area. -/
  area_pos : 0 < area
  /-- The air keeps moving forward. -/
  behind_nonneg : 0 ≤ behind
  /-- The turbine slows the wind. -/
  slows : behind < before
  /-- The air passes the rotor. -/
  rotor_pos : 0 < rotor
  /-- Energy lost by the air. -/
  energy : power = density * area * rotor * (before ^ 2 - behind ^ 2) / 2
  /-- The force on the rotor is the momentum lost by the air. -/
  momentum : power = density * area * rotor * (before - behind) * rotor

namespace Turbine

variable (w : Turbine K)

/-- **The air passes the rotor at the mean speed.** -/
theorem speed_eq : w.rotor = (w.before + w.behind) / 2 := by
  have h := w.energy.symm.trans w.momentum
  have hd := sub_pos.mpr w.slows
  have hc : w.density * w.area * w.rotor * (w.before - w.behind) ≠ 0 :=
    (mul_pos (mul_pos (mul_pos w.density_pos w.area_pos) w.rotor_pos) hd).ne'
  refine mul_left_cancel₀ hc ?_
  linear_combination -h

/-- **Betz limit.** -/
theorem power_le : w.power ≤ 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) := by
  have e : 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) - w.power =
      w.density * w.area / 2 *
        ((w.before - 3 * w.behind) ^ 2 * (5 * w.before + 3 * w.behind) / 54) := by
    rw [w.energy, w.speed_eq]
    ring
  have h0 := w.behind_nonneg
  have h1 := w.slows
  have h2 : 0 ≤ w.density * w.area / 2 := by
    have := mul_pos w.density_pos w.area_pos
    linarith
  have h3 : 0 ≤ (w.before - 3 * w.behind) ^ 2 * (5 * w.before + 3 * w.behind) / 54 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  have := mul_nonneg h2 h3
  linarith

/-- The limit is reached when the speed behind is a third of the wind. -/
theorem betz_attained (h : w.behind = w.before / 3) :
    w.power = 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) := by
  rw [w.energy, w.speed_eq, h]
  ring

end Turbine

end Wind

end Englib
