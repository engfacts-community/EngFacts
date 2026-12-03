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
# Refrigerators and heat pumps

## Main definitions

* `Refrigeration.Cycle`: work moves heat from cold to hot.

## Main statements

* `Refrigeration.Cycle.cooling_le`: **no refrigerator beats Carnot**.
* `Refrigeration.Cycle.heating_le`: the same for heat pumps.

## Implementation notes

Absolute temperatures, two constant ones. Real machines stay well below these bounds.

## Tags

refrigerator, heat pump, second law
-/

namespace Englib

namespace Refrigeration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One cycle: heat `cold` taken at the temperature `Tc`, heat `hot` given at `Th`. -/
structure Cycle (K : Type) [Field K] [LinearOrder K] where
  /-- Heat taken from the cold side. -/
  cold : K
  /-- Heat given to the hot side. -/
  hot : K
  /-- Work. -/
  work : K
  /-- Cold temperature. -/
  Tc : K
  /-- Hot temperature. -/
  Th : K
  /-- The cold side is above absolute zero. -/
  Tc_pos : 0 < Tc
  /-- The hot side is hotter. -/
  lt : Tc < Th
  /-- Energy. -/
  energy : hot = cold + work
  /-- Entropy does not fall. -/
  entropy : cold / Tc ≤ hot / Th

namespace Cycle

variable (c : Cycle K)

theorem mul_le : c.cold * c.Th ≤ c.hot * c.Tc := by
  have h := c.entropy
  rwa [div_le_div_iff₀ c.Tc_pos (c.Tc_pos.trans c.lt)] at h

/-- **No refrigerator beats Carnot.** -/
theorem cooling_le : c.cold ≤ c.work * (c.Tc / (c.Th - c.Tc)) := by
  have hd : 0 < c.Th - c.Tc := sub_pos.mpr c.lt
  rw [mul_div_assoc', le_div_iff₀ hd]
  have h := c.mul_le
  rw [c.energy] at h
  linarith

/-- **No heat pump beats Carnot.** -/
theorem heating_le : c.hot ≤ c.work * (c.Th / (c.Th - c.Tc)) := by
  have hd : 0 < c.Th - c.Tc := sub_pos.mpr c.lt
  rw [mul_div_assoc', le_div_iff₀ hd]
  have h := c.mul_le
  have e : c.work = c.hot - c.cold := by linarith [c.energy]
  rw [e]
  linarith

end Cycle

end Refrigeration

end Englib
