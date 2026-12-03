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
# Open channels

Water with a free surface, in a wide rectangular channel.

## Main definitions

* `OpenChannel.energy`: depth plus speed head.

## Main statements

* `OpenChannel.energy_ge`: **the least energy is 3/2 of the critical depth**.
* `OpenChannel.energy_critical`: it is reached at the critical depth.
* `OpenChannel.jump_loss`: energy lost in a hydraulic jump.
* `OpenChannel.jump_up`: water can only jump **up**.

## Implementation notes

Steady flow, flat bed, uniform speed over the depth, no friction. `c` is the critical depth: `c³` is
the squared flow per unit width over gravity.

## Tags

open channel, critical depth, hydraulic jump
-/

namespace Englib

namespace OpenChannel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Energy head at the depth `y`, for the critical depth `c`. -/
def energy (c y : K) : K := y + c ^ 3 / (2 * y ^ 2)

/-- **Least energy.** -/
theorem energy_ge {c y : K} (hc : 0 ≤ c) (hy : 0 < y) : 3 / 2 * c ≤ energy c y := by
  have e : energy c y - 3 / 2 * c = (y - c) ^ 2 * (2 * y + c) / (2 * y ^ 2) := by
    unfold energy
    field_simp
    ring
  have : 0 ≤ (y - c) ^ 2 * (2 * y + c) / (2 * y ^ 2) := by positivity
  linarith

/-- It is reached at the critical depth. -/
theorem energy_critical {c : K} (hc : c ≠ 0) : energy c c = 3 / 2 * c := by
  unfold energy
  field_simp
  ring

/-- A jump from the depth `y` to the depth `z` keeps the momentum. -/
def Jump (c y z : K) : Prop := y ^ 2 / 2 + c ^ 3 / y = z ^ 2 / 2 + c ^ 3 / z

/-- Depths before and after a jump. -/
theorem jump_depths {c y z : K} (hy : 0 < y) (hz : 0 < z) (hne : y ≠ z) (h : Jump c y z) :
    2 * c ^ 3 = y * z * (y + z) := by
  have hd : z - y ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold Jump at h
  field_simp at h
  refine mul_left_cancel₀ hd ?_
  linear_combination h

/-- **Energy lost in a jump.** -/
theorem jump_loss {c y z : K} (hy : 0 < y) (hz : 0 < z) (hne : y ≠ z) (h : Jump c y z) :
    energy c y - energy c z = (z - y) ^ 3 / (4 * (y * z)) := by
  have e : c ^ 3 = y * z * (y + z) / 2 := by
    have := jump_depths hy hz hne h
    linarith
  unfold energy
  rw [e]
  field_simp
  ring

/-- **Water can only jump up**: energy is lost. -/
theorem jump_up {c y z : K} (hy : 0 < y) (hz : 0 < z) (hne : y ≠ z) (h : Jump c y z)
    (hloss : 0 ≤ energy c y - energy c z) : y < z := by
  rw [jump_loss hy hz hne h] at hloss
  by_contra hn
  have hlt : z - y < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hn) hne.symm)
  have h3 : (z - y) ^ 3 < 0 := Odd.pow_neg (by decide) hlt
  have := div_neg_of_neg_of_pos h3 (show 0 < 4 * (y * z) by positivity)
  linarith

end OpenChannel

end Englib
