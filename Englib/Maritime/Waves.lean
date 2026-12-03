/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sea waves

## Main definitions

* `Waves.frequency`: frequency of a wave in deep water.

## Main statements

* `Waves.speed_sq`: **long waves are faster**.
* `Waves.hasDerivAt_frequency`: **the energy travels at half the speed of the crests**.

## Implementation notes

Small waves, deep water, no wind nor current.

## Tags

waves, dispersion, group velocity
-/

namespace Englib

namespace Waves

/-- Frequency (angle per time) of a wave with wave number `k` in deep water; gravity `g`. -/
noncomputable def frequency (g k : ℝ) : ℝ := √(g * k)

/-- **Long waves are faster**: speed of the crests (squared) is `g / k`. -/
theorem speed_sq {g k : ℝ} (hg : 0 ≤ g) (hk : 0 < k) : (frequency g k / k) ^ 2 = g / k := by
  rw [frequency, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- **The energy travels at half the speed of the crests.** -/
theorem hasDerivAt_frequency {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (frequency g) (frequency g k / k / 2) k := by
  have hp : 0 < g * k := mul_pos hg hk
  have e := ((hasDerivAt_id' k).const_mul g).sqrt hp.ne'
  unfold frequency
  convert e using 1
  have hs := Real.mul_self_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  rw [mul_one, div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * hs

end Waves

end Englib
