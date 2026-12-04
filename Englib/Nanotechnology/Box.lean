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
# Electrons in a tiny box

## Main definitions

* `Box.level`: energy of level `n` of an electron in a box of size `L`.

## Main statements

* `Box.half`: **half the size, four times the energy** (quantum confinement).
* `Box.anti`: smaller boxes have higher levels; `Box.gap`: distance between two levels.

## Implementation notes

One dimension, walls that hold the electron completely. `c` groups `h² / (8 m)`.

## Tags

quantum dot, confinement
-/

namespace Englib

namespace Box

variable {K : Type} [Field K]

/-- Energy of level `n` in a box of size `L`. -/
def level (c L : K) (n : ℕ) : K := (n : K) ^ 2 * c / L ^ 2

/-- Distance between two levels. -/
theorem gap (c L : K) (n : ℕ) : level c L (n + 1) - level c L n = (2 * n + 1) * c / L ^ 2 := by
  unfold level
  push_cast
  ring

/-- **Half the size, four times the energy.** -/
theorem half [NeZero (2 : K)] (c L : K) (n : ℕ) : level c (L / 2) n = 4 * level c L n := by
  have : (2 : K) ≠ 0 := NeZero.ne 2
  unfold level
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- **Smaller boxes have higher levels.** -/
theorem anti [LinearOrder K] [IsStrictOrderedRing K] {c L L' : K} (n : ℕ) (hc : 0 ≤ c)
    (hL : 0 < L) (hLL : L ≤ L') : level c L' n ≤ level c L n :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hL.le hLL 2)

end Box

end Englib
