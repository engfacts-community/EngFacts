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
# Washing a solution out of solids

After leaching, solids hold some of the valuable solution. Each ideal batch wash with `r` times as
much water as the liquid held leaves a share `1 / (1 + r)` of the solute.

## Main definitions

* `Washing.left`: share left after `n` washes, `(1 / (1 + r))ⁿ`.

## Main statements

* `Washing.left_succ_le`: **each wash leaves less**.
* `Washing.left_anti`: more wash water leaves less.
* `Washing.left_le_one`: never more than at the start.

## Implementation notes

Ideal mixing at each wash; counter-current washing does better and is not modelled here.

## Tags

washing, hydrometallurgy, leaching, dilution
-/

namespace Englib

namespace Washing

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Share of the solute left after `n` washes with a ratio `r`. -/
def left (r : K) (n : ℕ) : K := (1 / (1 + r)) ^ n

/-- **Each wash leaves less.** -/
theorem left_succ_le {r : K} (hr : 0 ≤ r) (n : ℕ) : left r (n + 1) ≤ left r n := by
  unfold left
  have h1 : 1 / (1 + r) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (div_nonneg zero_le_one (by linarith)) n) h1

/-- More wash water leaves less. -/
theorem left_anti {r r' : K} (hr : 0 ≤ r) (h : r ≤ r') (n : ℕ) : left r' n ≤ left r n := by
  unfold left
  have h0 : 0 ≤ 1 / (1 + r') := div_nonneg zero_le_one (by linarith)
  exact pow_le_pow_left₀ h0 (one_div_le_one_div_of_le (by linarith) (by linarith)) n

/-- Never more than at the start. -/
theorem left_le_one {r : K} (hr : 0 ≤ r) (n : ℕ) : left r n ≤ 1 := by
  unfold left
  have h0 : 0 ≤ 1 / (1 + r) := div_nonneg zero_le_one (by linarith)
  have h1 : 1 / (1 + r) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact pow_le_one₀ h0 h1

end Washing

end Englib
