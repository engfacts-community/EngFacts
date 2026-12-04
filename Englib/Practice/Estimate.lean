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
# Three-point estimates

A task is estimated with an optimistic value `a`, a most likely value `m` and a pessimistic value
`b`. The PERT mean is `(a + 4 m + b) / 6`.

## Main definitions

* `Estimate.modeWeight`: the weight 4 of the most likely value.
* `Estimate.mean`: `(a + 4 m + b) / 6`.

## Main statements

* `Estimate.between`: **`a ≤ mean ≤ b`**.
* `Estimate.mean_add`: the means of tasks in series add up.

## Implementation notes

The weights are those of Malcolm, Roseboom, Clark and Fazar (Operations Research 7(5), 1959). The
mean of a sum is the sum of the means; the most likely values do not add up that way.

## Tags

estimating, PERT, project planning
-/

namespace Englib

namespace Estimate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Weight 4 of the most likely value in the PERT mean (Malcolm et al., Oper. Res. 7(5), 1959). -/
def modeWeight : K := 4

/-- PERT mean `(a + 4 m + b) / 6`. -/
def mean (a m b : K) : K := (a + modeWeight * m + b) / (modeWeight + 2)

/-- **The mean lies between the optimistic and the pessimistic value.** -/
theorem between {a m b : K} (ham : a ≤ m) (hmb : m ≤ b) : a ≤ mean a m b ∧ mean a m b ≤ b := by
  unfold mean modeWeight
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The means of tasks done one after the other add up. -/
theorem mean_add (a m b a' m' b' : K) :
    mean (a + a') (m + m') (b + b') = mean a m b + mean a' m' b' := by
  unfold mean
  ring

end Estimate

end Englib
