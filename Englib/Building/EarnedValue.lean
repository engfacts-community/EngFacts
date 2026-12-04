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
# Following the cost of a project

## Main definitions

* `EarnedValue.estimate`: cost at the end if the work goes on as so far.

## Main statements

* `EarnedValue.lt_estimate`: **the project will cost more than planned exactly when the work done
  cost more than it was worth**.
* `EarnedValue.simple_le`: the simple estimate is lower when costs run over.

## Implementation notes

`estimate` assumes the rest of the work costs as much more as the work done so far.

## Tags

earned value, project control, cost
-/

namespace Englib

namespace EarnedValue

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cost at the end: budget `B`, worth of the work done `V`, what it cost `C`. -/
def estimate (B V C : K) : K := B * C / V

/-- **Over budget at the end exactly when the work done cost more than it was worth.** -/
theorem lt_estimate {B V C : K} (hB : 0 < B) (hV : 0 < V) : B < estimate B V C ↔ V < C := by
  rw [estimate, lt_div_iff₀ hV, mul_lt_mul_iff_right₀ hB]

/-- **The simple estimate** (rest of the work at the planned cost) **is lower** when costs run over
and work is left. -/
theorem simple_le {B V C : K} (hV : 0 < V) (hC : V ≤ C) (hB : V ≤ B) :
    C + (B - V) ≤ estimate B V C := by
  have e : estimate B V C - (C + (B - V)) = (B - V) * (C - V) / V := by
    unfold estimate
    field_simp
    ring
  have : 0 ≤ (B - V) * (C - V) / V :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hC)) hV.le
  linarith

end EarnedValue

end Englib
