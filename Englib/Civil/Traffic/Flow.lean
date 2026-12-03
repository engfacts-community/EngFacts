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
# Road traffic

## Main definitions

* `Traffic.flow`: vehicles per hour when speed falls linearly with density (Greenshields).

## Main statements

* `Traffic.flow_le`: **the largest flow is at half of the jam density**.
* `Traffic.wave`: speed of the front between two states.

## Implementation notes

A straight line for the speed is a rough model; the two numbers are measured on the road.

## Tags

traffic, capacity, shock wave
-/

namespace Englib

namespace Traffic

variable {K : Type} [Field K]

/-- Flow: density `d`, free speed `v`, jam density `j`. -/
def flow (v j d : K) : K := d * (v * (1 - d / j))

/-- Flow at half of the jam density. -/
theorem flow_half {v j : K} (hj : j ≠ 0) (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 0) :
    flow v j (j / 2) = v * j / 4 := by
  unfold flow
  field_simp
  ring

/-- **The largest flow.** -/
theorem flow_le [LinearOrder K] [IsStrictOrderedRing K] {v j : K} (hv : 0 ≤ v) (hj : 0 < j)
    (d : K) : flow v j d ≤ v * j / 4 := by
  have e : v * j / 4 - flow v j d = v * (j - 2 * d) ^ 2 / (4 * j) := by
    unfold flow
    field_simp
    ring
  have : 0 ≤ v * (j - 2 * d) ^ 2 / (4 * j) := by positivity
  linarith

/-- **Speed of a front** between the states `(d, q)` and `(d', q')`: as many vehicles enter the
front as leave it. -/
theorem wave {d q d' q' w : K} (hd : d' - d ≠ 0) (h : q - w * d = q' - w * d') :
    w = (q' - q) / (d' - d) := by
  rw [eq_div_iff hd]
  linear_combination h

end Traffic

end Englib
