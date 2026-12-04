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
# Range of an electric car

## Main definitions

* `Electric.use`: energy used per distance; `Electric.range`: distance on one charge.

## Main statements

* `Electric.range_anti`: **driving faster gives a shorter range**.
* `Electric.range_mul`: a battery `n` times larger goes `n` times as far.

## Implementation notes

Steady speed on a flat road: rolling losses `c` and air drag `k v²` per distance. No heating,
no hills, no braking.

## Tags

electric vehicle, range, drag
-/

namespace Englib

namespace Electric

variable {K : Type} [Field K]

/-- Energy used per distance at the speed `v`: rolling `c` and air drag `k v²`. -/
def use (c k v : K) : K := c + k * v ^ 2

/-- Distance on a charge `E`. -/
def range (E c k v : K) : K := E / use c k v

/-- **A battery `n` times larger goes `n` times as far.** -/
theorem range_mul (n E c k v : K) : range (n * E) c k v = n * range E c k v := by
  unfold range
  ring

/-- **Driving faster gives a shorter range.** -/
theorem range_anti [LinearOrder K] [IsStrictOrderedRing K] {E c k v w : K} (hE : 0 ≤ E)
    (hc : 0 < c) (hk : 0 ≤ k) (hv : 0 ≤ v) (hvw : v ≤ w) : range E c k w ≤ range E c k v := by
  have h : use c k v ≤ use c k w :=
    add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvw 2) hk) c
  exact div_le_div_of_nonneg_left hE (by unfold use; positivity) h

end Electric

end Englib
