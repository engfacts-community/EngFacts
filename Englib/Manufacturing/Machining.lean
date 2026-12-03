/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutting metal

## Main definitions

* `Machining.cost`: cost of a part as a function of the cutting speed.

## Main statements

* `Machining.cost_le`: **best cutting speed** (Taylor).

## Implementation notes

Tool life `C / v ^ (k + 1)` with a whole number `k`; other costs do not depend on the speed.

## Tags

machining, tool life, Taylor
-/

namespace Englib

namespace Machining

/-- Cost of a part at the speed `v`: machine time `a / v` and tools `b v ^ k`. -/
def cost {K : Type} [Field K] (a b : K) (k : ℕ) (v : K) : K := a / v + b * v ^ k

/-- **Best cutting speed** `w`: the one with `k b w ^ (k + 1) = a`. -/
theorem cost_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b v w : K} {k : ℕ}
    (hb : 0 ≤ b) (hv : 0 < v) (hw : 0 < w) (h : k * b * w ^ (k + 1) = a) :
    cost a b k w ≤ cost a b k v := by
  have hx : -2 ≤ v / w - 1 := by
    have : 0 < v / w := by positivity
    linarith
  have ber := one_add_mul_le_pow hx (k + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at ber
  push_cast at ber
  have e : cost a b k v - cost a b k w =
      b / v * (v ^ (k + 1) - (1 + (k + 1) * (v / w - 1)) * w ^ (k + 1)) := by
    unfold cost
    rw [← h]
    field_simp
    ring
  have : 0 ≤ b / v * (v ^ (k + 1) - (1 + (k + 1) * (v / w - 1)) * w ^ (k + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ber)
  linarith

end Machining

end Englib
