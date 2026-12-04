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
# Motion scaling in medical robots

A surgical robot moves the tool `s` times less than the surgeon's hand. A hand tremor of
amplitude `a` becomes `a / s` at the tool.

## Main definitions

* `MotionScaling.tool`: `x / s`.

## Main statements

* `MotionScaling.tool_le_iff`: **the tremor at the tool is within `ℓ` exactly when `s ≥ a / ℓ`**.
* `MotionScaling.tool_add`: the scaling is linear, so the wanted motion and the tremor are scaled
  alike.

## Implementation notes

Scaling alone; tremor filters are a separate stage.

## Tags

medical robotics, motion scaling, tremor
-/

namespace Englib

namespace MotionScaling

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Tool motion for the hand motion `x`. -/
def tool (s x : K) : K := x / s

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Linear: the wanted motion and the tremor are scaled alike. -/
theorem tool_add (s x y : K) : tool s (x + y) = tool s x + tool s y := add_div x y s

/-- **The tremor at the tool is within `ℓ` exactly when `s ≥ a / ℓ`.** -/
theorem tool_le_iff {s a ℓ : K} (hs : 0 < s) (hℓ : 0 < ℓ) : tool s a ≤ ℓ ↔ a / ℓ ≤ s := by
  unfold tool
  rw [div_le_iff₀ hs, div_le_iff₀ hℓ, mul_comm]

end MotionScaling

end Englib
