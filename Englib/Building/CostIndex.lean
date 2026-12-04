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
# Cost indices

A cost `C` known at a date where a construction price index was `I₀` is brought to a date where
it is `I₁` as `C I₁ / I₀`.

## Main definitions

* `CostIndex.update`.

## Main statements

* `CostIndex.update_trans`: **updating in two steps is the same as in one**.
* `CostIndex.update_self`: same index, same cost.

## Implementation notes

The index must match the kind of work.

## Tags

building industry, cost index, escalation
-/

namespace Englib

namespace CostIndex

variable {K : Type} [Field K]

/-- Cost at the index `I₁`. -/
def update (C I₀ I₁ : K) : K := C * I₁ / I₀

/-- **Updating in two steps is the same as in one.** -/
theorem update_trans (C : K) {I₀ I₁ : K} (h₀ : I₀ ≠ 0) (h₁ : I₁ ≠ 0) (I₂ : K) :
    update (update C I₀ I₁) I₁ I₂ = update C I₀ I₂ := by
  unfold update
  field_simp

/-- Same index, same cost. -/
theorem update_self (C : K) {I : K} (h : I ≠ 0) : update C I I = C := by
  unfold update
  field_simp

end CostIndex

end Englib
