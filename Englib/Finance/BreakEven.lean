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
# Break-even analysis

Selling `q` units at the price `p` with the variable cost `v` per unit and the fixed cost `F` gives
the profit `q (p - v) - F`. The break-even quantity is `F / (p - v)`.

## Main definitions

* `BreakEven.profit`, `BreakEven.quantity`.

## Main statements

* `BreakEven.profit_nonneg_iff`: **no loss exactly from the break-even quantity on**.
* `BreakEven.profit_quantity`: at the break-even quantity, the profit is 0.

## Implementation notes

Linear costs and a fixed price.

## Tags

break-even, fixed cost, contribution margin
-/

namespace Englib

namespace BreakEven

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Profit. -/
def profit (q p v F : K) : K := q * (p - v) - F

/-- Break-even quantity. -/
def quantity (p v F : K) : K := F / (p - v)

/-- **No loss exactly from the break-even quantity on.** -/
theorem profit_nonneg_iff {q p v F : K} (h : v < p) : 0 ≤ profit q p v F ↔ quantity p v F ≤ q := by
  unfold profit quantity
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- At the break-even quantity, the profit is 0. -/
theorem profit_quantity {p v : K} (h : p - v ≠ 0) (F : K) : profit (quantity p v F) p v F = 0 := by
  unfold profit quantity
  field_simp
  ring

end BreakEven

end Englib
