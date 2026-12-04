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
# Is cutting emissions worth it at a carbon price

A project avoids `t` tonnes of CO₂ for a cost `C`. With a carbon price `p` per tonne it saves `p t`.

## Main definitions

* `CarbonPrice.abatementCost`: `C / t` per tonne.
* `CarbonPrice.net`: `p t - C`.

## Main statements

* `CarbonPrice.net_nonneg_iff`: **the project pays exactly when its cost per tonne is at most the
  price**.

## Implementation notes

One period; discounting of later savings is in `Finance.DiscountedCashFlow`.

## Tags

carbon price, abatement cost, climate finance
-/

namespace Englib

namespace CarbonPrice

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cost per tonne avoided. -/
def abatementCost (C t : K) : K := C / t

/-- Net gain at the price `p`. -/
def net (p t C : K) : K := p * t - C

/-- **The project pays exactly when its cost per tonne is at most the price.** -/
theorem net_nonneg_iff {p t C : K} (ht : 0 < t) : 0 ≤ net p t C ↔ abatementCost C t ≤ p := by
  unfold net abatementCost
  rw [div_le_iff₀ ht, sub_nonneg]

end CarbonPrice

end Englib
