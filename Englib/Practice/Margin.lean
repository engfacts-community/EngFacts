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
# Factor of safety and margin

## Main definitions

* `Margin.factor`: capacity over demand.
* `Margin.margin`: factor minus one.
* `Margin.utilization`: demand over capacity.

## Main statements

* `Margin.margin_nonneg_iff`: **the margin is not negative exactly when the demand is within the
  capacity**.
* `Margin.utilization_le_one_iff`: same with the utilization.
* `Margin.partial_iff`: with a load factor `γF` and a resistance factor `γM`, the check holds
  exactly
  when the global factor reaches `γF γM`.

## Implementation notes

The values of the factors come from the code of each country; Englib keeps them as parameters.

## Tags

factor of safety, margin of safety, utilization, partial factors
-/

namespace Englib

namespace Margin

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Factor of safety: capacity `C` over demand `D`. -/
def factor (C D : K) : K := C / D

/-- Margin of safety. -/
def margin (C D : K) : K := factor C D - 1

/-- Utilization: demand over capacity. -/
def utilization (C D : K) : K := D / C

/-- **The margin is not negative exactly when the demand is within the capacity.** -/
theorem margin_nonneg_iff {C D : K} (hD : 0 < D) : 0 ≤ margin C D ↔ D ≤ C := by
  unfold margin factor
  rw [sub_nonneg, le_div_iff₀ hD, one_mul]

/-- Same with the utilization. -/
theorem utilization_le_one_iff {C D : K} (hC : 0 < C) : utilization C D ≤ 1 ↔ D ≤ C := by
  unfold utilization
  rw [div_le_one hC]

/-- Partial factors multiply. -/
theorem partial_iff {C D γF γM : K} (hD : 0 < D) (hM : 0 < γM) :
    γF * D ≤ C / γM ↔ γF * γM ≤ factor C D := by
  unfold factor
  rw [le_div_iff₀ hM, le_div_iff₀ hD]
  constructor <;> intro h <;> linarith

end Margin

end Englib
