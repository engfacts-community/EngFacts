/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runoff coefficient

A catchment is made of surfaces `j` (roofs, roads, lawns) of area `A j`, each with a runoff
coefficient `C j` (the part of the rain that runs off). The rational method uses the area-weighted
coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ`.

## Main definitions

* `Runoff.composite`: `∑ Cⱼ Aⱼ / ∑ Aⱼ`.

## Main statements

* `Runoff.composite_le`: **at most the largest coefficient**.
* `Runoff.le_composite`: at least the smallest.

## Implementation notes

The coefficients come from the method or local rules followed; they are inputs here.

## Tags

stormwater, rational method, runoff
-/

namespace Englib

namespace Runoff

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Area-weighted runoff coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ`. -/
def composite {n : ℕ} (C A : Fin n → K) : K := (∑ j, C j * A j) / ∑ j, A j

/-- **The composite coefficient is at most any upper bound `c` of the coefficients.** -/
theorem composite_le {n : ℕ} {C A : Fin n → K} {c : K} (hA : ∀ j, 0 ≤ A j)
    (hpos : 0 < ∑ j, A j) (hc : ∀ j, C j ≤ c) : composite C A ≤ c := by
  unfold composite
  rw [div_le_iff₀ hpos, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hA j)

/-- The composite coefficient is at least any lower bound `c` of the coefficients. -/
theorem le_composite {n : ℕ} {C A : Fin n → K} {c : K} (hA : ∀ j, 0 ≤ A j)
    (hpos : 0 < ∑ j, A j) (hc : ∀ j, c ≤ C j) : c ≤ composite C A := by
  unfold composite
  rw [le_div_iff₀ hpos, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hA j)

end Runoff

end Englib
