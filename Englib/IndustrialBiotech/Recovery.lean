/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery through purification

A product goes through purification steps (centrifuge, filter, columns). Step `i` keeps the
fraction `y i`. The train keeps the product `∏ yᵢ`.

## Main definitions

* `Recovery.overall`: `∏ yᵢ`.

## Main statements

* `Recovery.overall_le`: **at most the yield of any step**.
* `Recovery.overall_nonneg`: never negative.

## Implementation notes

Yields are fractions measured on each step; losses are taken as independent of each other.

## Tags

downstream processing, yield, purification
-/

namespace Englib

namespace Recovery

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Overall yield `∏ yᵢ`. -/
def overall {n : ℕ} (y : Fin n → K) : K := ∏ i, y i

/-- **The overall yield is at most the yield of any step.** -/
theorem overall_le {n : ℕ} {y : Fin n → K} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1)
    (j : Fin n) : overall y ≤ y j := by
  unfold overall
  rw [← mul_prod_erase univ y (mem_univ j)]
  exact mul_le_of_le_one_right (h0 j) (prod_le_one₀ (fun i _ => h0 i) (fun i _ => h1 i))

/-- The overall yield is never negative. -/
theorem overall_nonneg {n : ℕ} {y : Fin n → K} (h0 : ∀ i, 0 ≤ y i) : 0 ≤ overall y :=
  prod_nonneg fun i _ => h0 i

end Recovery

end Englib
