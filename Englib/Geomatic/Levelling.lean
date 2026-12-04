/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing a levelling loop

## Main definitions

* `Levelling.misclosure`: sum of the height steps of a loop; `Levelling.adjusted`: corrected steps.

## Main statements

* `Levelling.adjusted_closes`: **after correction, the loop closes exactly**.
* `Levelling.adjusted_of_closed`: a loop that closes is not changed.

## Implementation notes

The error is shared in proportion to the lengths of the legs. Whether the misclosure is small
enough is a rule of the survey, not checked here.

## Tags

levelling, misclosure, survey
-/

open Finset

namespace Englib

namespace Levelling

variable {n : ℕ} {K : Type} [Field K]

/-- Sum of the measured height steps `d` around a loop: zero if there were no errors. -/
def misclosure (d : Fin n → K) : K := ∑ i, d i

/-- Step `i` corrected in proportion to the length `l i` of its leg. -/
def adjusted (d l : Fin n → K) (i : Fin n) : K := d i - misclosure d * l i / ∑ j, l j

/-- **After correction, the loop closes exactly.** -/
theorem adjusted_closes (d l : Fin n → K) (hl : ∑ j, l j ≠ 0) :
    misclosure (adjusted d l) = 0 := by
  unfold adjusted
  unfold misclosure
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, mul_div_assoc, div_self hl, mul_one, sub_self]

/-- A loop that closes is not changed. -/
theorem adjusted_of_closed {d : Fin n → K} (h : misclosure d = 0) (l : Fin n → K) :
    adjusted d l = d := by
  funext i
  rw [adjusted, h, zero_mul, zero_div, sub_zero]

end Levelling

end Englib
