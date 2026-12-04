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
# Weighted marks

A course mark is the weighted mean of the marks `x i` with weights `w i`.

## Main definitions

* `Grading.mean`.

## Main statements

* `Grading.mean_mem`: **the mean lies between the lowest and the highest mark**.
* `Grading.mean_mono`: better marks never lower the mean.

## Tags

engineering education, weighted mean, marks
-/

namespace Englib

namespace Grading

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Weighted mean. -/
def mean {n : ℕ} (w x : Fin n → K) : K := (∑ i, w i * x i) / ∑ i, w i

/-- **The mean lies between the lowest and the highest mark.** -/
theorem mean_mem {n : ℕ} {w x : Fin n → K} {a b : K} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) : a ≤ mean w x ∧ mean w x ≤ b := by
  unfold mean
  constructor
  · rw [le_div_iff₀ hW, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hw i)
  · rw [div_le_iff₀ hW, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i)

/-- Better marks never lower the mean. -/
theorem mean_mono {n : ℕ} {w x y : Fin n → K} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (h : ∀ i, x i ≤ y i) : mean w x ≤ mean w y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)) hW.le

end Grading

end Englib
