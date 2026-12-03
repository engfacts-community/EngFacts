/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tolerances and measurement errors

## Main definitions

* `Uncertainty.Stack`, `Uncertainty.Stack.Check`: exact check of a sum of parts with tolerances.

## Main statements

* `Uncertainty.linear_le`: worst case of a weighted sum; `linear_attained`: **it can happen**.
* `Uncertainty.mul_le`: relative errors of a product.
* `Uncertainty.Stack.mem`: what the check proves.

## Implementation notes

Worst case, not statistics: nothing is assumed on how the errors are spread.

## Tags

tolerance, measurement, error propagation
-/

open Finset

namespace Englib

namespace Uncertainty

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type} [Fintype ι]

/-- **Worst case** of a weighted sum. -/
theorem linear_le {a x m t : ι → K} (h : ∀ i, |x i - m i| ≤ t i) :
    |∑ i, a i * x i - ∑ i, a i * m i| ≤ ∑ i, |a i| * t i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- **The worst case can happen.** -/
theorem linear_attained (a m : ι → K) {t : ι → K} (ht : ∀ i, 0 ≤ t i) :
    ∃ x : ι → K, (∀ i, |x i - m i| ≤ t i) ∧
      ∑ i, a i * x i = ∑ i, a i * m i + ∑ i, |a i| * t i := by
  refine ⟨fun i => m i + if 0 ≤ a i then t i else -t i, fun i => ?_, ?_⟩
  · rw [add_sub_cancel_left]
    split_ifs
    · rw [abs_of_nonneg (ht i)]
    · rw [abs_neg, abs_of_nonneg (ht i)]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    beta_reduce
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (not_le.mp h)]
      ring

/-- **Product**: relative errors `r` and `s` give at most `r + s + r s`. -/
theorem mul_le {x y a b r s : K} (hx : |x - a| ≤ r * |a|) (hy : |y - b| ≤ s * |b|) :
    |x * y - a * b| ≤ (r + s + r * s) * |a * b| := by
  have e : x * y - a * b = (x - a) * (y - b) + (x - a) * b + a * (y - b) := by ring
  have h1 : |(x - a) * (y - b)| ≤ r * |a| * (s * |b|) := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 : |(x - a) * b| ≤ r * |a| * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 : |a * (y - b)| ≤ |a| * (s * |b|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  rw [e, abs_mul a b]
  calc _ ≤ |(x - a) * (y - b)| + |(x - a) * b| + |a * (y - b)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ r * |a| * (s * |b|) + r * |a| * |b| + |a| * (s * |b|) :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end Field

/-- Parts with tolerances, and limits of their weighted sum (a gap, a length, ...). -/
structure Stack (n : ℕ) where
  /-- Weight of each part (often 1 or -1). -/
  weight : Fin n → ℚ
  /-- Nominal value. -/
  nominal : Fin n → ℚ
  /-- Tolerance. -/
  tolerance : Fin n → ℚ
  /-- Lowest allowed sum. -/
  low : ℚ
  /-- Highest allowed sum. -/
  high : ℚ

namespace Stack

variable {n : ℕ} (c : Stack n)

/-- Nominal sum. -/
def middle : ℚ := ∑ i, c.weight i * c.nominal i

/-- Worst error of the sum. -/
def worst : ℚ := ∑ i, |c.weight i| * c.tolerance i

/-- **Exact check.** -/
def Check : Prop :=
  (∀ i, 0 ≤ c.tolerance i) ∧ c.low ≤ c.middle - c.worst ∧ c.middle + c.worst ≤ c.high

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The sum is within its limits**, whatever the parts within their tolerances. -/
theorem mem (h : c.Check) {x : Fin n → ℝ} (hx : ∀ i, |x i - c.nominal i| ≤ c.tolerance i) :
    (c.low : ℝ) ≤ ∑ i, (c.weight i : ℝ) * x i ∧ ∑ i, (c.weight i : ℝ) * x i ≤ c.high := by
  have hl := abs_le.mp (linear_le (a := fun i => (c.weight i : ℝ)) hx)
  have e1 : ∑ i, (c.weight i : ℝ) * c.nominal i = (c.middle : ℚ) := by
    unfold middle
    push_cast
    rfl
  have e2 : ∑ i, |(c.weight i : ℝ)| * c.tolerance i = (c.worst : ℚ) := by
    unfold worst
    push_cast
    rfl
  rw [e1, e2] at hl
  have a : (c.low : ℝ) ≤ c.middle - c.worst := by exact_mod_cast h.2.1
  have b : (c.middle : ℝ) + c.worst ≤ c.high := by exact_mod_cast h.2.2
  constructor <;> linarith [hl.1, hl.2]

end Stack

end Uncertainty

end Englib
