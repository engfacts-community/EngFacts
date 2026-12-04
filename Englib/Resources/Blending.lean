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
# Ore blending

Ore from piles of mass `m i` and grade `g i` is blended to feed a plant. The blend grade is the
mass-weighted mean.

## Main definitions

* `Blending.grade`.

## Main statements

* `Blending.grade_mem`: **the blend lies between the lowest and the highest grade**: a target
  outside this range cannot be met.
* `Blending.grade_mono`: richer piles never make a poorer blend.

## Tags

ore blending, grade control, stockpile
-/

namespace Englib

namespace Blending

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Grade of the blend. -/
def grade {n : ℕ} (m g : Fin n → K) : K := (∑ i, m i * g i) / ∑ i, m i

/-- **The blend lies between the lowest and the highest grade.** -/
theorem grade_mem {n : ℕ} {m g : Fin n → K} {a b : K} (hm : ∀ i, 0 ≤ m i) (hM : 0 < ∑ i, m i)
    (ha : ∀ i, a ≤ g i) (hb : ∀ i, g i ≤ b) : a ≤ grade m g ∧ grade m g ≤ b := by
  unfold grade
  constructor
  · rw [le_div_iff₀ hM, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hm i)
  · rw [div_le_iff₀ hM, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm i)

/-- Richer piles never make a poorer blend. -/
theorem grade_mono {n : ℕ} {m g g' : Fin n → K} (hm : ∀ i, 0 ≤ m i) (hM : 0 < ∑ i, m i)
    (h : ∀ i, g i ≤ g' i) : grade m g ≤ grade m g' :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i)) hM.le

end Blending

end Englib
