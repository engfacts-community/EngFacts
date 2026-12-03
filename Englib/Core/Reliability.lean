/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reliability of systems

Probability that a system works, from the probabilities of its parts.

## Main definitions

* `Reliability.series`: every part must work; `Reliability.parallel`: one is enough.
* `Reliability.twoOfThree`: at least two of three equal parts.

## Main statements

* `Reliability.series_le`: a chain is never better than its weakest part.
* `Reliability.le_parallel`: spare parts never make it worse.
* `Reliability.le_twoOfThree_iff`: **voting helps only if each part works more often than not**.
* `Reliability.one_sub_sum_le_series`: a simple safe bound.

## Implementation notes

**Parts must fail independently.** A common cause (fire, flood, same mistake) breaks this, and makes
redundant systems much worse than computed here. See also `Core.Redundancy`.

## Tags

reliability, redundancy, voting, series, parallel
-/

open Finset

namespace Englib

namespace Reliability

variable {ι K : Type} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every part must work. -/
def series (p : ι → K) : K := ∏ i, p i

/-- One working part is enough. -/
def parallel (p : ι → K) : K := 1 - ∏ i, (1 - p i)

/-- At least two of three equal parts. -/
def twoOfThree (p : K) : K := p ^ 3 + 3 * p ^ 2 * (1 - p)

variable {p : ι → K}

/-- **A chain is never better than its weakest part.** -/
theorem series_le (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (j : ι) : series p ≤ p j := by
  classical
  unfold series
  rw [← mul_prod_erase univ p (mem_univ j)]
  exact mul_le_of_le_one_right (h0 j) (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

/-- **Spare parts never make it worse.** -/
theorem le_parallel (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (j : ι) : p j ≤ parallel p := by
  have := series_le (p := fun i => 1 - p i) (fun i => sub_nonneg.mpr (h1 i))
    (fun i => by linarith [h0 i]) j
  unfold series at this
  unfold parallel
  linarith

/-- Safe bound: the failure probability is at most the sum of those of the parts. -/
theorem one_sub_sum_le_series (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    1 - ∑ i, (1 - p i) ≤ series p := by
  classical
  unfold series
  have key : ∀ s : Finset ι, 1 - ∑ i ∈ s, (1 - p i) ≤ ∏ i ∈ s, p i := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have hp : ∏ i ∈ s, p i ≤ 1 := prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
      have := mul_nonneg (sub_nonneg.mpr (h1 a)) (sub_nonneg.mpr hp)
      linarith
  exact key univ

/-- **Voting helps only if each part works more often than not.** -/
theorem le_twoOfThree_iff {q : K} (h0 : 0 < q) (h1 : q < 1) : q ≤ twoOfThree q ↔ 1 / 2 ≤ q := by
  have e : twoOfThree q - q = q * (1 - q) * (2 * q - 1) := by
    unfold twoOfThree
    ring
  have hp : 0 < q * (1 - q) := mul_pos h0 (sub_pos.mpr h1)
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hp]
  constructor <;> intro <;> linarith

end Reliability

end Englib
