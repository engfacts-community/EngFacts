/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!
# Exact bounds of logarithms

Two rational numbers around `log q`, for a positive rational `q`, with a proof. Formulas with a
logarithm (the entropy of steam, the speed of a rocket) can then be checked with exact arithmetic.

## Main definitions

* `LogBounds.lo q k n`, `LogBounds.hi q k n`: the bounds, from `q = 2 ^ k * m` and `n` terms of the
  series of `log m`.
* `LogBounds.Ok q k`: `q > 0` and `m` is close enough to 1 (decidable).
* `LogBounds.choose q`: a good `k`.

## Main statements

* `LogBounds.mem`: **`lo q k n ≤ log q ≤ hi q k n`**.

## Implementation notes

`log 2` is bounded by Mathlib's `Real.log_two_gt_d9` and `Real.log_two_lt_d9` (9 digits), so the
bounds are never closer than about `|k| × 5 × 10⁻¹⁰`. The series part shrinks with `n`.

## Tags

logarithm, interval, exact arithmetic
-/

namespace Englib

namespace LogBounds

open Finset

/-- Lower bound of `log 2` (Mathlib, `Real.log_two_gt_d9`). -/
def log2lo : ℚ := 6931471803 / 10000000000

/-- Upper bound of `log 2` (Mathlib, `Real.log_two_lt_d9`). -/
def log2hi : ℚ := 6931471808 / 10000000000

/-- `x + x² / 2 + … + xⁿ / n`: the series of `-log (1 - x)`. -/
def series (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x ^ (i + 1) / (i + 1)

/-- `q = 2 ^ k * m` with `m = q / 2 ^ k`; `x = 1 - m`. -/
def gap (q : ℚ) (k : ℤ) : ℚ := 1 - q / 2 ^ k

/-- Size of the rest of the series after `n` terms. -/
def rest (q : ℚ) (k : ℤ) (n : ℕ) : ℚ := |gap q k| ^ (n + 1) / (1 - |gap q k|)

/-- The bounds can be used: `q > 0` and `|1 - q / 2 ^ k| < 1`. -/
def Ok (q : ℚ) (k : ℤ) : Prop := 0 < q ∧ |gap q k| < 1

instance (q : ℚ) (k : ℤ) : Decidable (Ok q k) := by unfold Ok; infer_instance

/-- **Lower bound** of `log q`. -/
def lo (q : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  min (k * log2lo) (k * log2hi) - series (gap q k) n - rest q k n

/-- **Upper bound** of `log q`. -/
def hi (q : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  max (k * log2lo) (k * log2hi) - series (gap q k) n + rest q k n

/-- A good `k`: then `q / 2 ^ k` lies between 3/4 and 3/2. -/
def choose (q : ℚ) : ℤ := Int.log 2 (q * 4 / 3)

/-- `k log 2` lies between the two products. -/
lemma mul_log_two_mem (k : ℤ) :
    ((min (k * log2lo) (k * log2hi) : ℚ) : ℝ) ≤ k * Real.log 2 ∧
      k * Real.log 2 ≤ ((max (k * log2lo) (k * log2hi) : ℚ) : ℝ) := by
  have a : ((log2lo : ℚ) : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    rw [log2lo]
    push_cast
    linarith
  have b : Real.log 2 < ((log2hi : ℚ) : ℝ) := by
    have := Real.log_two_lt_d9
    rw [log2hi]
    push_cast
    linarith
  push_cast
  rcases le_total 0 (k : ℝ) with hk | hk
  · constructor
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left a.le hk)
    · exact (mul_le_mul_of_nonneg_left b.le hk).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left b.le hk)
    · exact (mul_le_mul_of_nonpos_left a.le hk).trans (le_max_left _ _)

/-- **The logarithm lies between the bounds.** -/
theorem mem {q : ℚ} {k : ℤ} (h : Ok q k) (n : ℕ) :
    (lo q k n : ℝ) ≤ Real.log q ∧ Real.log q ≤ hi q k n := by
  obtain ⟨hq, hx⟩ := h
  set x := gap q k with hxdef
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have hm : (q : ℝ) = 2 ^ k * (1 - x) := by
    rw [hxdef, gap]
    push_cast
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 - x := by
    have := neg_abs_le (x : ℝ)
    have := le_abs_self (x : ℝ)
    linarith
  have hlog : Real.log q = k * Real.log 2 + Real.log (1 - x) := by
    rw [hm, Real.log_mul (by positivity) hpos.ne', Real.log_zpow]
  have hs := Real.abs_log_sub_add_sum_range_le hx' n
  have es : (∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1)) = ((series x n : ℚ) : ℝ) := by
    rw [series]
    push_cast
    rfl
  have er : |(x : ℝ)| ^ (n + 1) / (1 - |(x : ℝ)|) = ((rest q k n : ℚ) : ℝ) := by
    rw [rest, ← hxdef]
    push_cast
    rfl
  rw [es, er] at hs
  have := abs_le.mp hs
  have t := mul_log_two_mem k
  rw [hlog, lo, hi, ← hxdef]
  push_cast at t ⊢
  constructor <;> linarith [this.1, this.2, t.1, t.2]

end LogBounds

end Englib
