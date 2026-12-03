/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of cells

## Main definitions

* `Growth.rate`: growth limited by room or food.
* `Growth.logistic`: number of cells in time.

## Main statements

* `Growth.hasDerivAt_logistic`: **the curve obeys the law**; `logistic_lt`: it stays below the
  limit.
* `Growth.rate_le`: **growth is fastest at half the limit**.
* `Growth.harvest`: a harvest above that rate always reduces the cells.

## Implementation notes

One kind of cells, well mixed, constant conditions.

## Tags

growth, logistic, harvest
-/

namespace Englib

namespace Growth

/-- Growth per time of `x` cells: fastest relative rate `r`, limit `k`. -/
def rate {K : Type} [Field K] (r k x : K) : K := r * x * (1 - x / k)

/-- **Growth is fastest at half the limit.** -/
theorem rate_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r k : K}
    (hr : 0 ≤ r) (hk : 0 < k) (x : K) : rate r k x ≤ rate r k (k / 2) := by
  have e : rate r k (k / 2) - rate r k x = r * (x - k / 2) ^ 2 / k := by
    unfold rate
    field_simp
    ring
  have : 0 ≤ r * (x - k / 2) ^ 2 / k := by positivity
  linarith

/-- **A harvest above the fastest growth always reduces the cells.** -/
theorem harvest {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r k h : K}
    (hr : 0 ≤ r) (hk : 0 < k) (hh : r * k / 4 < h) (x : K) : rate r k x - h < 0 := by
  have e : rate r k (k / 2) = r * k / 4 := by
    unfold rate
    field_simp
    ring
  linarith [rate_le hr hk x]

/-- Number of cells in time; `c` fixes the start: `k / (1 + c)`. -/
noncomputable def logistic (r k c t : ℝ) : ℝ := k / (1 + c * Real.exp (-(r * t)))

/-- **The curve obeys the law of growth.** -/
theorem hasDerivAt_logistic {r k c : ℝ} (hk : k ≠ 0) (hc : 0 ≤ c) (t : ℝ) :
    HasDerivAt (logistic r k c) (rate r k (logistic r k c t)) t := by
  have hp : 1 + c * Real.exp (-(r * t)) ≠ 0 := by positivity
  have d := (((((hasDerivAt_id' t).const_mul r).fun_neg.exp).const_mul c).const_add 1)
  have e := (hasDerivAt_const t k).fun_div d hp
  unfold rate logistic
  convert e using 1
  field_simp
  ring

/-- It stays below the limit. -/
theorem logistic_lt {r k c : ℝ} (hk : 0 < k) (hc : 0 < c) (t : ℝ) : logistic r k c t < k :=
  div_lt_self hk (by linarith [mul_pos hc (Real.exp_pos (-(r * t)))])

end Growth

end Englib
