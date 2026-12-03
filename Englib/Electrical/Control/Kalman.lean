/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing a prediction and a measurement (Kalman filter)

## Main definitions

* `Kalman.mixed`: error variance of a mix; `Kalman.best`: the least one.
* `Kalman.next`: variance after one step.

## Main statements

* `Kalman.best_le_mixed`: **no mix is better than the Kalman one**; `mixed_gain`: it is reached.
* `Kalman.best_lt`: **a measurement always helps**.
* `Kalman.next_le`: the error stays bounded even for an unstable plant.
* `Kalman.next_contract`: two filters forget how they started.

## Implementation notes

One state, independent errors with known variances. With wrong variances nothing is promised.

## Tags

Kalman filter, estimation, variance
-/

namespace Englib

namespace Kalman

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q r s a g : K}

/-- Variance of `(1 - g) × prediction + g × measurement`, for independent errors of variances `p`
and `r`. -/
def mixed (p r g : K) : K := (1 - g) ^ 2 * p + g ^ 2 * r

/-- Least variance. -/
def best (p r : K) : K := p * r / (p + r)

omit [IsStrictOrderedRing K] in
/-- **The Kalman gain** `p / (p + r)` reaches it. -/
theorem mixed_gain (h : 0 < p + r) : mixed p r (p / (p + r)) = best p r := by
  have := h.ne'
  unfold mixed best
  field_simp
  ring

/-- **No mix is better.** -/
theorem best_le_mixed (h : 0 < p + r) (g : K) : best p r ≤ mixed p r g := by
  unfold best mixed
  rw [div_le_iff₀ h]
  have : ((1 - g) ^ 2 * p + g ^ 2 * r) * (p + r) = p * r + ((1 - g) * p - g * r) ^ 2 := by ring
  linarith [sq_nonneg ((1 - g) * p - g * r)]

/-- **A measurement always helps.** -/
theorem best_lt (hp : 0 < p) (hr : 0 < r) : best p r < p := by
  unfold best
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hp hp]

/-- The mix is never worse than the measurement alone. -/
theorem best_le (hp : 0 ≤ p) (hr : 0 < r) : best p r ≤ r := by
  unfold best
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_pos hr hr]

/-- Variance of the next prediction: the state is multiplied by `a` and disturbed (variance `q`). -/
def next (a q r p : K) : K := a ^ 2 * best p r + q

/-- **The error stays bounded**, even for an unstable plant. -/
theorem next_le (hp : 0 ≤ p) (hr : 0 < r) : next a q r p ≤ a ^ 2 * r + q := by
  have := mul_le_mul_of_nonneg_left (best_le hp hr) (sq_nonneg a)
  unfold next
  linarith

/-- A larger variance stays larger. -/
theorem next_mono (hp : 0 ≤ p) (hr : 0 < r) (h : p ≤ s) : next a q r p ≤ next a q r s := by
  have : best p r ≤ best s r := by
    unfold best
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_self_nonneg r) (sub_nonneg.mpr h)]
  have := mul_le_mul_of_nonneg_left this (sq_nonneg a)
  unfold next
  linarith

/-- **Two filters forget how they started**: exact difference after one step. -/
theorem next_contract (hp : 0 ≤ p) (hs : 0 ≤ s) (hr : 0 < r) :
    next a q r s - next a q r p = (a * r) ^ 2 / ((s + r) * (p + r)) * (s - p) := by
  have h1 : s + r ≠ 0 := by linarith
  have h2 : p + r ≠ 0 := by linarith
  unfold next best
  field_simp
  ring

end Kalman

end Englib
