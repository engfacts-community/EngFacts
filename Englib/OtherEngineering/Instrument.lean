/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slow instruments

## Main definitions

* `Instrument.IsLagging`: reading that follows a steady value with the time constant `τ`.

## Main statements

* `Instrument.IsLagging.eq`: **the error shrinks exponentially**.
* `Instrument.IsLagging.error_le`: the error never grows.

## Implementation notes

First-order instrument (thermometer, filter); the true value does not change.

## Tags

instrument, time constant, response
-/

namespace Englib

namespace Instrument

/-- Reading `y` of a steady value `x`, time constant `τ`. -/
structure IsLagging (τ x : ℝ) (y : ℝ → ℝ) : Prop where
  /-- The reading moves towards the value. -/
  follow : ∀ t, HasDerivAt y ((x - y t) / τ) t

namespace IsLagging

variable {τ x : ℝ} {y : ℝ → ℝ}

/-- **The error shrinks exponentially.** -/
theorem eq (h : IsLagging τ x y) (hτ : τ ≠ 0) (t : ℝ) :
    y t = x + (y 0 - x) * Real.exp (-(t / τ)) := by
  have hd (t : ℝ) : HasDerivAt (fun t => (y t - x) * Real.exp (t / τ)) 0 t := by
    have e := ((h.follow t).sub_const x).fun_mul (((hasDerivAt_id' t).div_const τ).exp)
    convert e using 1
    field_simp
    ring
  have c : (y t - x) * Real.exp (t / τ) = (y 0 - x) * Real.exp (0 / τ) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [zero_div, Real.exp_zero, mul_one] at c
  have e : Real.exp (t / τ) * Real.exp (-(t / τ)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-(t / τ)) * c - (y t - x) * e

/-- **The error never grows.** -/
theorem error_le (h : IsLagging τ x y) (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    |y t - x| ≤ |y 0 - x| := by
  rw [h.eq hτ.ne', add_sub_cancel_left, abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hτ.le)))

end IsLagging

end Instrument

end Englib
