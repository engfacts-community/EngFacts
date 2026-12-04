/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-point calibration

A sensor reads `r₁` for the reference value `y₁` and `r₂` for `y₂`. A reading `r` is turned into
the value `y₁ + (y₂ − y₁)(r − r₁) / (r₂ − r₁)`.

## Main definitions

* `Calibration.value`: the calibrated value.

## Main statements

* `Calibration.at_first`, `Calibration.at_second`: **the line passes through both points**.
* `Calibration.mono`: a higher reading never gives a lower value.

## Implementation notes

A straight line only: a nonlinear sensor needs more points.

## Tags

instrumentation, calibration, linear interpolation
-/

namespace Englib

namespace Calibration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Calibrated value of the reading `r`: `y₁ + (y₂ − y₁)(r − r₁) / (r₂ − r₁)`. -/
def value (r₁ y₁ r₂ y₂ r : K) : K := y₁ + (y₂ - y₁) * (r - r₁) / (r₂ - r₁)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The line passes through the first point.** -/
theorem at_first (r₁ y₁ r₂ y₂ : K) : value r₁ y₁ r₂ y₂ r₁ = y₁ := by
  simp [value]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The line passes through the second point.** -/
theorem at_second {r₁ r₂ : K} (y₁ y₂ : K) (h : r₁ ≠ r₂) : value r₁ y₁ r₂ y₂ r₂ = y₂ := by
  unfold value
  rw [mul_div_assoc, div_self (sub_ne_zero.mpr h.symm)]
  ring

/-- A higher reading never gives a lower value (when `r₁ < r₂` and `y₁ ≤ y₂`). -/
theorem mono {r₁ y₁ r₂ y₂ r r' : K} (hr : r₁ < r₂) (hy : y₁ ≤ y₂) (h : r ≤ r') :
    value r₁ y₁ r₂ y₂ r ≤ value r₁ y₁ r₂ y₂ r' := by
  unfold value
  have hd : 0 < r₂ - r₁ := sub_pos.mpr hr
  have m : (y₂ - y₁) * (r - r₁) ≤ (y₂ - y₁) * (r' - r₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hy)
  have := (div_le_div_iff_of_pos_right hd).2 m
  linarith

end Calibration

end Englib
