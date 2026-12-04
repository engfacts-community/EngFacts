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
# Interpolating heights

Contours are drawn by linear interpolation: between points of heights `z₁` and `z₂`, the point at
the fraction `t` of the way has height `z₁ + (z₂ − z₁) t`.

## Main definitions

* `Contour.height`: `z₁ + (z₂ − z₁) t`.

## Main statements

* `Contour.between`: **for `0 ≤ t ≤ 1` the height lies between `z₁` and `z₂`**.
* `Contour.height_at`: the contour `c` crosses at `t = (c − z₁) / (z₂ − z₁)`.

## Implementation notes

Straight ground between the two points.

## Tags

contours, interpolation, digital terrain model
-/

namespace Englib

namespace Contour

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Height `z₁ + (z₂ − z₁) t` at the fraction `t` of the way. -/
def height (z₁ z₂ t : K) : K := z₁ + (z₂ - z₁) * t

/-- **For `0 ≤ t ≤ 1` the height lies between `z₁` and `z₂`.** -/
theorem between {z₁ z₂ t : K} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    min z₁ z₂ ≤ height z₁ z₂ t ∧ height z₁ z₂ t ≤ max z₁ z₂ := by
  unfold height
  rcases le_total z₁ z₂ with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The contour of height `c` crosses at `t = (c − z₁) / (z₂ − z₁)`. -/
theorem height_at {z₁ z₂ c : K} (h : z₁ ≠ z₂) :
    height z₁ z₂ ((c - z₁) / (z₂ - z₁)) = c := by
  unfold height
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.symm)]
  ring

end Contour

end Englib
