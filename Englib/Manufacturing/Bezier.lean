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
# Curves in CAD (quadratic Bézier)

CAD programs draw smooth curves from control points. A quadratic Bézier curve is
`(1 - t)² P₀ + 2 (1 - t) t P₁ + t² P₂`; each coordinate is treated alike.

## Main definitions

* `Bezier.point`: one coordinate of the curve at the parameter `t`.

## Main statements

* `Bezier.point_zero`, `Bezier.point_one`: it starts on `P₀` and ends on `P₂`.
* `Bezier.min_le`, `Bezier.le_max`: **the curve stays within its control points** (convex hull
  property, per coordinate).

## Tags

Bézier curve, CAD, convex hull
-/

namespace Englib

namespace Bezier

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One coordinate of the curve at `t`. -/
def point (p₀ p₁ p₂ t : K) : K := (1 - t) ^ 2 * p₀ + 2 * (1 - t) * t * p₁ + t ^ 2 * p₂

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- It starts on `P₀`. -/
theorem point_zero (p₀ p₁ p₂ : K) : point p₀ p₁ p₂ 0 = p₀ := by
  simp [point]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- It ends on `P₂`. -/
theorem point_one (p₀ p₁ p₂ : K) : point p₀ p₁ p₂ 1 = p₂ := by
  simp [point]

/-- **The curve never goes below its lowest control point.** -/
theorem min_le {p₀ p₁ p₂ t : K} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (min p₀ p₁) p₂ ≤ point p₀ p₁ p₂ t := by
  have h0 : min (min p₀ p₁) p₂ ≤ p₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h1 : min (min p₀ p₁) p₂ ≤ p₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : min (min p₀ p₁) p₂ ≤ p₂ := min_le_right _ _
  have w1 : 0 ≤ 2 * (1 - t) * t := mul_nonneg (by linarith) ht0
  unfold point
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 h0), mul_nonneg w1 (sub_nonneg.2 h1),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)]

/-- **The curve never goes above its highest control point.** -/
theorem le_max {p₀ p₁ p₂ t : K} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    point p₀ p₁ p₂ t ≤ max (max p₀ p₁) p₂ := by
  have h0 : p₀ ≤ max (max p₀ p₁) p₂ := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : p₁ ≤ max (max p₀ p₁) p₂ := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : p₂ ≤ max (max p₀ p₁) p₂ := le_max_right _ _
  have w1 : 0 ≤ 2 * (1 - t) * t := mul_nonneg (by linarith) ht0
  unfold point
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 h0), mul_nonneg w1 (sub_nonneg.2 h1),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)]

end Bezier

end Englib
