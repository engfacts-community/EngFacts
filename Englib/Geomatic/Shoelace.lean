/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area of a parcel from its corners (shoelace formula)

A polygon with corners `(x i, y i)` in order has twice its signed area equal to
`∑ (x i y (i+1) - x (i+1) y i)`, the next corner after the last being the first.

## Main definitions

* `Shoelace.twiceArea`.

## Main statements

* `Shoelace.twiceArea_translate`: **moving the polygon does not change its area**.
* `Shoelace.twiceArea_scale`: scaling the map by `k` multiplies the area by `k²`.

## Implementation notes

Plane coordinates (a projection); the sign gives the direction of the corners.

## Tags

shoelace formula, polygon area, GIS, cadastre
-/

namespace Englib

namespace Shoelace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Twice the signed area of the polygon with corners `x`, `y`. -/
def twiceArea {n : ℕ} (x y : Fin n → K) : K :=
  ∑ i, (x i * y (finRotate n i) - x (finRotate n i) * y i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Moving the polygon does not change its area.** -/
theorem twiceArea_translate {n : ℕ} (x y : Fin n → K) (a b : K) :
    twiceArea (fun i => x i + a) (fun i => y i + b) = twiceArea x y := by
  unfold twiceArea
  have hx : ∑ i, x (finRotate n i) = ∑ i, x i := Equiv.sum_comp (finRotate n) x
  have hy : ∑ i, y (finRotate n i) = ∑ i, y i := Equiv.sum_comp (finRotate n) y
  have e : ∀ i, (x i + a) * (y (finRotate n i) + b) - (x (finRotate n i) + a) * (y i + b) =
      (x i * y (finRotate n i) - x (finRotate n i) * y i) + (a * y (finRotate n i) - a * y i) +
        (b * x i - b * x (finRotate n i)) := fun i => by ring
  rw [sum_congr rfl fun i _ => e i]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, hy]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Scaling the map by `k` multiplies the area by `k²`. -/
theorem twiceArea_scale {n : ℕ} (x y : Fin n → K) (k : K) :
    twiceArea (fun i => k * x i) (fun i => k * y i) = k ^ 2 * twiceArea x y := by
  unfold twiceArea
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Shoelace

end Englib
