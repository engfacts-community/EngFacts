/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How a Mercator map stretches

On a Mercator map, lengths near latitude `φ` are enlarged by `k = 1 / cos φ` in every direction, so
areas by `k²`.

## Main definitions

* `Mercator.scale`: `1 / cos φ`.

## Main statements

* `Mercator.one_le_scale`: **a Mercator map never shrinks**.
* `Mercator.scale_zero`: true scale on the equator.

## Implementation notes

Sphere; on the ellipsoid the factor differs slightly.

## Tags

Mercator, map projection, scale factor, cartography
-/

namespace Englib

namespace Mercator

/-- Scale factor at latitude `φ` (radians). -/
noncomputable def scale (φ : ℝ) : ℝ := 1 / Real.cos φ

/-- **A Mercator map never shrinks.** -/
theorem one_le_scale {φ : ℝ} (h1 : -(Real.pi / 2) < φ) (h2 : φ < Real.pi / 2) : 1 ≤ scale φ := by
  unfold scale
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  rw [le_div_iff₀ hc, one_mul]
  exact Real.cos_le_one φ

/-- True scale on the equator. -/
theorem scale_zero : scale 0 = 1 := by
  simp [scale]

end Mercator

end Englib
