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
# Long slopes (infinite slope)

A long slope of gradient `s = tan β`, a slip plane at depth `z`, soil of unit weight `γ`, cohesion
`c` and friction `μ = tan φ`. On the plane, `σ = γ z / (1 + s²)` and `τ = γ z s / (1 + s²)`.

## Main definitions

* `Slope.safety`: factor of safety `(c + σ μ) / τ`.

## Main statements

* `Slope.safety_dry`: without cohesion, the factor is `μ / s`.
* `Slope.stable_iff`: **a dry sand slope stands exactly when `s ≤ μ`**.
* `Slope.cohesion_helps`: cohesion only helps.

## Implementation notes

No water pressure, no earthquake; slopes given as gradients so that no trigonometry is needed.

## Tags

slope stability, infinite slope, factor of safety, geomechanics
-/

namespace Englib

namespace Slope

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Factor of safety: cohesion `c` (kPa), unit weight `γ` (kN/m³), depth `z` (m), friction `μ`,
gradient `s`. -/
def safety (c γ z μ s : K) : K := (c + γ * z / (1 + s ^ 2) * μ) / (γ * z * s / (1 + s ^ 2))

/-- Without cohesion, the factor is `μ / s`. -/
theorem safety_dry {γ z μ s : K} (hγz : γ * z ≠ 0) (hs : s ≠ 0) : safety 0 γ z μ s = μ / s := by
  have : (1 + s ^ 2) ≠ 0 := by positivity
  have hγ : γ ≠ 0 := left_ne_zero_of_mul hγz
  have hz : z ≠ 0 := right_ne_zero_of_mul hγz
  unfold safety
  field_simp
  ring

/-- **A dry sand slope stands exactly when it is no steeper than its friction.** -/
theorem stable_iff {γ z μ s : K} (hγz : 0 < γ * z) (hs : 0 < s) : 1 ≤ safety 0 γ z μ s ↔ s ≤ μ := by
  rw [safety_dry hγz.ne' hs.ne', le_div_iff₀ hs, one_mul]

/-- Cohesion only helps. -/
theorem cohesion_helps {c c' γ z μ s : K} (hγz : 0 < γ * z) (hs : 0 < s) (h : c ≤ c') :
    safety c γ z μ s ≤ safety c' γ z μ s := by
  unfold safety
  apply div_le_div_of_nonneg_right (by linarith)
  have : 0 < γ * z * s := mul_pos hγz hs
  positivity

end Slope

end Englib
