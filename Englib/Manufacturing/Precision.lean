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
# Measuring at the wrong temperature

A part and a scale both expand with heat. If they expand alike, the reading stays right.

## Main definitions

* `Precision.reading`: length read for a part of length `L` (at the reference temperature), with
  expansion coefficients `αp` (part) and `αs` (scale), at a temperature difference `Δ`.

## Main statements

* `Precision.reading_same`: **same coefficient, exact reading**.
* `Precision.reading_ge`: a part that expands more reads long when it is warm.

## Implementation notes

Linear expansion, uniform temperature.

## Tags

thermal expansion, metrology, precision engineering
-/

namespace Englib

namespace Precision

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Length read: the part grows by `1 + αp Δ`, the units of the scale by `1 + αs Δ`. -/
def reading (L αp αs Δ : K) : K := L * (1 + αp * Δ) / (1 + αs * Δ)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Same coefficient, exact reading.** -/
theorem reading_same {L α Δ : K} (h : 1 + α * Δ ≠ 0) : reading L α α Δ = L := by
  unfold reading
  field_simp

/-- A part that expands more than the scale reads long when it is warm. -/
theorem reading_ge {L αp αs Δ : K} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hα : αs ≤ αp)
    (hs : 0 < 1 + αs * Δ) : L ≤ reading L αp αs Δ := by
  unfold reading
  rw [le_div_iff₀ hs]
  have : αs * Δ ≤ αp * Δ := mul_le_mul_of_nonneg_right hα hΔ
  nlinarith

end Precision

end Englib
