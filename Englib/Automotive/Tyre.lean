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
# Tyre size and speedometer error

A speedometer counts wheel turns. Calibrated for a tyre of diameter `D`, it shows `v`; with a tyre
of diameter `D'` the true speed is `v D' / D`. A tyre marked `w/a Rr` has the diameter
`r × 25.4 + 2 w a / 100` mm.

## Main definitions

* `Tyre.trueSpeed`, `Tyre.inchMM`, `Tyre.diameter`.

## Main statements

* `Tyre.trueSpeed_gt`: **bigger tyres, the true speed is higher than shown**.
* `Tyre.diameter_205_55_16`: a 205/55 R16 tyre is 631.9 mm across.

## Implementation notes

Unloaded diameter; a loaded tyre rolls on a slightly smaller radius.

## Tags

tyre, speedometer, wheel diameter
-/

namespace Englib

namespace Tyre

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- True speed when the speedometer, calibrated for the diameter `D`, shows `v` on a tyre of
diameter `D'`. -/
def trueSpeed (v D D' : K) : K := v * D' / D

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Same tyre, no error. -/
theorem trueSpeed_same {v D : K} (hD : D ≠ 0) : trueSpeed v D D = v := by
  unfold trueSpeed
  field_simp

/-- **Bigger tyres: the true speed is higher than the speed shown.** -/
theorem trueSpeed_gt {v D D' : K} (hv : 0 < v) (hD : 0 < D) (h : D < D') :
    v < trueSpeed v D D' := by
  unfold trueSpeed
  rw [lt_div_iff₀ hD]
  nlinarith

end Tyre

namespace Tyre

/-- Millimetres per inch: exactly 25.4 (international yard and pound agreement, 1959). -/
def inchMM : ℚ := 254 / 10

/-- Diameter (mm) of a tyre marked `w/a Rr`: width `w` (mm), aspect ratio `a` (%), rim `r`
(inches). -/
def diameter (w a r : ℚ) : ℚ := r * inchMM + 2 * w * a / 100

/-- A 205/55 R16 tyre is 631.9 mm across. -/
theorem diameter_205_55_16 : diameter 205 55 16 = 6319 / 10 := by norm_num [diameter, inchMM]

end Tyre

end Englib
