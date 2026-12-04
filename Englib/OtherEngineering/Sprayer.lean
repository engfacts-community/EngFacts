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
# Sprayer calibration

A sprayer moving at speed `v` (m/s) with swath width `w` (m) and total nozzle flow `q` (m³/s)
applies `q / (v w)` (m³ per m²) on the field.

## Main definitions

* `Sprayer.rate`: application rate `q / (v w)`.

## Main statements

* `Sprayer.rate_le_iff`: **at most `R` exactly when `q ≤ R v w`**.
* `Sprayer.rate_flow`: the flow `R v w` gives exactly `R`.

## Implementation notes

Even spray across the swath, constant speed. SI units: multiply by 10⁷ to get L/ha.

## Tags

agricultural engineering, sprayer, calibration
-/

namespace Englib

namespace Sprayer

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Application rate `q / (v w)` (m³/m²): flow `q` (m³/s), speed `v` (m/s), swath width `w` (m). -/
def rate (q v w : K) : K := q / (v * w)

/-- **The rate is at most `R` exactly when `q ≤ R v w`.** -/
theorem rate_le_iff {q v w R : K} (hv : 0 < v) (hw : 0 < w) : rate q v w ≤ R ↔ q ≤ R * (v * w) := by
  unfold rate
  rw [div_le_iff₀ (mul_pos hv hw)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The flow `R v w` gives exactly the rate `R`. -/
theorem rate_flow {v w : K} (hv : v ≠ 0) (hw : w ≠ 0) (R : K) : rate (R * (v * w)) v w = R := by
  unfold rate
  exact mul_div_cancel_right₀ R (mul_ne_zero hv hw)

end Sprayer

end Englib
