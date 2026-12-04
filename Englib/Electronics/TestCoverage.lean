/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chips that pass the test but are bad (Williams–Brown)

With a manufacturing yield `Y` and a test fault coverage `T`, the share of shipped chips that are
bad is `1 - Y^(1 - T)`.

## Main definitions

* `TestCoverage.defectLevel`.

## Main statements

* `TestCoverage.defectLevel_full`: **full coverage, no bad chip shipped**.
* `TestCoverage.defectLevel_anti`: more coverage, fewer bad chips shipped.

## Implementation notes

Faults are independent and equally likely (the assumption of the model).

## Tags

defect level, fault coverage, yield, test
-/

namespace Englib

namespace TestCoverage

/-- Share of bad chips among those shipped: yield `Y`, coverage `T`. -/
noncomputable def defectLevel (Y T : ℝ) : ℝ := 1 - Y ^ (1 - T)

/-- **Full coverage, no bad chip shipped.** -/
theorem defectLevel_full (Y : ℝ) : defectLevel Y 1 = 0 := by
  simp [defectLevel]

/-- More coverage, fewer bad chips shipped. -/
theorem defectLevel_anti {Y T T' : ℝ} (hY0 : 0 < Y) (hY1 : Y ≤ 1) (h : T ≤ T') :
    defectLevel Y T' ≤ defectLevel Y T := by
  unfold defectLevel
  have := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith : 1 - T' ≤ 1 - T)
  linarith

end TestCoverage

end Englib
