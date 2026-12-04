/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chip yield

Defects land at random with density `D` per area. A die of area `A` has no defect with the
probability `e^(-D A)` (Poisson model).

## Main definitions

* `ChipYield.yield`.

## Main statements

* `ChipYield.yield_add`: **the yield of two areas is the product of the yields**.
* `ChipYield.yield_anti`: larger dies, lower yield.

## Implementation notes

Defects independent and uniform; clustered defects give higher yields (negative binomial models).

## Tags

nanomanufacturing, yield, defect density, Poisson
-/

namespace Englib

namespace ChipYield



/-- Share of good dies. -/
noncomputable def yield (D A : ℝ) : ℝ := Real.exp (-(D * A))

/-- **The yield of two areas is the product of the yields.** -/
theorem yield_add (D A B : ℝ) : yield D (A + B) = yield D A * yield D B := by
  unfold yield
  rw [← Real.exp_add]
  ring_nf

/-- Larger dies, lower yield. -/
theorem yield_anti {D A B : ℝ} (hD : 0 ≤ D) (h : A ≤ B) : yield D B ≤ yield D A :=
  Real.exp_le_exp.mpr (by nlinarith)

end ChipYield

end Englib
