/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tunnel current

## Main definitions

* `Tunneling.current`: current through a thin gap, as in a scanning tunnelling microscope.

## Main statements

* `Tunneling.current_add`: **each step of distance divides the current by the same factor**.
* `Tunneling.current_anti`: a smaller gap gives more current.

## Implementation notes

Simple barrier, small voltage; `κ` depends on the material of the tip and of the surface.

## Tags

tunnelling, STM, nanoscale measurement
-/

namespace Englib

namespace Tunneling

/-- Current through a gap `d`: `I₀ exp (-2 κ d)`. -/
noncomputable def current (I₀ κ d : ℝ) : ℝ := I₀ * Real.exp (-(2 * κ * d))

/-- **Each step of distance divides the current by the same factor.** -/
theorem current_add (I₀ κ d e : ℝ) :
    current I₀ κ (d + e) = current I₀ κ d * Real.exp (-(2 * κ * e)) := by
  unfold current
  rw [mul_assoc I₀ (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- **A smaller gap gives more current.** -/
theorem current_anti {I₀ κ d e : ℝ} (hI : 0 ≤ I₀) (hκ : 0 ≤ κ) (hde : d ≤ e) :
    current I₀ κ e ≤ current I₀ κ d := by
  unfold current
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hI
  nlinarith

end Tunneling

end Englib
