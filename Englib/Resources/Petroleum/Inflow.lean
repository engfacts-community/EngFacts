/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow into a well

Steady radial flow (Darcy) from a reservoir ring of radius `re` into a well of radius `rw`.

## Main definitions

* `Inflow.rate`: `2π k h Δp / (μ log(re / rw))`.

## Main statements

* `Inflow.rate_eq`: **the rate is the productivity index times the drawdown**.
* `Inflow.rate_anti`: a larger drainage radius gives less flow for the same drawdown.

## Implementation notes

One phase, steady state, homogeneous reservoir, no skin. SI units: permeability `k` (m²), thickness
`h` (m), viscosity `μ` (Pa s), pressures in Pa.

## Tags

Darcy, radial flow, well, productivity index
-/

namespace Englib

namespace Inflow

/-- Flow rate (m³/s) for a drawdown `Δp` (Pa). -/
noncomputable def rate (k h μ re rw Δp : ℝ) : ℝ := 2 * Real.pi * k * h * Δp / (μ * Real.log
    (re / rw))

/-- **The rate is the productivity index (rate for one pascal) times the drawdown.** -/
theorem rate_eq (k h μ re rw Δp : ℝ) : rate k h μ re rw Δp = rate k h μ re rw 1 * Δp := by
  unfold rate
  ring

/-- A larger drainage radius gives less flow. -/
theorem rate_anti {k h μ re re' rw Δp : ℝ} (hN : 0 ≤ k * h * Δp) (hμ : 0 < μ) (hw : 0 < rw)
    (hr : rw < re) (hre : re ≤ re') : rate k h μ re' rw Δp ≤ rate k h μ re rw Δp := by
  have l1 : 0 < Real.log (re / rw) := Real.log_pos ((one_lt_div hw).mpr hr)
  have l2 : Real.log (re / rw) ≤ Real.log (re' / rw) :=
    Real.log_le_log (div_pos (by linarith) hw) (div_le_div_of_nonneg_right hre hw.le)
  unfold rate
  have hN' : 0 ≤ 2 * Real.pi * k * h * Δp := by
    have := Real.pi_pos
    nlinarith
  exact div_le_div_of_nonneg_left hN' (by positivity) (mul_le_mul_of_nonneg_left l2 hμ.le)

end Inflow

end Englib
