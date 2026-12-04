/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measuring flow with a venturi or an orifice

A constriction of area `A₂` (ratio of diameters `β`) creates a pressure difference `Δp`; the flow is
`Q = Cd A₂ √(2 Δp / (ρ (1 - β⁴)))`.

## Main definitions

* `Venturi.flow`.

## Main statements

* `Venturi.flow_four`: **four times the pressure difference, twice the flow** (why the
  differential pressure meters have a narrow range).
* `Venturi.flow_mono`: more pressure difference, more flow.

## Implementation notes

The discharge coefficient `Cd` comes from calibration or a standard for the device.

## Tags

venturi, orifice plate, flow measurement, discharge coefficient
-/

namespace Englib

namespace Venturi



/-- Flow (m³/s): discharge coefficient `Cd`, throat area `A₂` (m²), diameter ratio `β`, density `ρ`
(kg/m³), pressure difference `Δp` (Pa). -/
noncomputable def flow (Cd A₂ β ρ Δp : ℝ) : ℝ := Cd * A₂ * Real.sqrt (2 * Δp / (ρ * (1 - β ^ 4)))

/-- **Four times the pressure difference, twice the flow.** -/
theorem flow_four (Cd A₂ β ρ Δp : ℝ) : flow Cd A₂ β ρ (4 * Δp) = 2 * flow Cd A₂ β ρ Δp := by
  unfold flow
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 2 * (4 * Δp) / (ρ * (1 - β ^ 4)) = 4 * (2 * Δp / (ρ * (1 - β ^ 4))) by ring,
    Real.sqrt_mul (by norm_num), h4]
  ring

/-- More pressure difference, more flow. -/
theorem flow_mono {Cd A₂ β ρ Δp Δp' : ℝ} (hc : 0 ≤ Cd * A₂) (hρ : 0 < ρ * (1 - β ^ 4))
    (h : Δp ≤ Δp') : flow Cd A₂ β ρ Δp ≤ flow Cd A₂ β ρ Δp' :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hρ.le)) hc

end Venturi

end Englib
