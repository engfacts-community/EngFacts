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
# Airspeed from the pitot tube

The pitot tube measures the dynamic pressure `q = ρ v² / 2`. The instrument assumes sea-level
density `ρ₀` (equivalent airspeed); the true airspeed is `EAS √(ρ₀ / ρ)`.

## Main definitions

* `AirData.trueAirspeed`.

## Main statements

* `AirData.dynamic_eq`: both speeds give the same dynamic pressure.
* `AirData.le_trueAirspeed`: **in thinner air the true airspeed is above the equivalent one**.

## Implementation notes

Incompressible air (low Mach number); position and instrument errors are not included.

## Tags

airspeed, pitot, avionics, air data
-/

namespace Englib

namespace AirData



/-- True airspeed (m/s) from the equivalent airspeed `eas`, densities `ρ₀` and `ρ` (kg/m³). -/
noncomputable def trueAirspeed (eas ρ₀ ρ : ℝ) : ℝ := eas * Real.sqrt (ρ₀ / ρ)

/-- Both give the same dynamic pressure. -/
theorem dynamic_eq {eas ρ₀ ρ : ℝ} (h0 : 0 ≤ ρ₀) (hρ : 0 < ρ) :
    ρ * trueAirspeed eas ρ₀ ρ ^ 2 / 2 = ρ₀ * eas ^ 2 / 2 := by
  unfold trueAirspeed
  rw [mul_pow, Real.sq_sqrt (div_nonneg h0 hρ.le)]
  field_simp

/-- **In thinner air the true airspeed is above the equivalent one.** -/
theorem le_trueAirspeed {eas ρ₀ ρ : ℝ} (he : 0 ≤ eas) (hρ : 0 < ρ) (h : ρ ≤ ρ₀) :
    eas ≤ trueAirspeed eas ρ₀ ρ := by
  unfold trueAirspeed
  have h1 : 1 ≤ ρ₀ / ρ := (one_le_div hρ).mpr h
  have := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_one] at this
  nlinarith

end AirData

end Englib
