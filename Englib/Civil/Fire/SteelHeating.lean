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
# Steel heating in a fire

A steel member without protection, in hot gas at a constant temperature `θg`, warms up as a single
lump: `θ(t) = θg + (θ₀ - θg) e^(-t/τ)`, with the time constant `τ = ρ c / (h (A/V))`.

## Main definitions

* `SteelHeating.temp`: temperature at time `t`.
* `SteelHeating.timeConstant`: `ρ c / (h S)` with the section factor `S = A / V` (1/m).

## Main statements

* `SteelHeating.temp_le`: **the steel never gets hotter than the gas**.
* `SteelHeating.le_temp`, `SteelHeating.temp_mono`: it only warms up.
* `SteelHeating.timeConstant_anti`: **a larger section factor (thinner member) heats faster**.

## Implementation notes

A real fire curve rises with time and `h` includes radiation; this model has a constant gas
temperature and `h`. It explains the trend, not a fire rating.

## Tags

fire, steel, lumped capacitance, section factor
-/

namespace Englib

namespace SteelHeating

/-- Steel temperature (°C) at time `t` (s): gas `θg`, start `θ₀`, time constant `τ` (s). -/
noncomputable def temp (θg θ₀ τ t : ℝ) : ℝ := θg + (θ₀ - θg) * Real.exp (-(t / τ))

/-- Time constant (s): density `ρ` (kg/m³), heat capacity `c` (J/(kg K)), heat transfer `h`
(W/(m² K)), section factor `S` (1/m). -/
noncomputable def timeConstant (ρ c h S : ℝ) : ℝ := ρ * c / (h * S)

/-- **The steel never gets hotter than the gas.** -/
theorem temp_le {θg θ₀ τ t : ℝ} (h : θ₀ ≤ θg) : temp θg θ₀ τ t ≤ θg := by
  unfold temp
  nlinarith [Real.exp_pos (-(t / τ))]

/-- The steel never gets colder than at the start. -/
theorem le_temp {θg θ₀ τ t : ℝ} (h : θ₀ ≤ θg) (ht : 0 ≤ t / τ) : θ₀ ≤ temp θg θ₀ τ t := by
  unfold temp
  have : Real.exp (-(t / τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- It only warms up. -/
theorem temp_mono {θg θ₀ τ t t' : ℝ} (h : θ₀ ≤ θg) (hτ : 0 < τ) (ht : t ≤ t') :
    temp θg θ₀ τ t ≤ temp θg θ₀ τ t' := by
  unfold temp
  have : Real.exp (-(t' / τ)) ≤ Real.exp (-(t / τ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ht hτ.le))
  nlinarith

/-- **A larger section factor heats faster** (smaller time constant). -/
theorem timeConstant_anti {ρ c h S S' : ℝ} (hρc : 0 ≤ ρ * c) (hh : 0 < h) (hS : 0 < S)
    (hS' : S ≤ S') : timeConstant ρ c h S' ≤ timeConstant ρ c h S :=
  div_le_div_of_nonneg_left hρc (by positivity) (mul_le_mul_of_nonneg_left hS' hh.le)

end SteelHeating

end Englib
