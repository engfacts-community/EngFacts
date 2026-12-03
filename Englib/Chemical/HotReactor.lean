/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reactors that heat up

## Main definitions

* `HotReactor.IsSteady`: steady stirred tank that makes heat and is cooled.

## Main statements

* `HotReactor.IsSteady.temperature_eq`: temperature from the conversion.
* `HotReactor.IsSteady.le_adiabatic`: **never hotter than without cooling and fully reacted**.
* `HotReactor.unique`: **only one steady temperature if cooling grows faster than the heat made**.
* `HotReactor.runaway`: above the steady temperature, if heat grows faster, the gap only grows.

## Implementation notes

Perfect mixing, constant heat capacity, one reaction that releases heat. Only steady states and the
direction of change are covered, not how fast a runaway is. This does not show that a reactor is
safe.

## Tags

reactor, exothermic reaction, thermal runaway, steady state
-/

namespace Englib

namespace HotReactor

/-- A steady tank: feed temperature `T₀`, temperature `T`, conversion `X` (from 0 to 1), rise `J`
of the temperature when everything reacts without cooling, relative cooling strength `u`, coolant
temperature `Tc`. Heat made equals heat carried away by the flow and by the coolant. -/
structure IsSteady (T₀ Tc J u X T : ℝ) : Prop where
  /-- Balance of heat, per unit of flow and heat capacity. -/
  balance : J * X = (T - T₀) + u * (T - Tc)
  /-- Conversion. -/
  nonneg : 0 ≤ X
  /-- At most everything reacts. -/
  le_one : X ≤ 1

namespace IsSteady

variable {T₀ Tc J u X T : ℝ}

/-- Temperature from the conversion. -/
theorem temperature_eq (h : IsSteady T₀ Tc J u X T) (hu : 1 + u ≠ 0) :
    T = (T₀ + u * Tc + J * X) / (1 + u) := by
  rw [eq_div_iff hu]
  linarith [h.balance]

/-- **Never hotter than without cooling and fully reacted**, if the coolant is no hotter than the
feed. -/
theorem le_adiabatic (h : IsSteady T₀ Tc J u X T) (hJ : 0 ≤ J) (hu : 0 ≤ u) (hc : Tc ≤ T₀) :
    T ≤ T₀ + J := by
  rw [h.temperature_eq (by linarith), div_le_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left h.le_one hJ
  have h2 := mul_le_mul_of_nonneg_left hc hu
  have h3 := mul_nonneg hJ hu
  linarith

end IsSteady

/-- **Only one steady temperature**: the heat made `g` grows by less than `a` per degree, and the
heat carried away by `a` per degree. -/
theorem unique {g : ℝ → ℝ} {a b S T : ℝ} (hg : ∀ x y, x < y → g y - g x < a * (y - x))
    (hS : g S = a * S - b) (hT : g T = a * T - b) : S = T := by
  rcases lt_trichotomy S T with h | h | h
  · linarith [hg S T h]
  · exact h
  · linarith [hg T S h]

/-- **Runaway**: from a steady temperature `S` on, if the heat made grows faster than the cooling,
any hotter state heats further. -/
theorem runaway {g : ℝ → ℝ} {a b S T : ℝ} (hg : ∀ y, S < y → a * (y - S) < g y - g S)
    (hS : g S = a * S - b) (h : S < T) : a * T - b < g T := by
  linarith [hg T h]

end HotReactor

end Englib
