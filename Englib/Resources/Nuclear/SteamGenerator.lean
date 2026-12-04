/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.SteamBalance
import Englib.Core.Validity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steam generator

Hot water in tubes boils water outside, which stays at its boiling temperature.

## Main definitions

* `Nuclear.SteamGenerator`; `heat`: heat power; `outlet`: temperature of the water leaving.
* `Nuclear.SteamGenerator.guaranteed`: a rational lower bound of the heat.
* `Nuclear.SteamGenerator.Check`: enough heat, with a proof of being in range.

## Main statements

* `Nuclear.SteamGenerator.sat_lt_outlet`: the water never cools below the boiling side.
* `Nuclear.SteamGenerator.heat_mono`: **fewer tubes never transfer more heat**.
* `Nuclear.SteamGenerator.heat_lt`, `heat_le_area`: limits from flow and area.
* `Nuclear.SteamGenerator.le_heat_of_check`: the check proves the heat.
* `Nuclear.steamFlow_balance`: steam made by a heat power; `Nuclear.steamFlowWater_balance`: the
  same with the water and steam values of IAPWS-IF97, only for states in range.
* `Nuclear.SteamGenerator.covers`: a checked steam generator covers a water-side heat balance.

## Implementation notes

Steady state, one direction, constant properties and heat transfer coefficient, uniform
boiling temperature, no loss. Valid only inside the tests from which the coefficient
comes (`Check` asks for `Validity.InHull`); outside, refused. Plugged tubes: multiply the
conductance by the remaining fraction. Vibration, dry-out, tube cracks: not covered.

## Tags

steam generator, heat exchanger, tube plugging, range of validity
-/

namespace Englib

namespace Nuclear

/-- A steam generator. Consistent units. -/
structure SteamGenerator where
  /-- Heat capacity flow of the hot water (mass flow times heat capacity). -/
  flow : ℚ
  /-- Conductance: heat transfer coefficient times area. -/
  cond : ℚ
  /-- Inlet temperature of the hot water. -/
  hot : ℚ
  /-- Boiling temperature outside the tubes. -/
  sat : ℚ

namespace SteamGenerator

variable (g : SteamGenerator)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < g.flow ∧ 0 < g.cond ∧ g.sat < g.hot

instance decidableSound : Decidable g.Sound := by unfold Sound; infer_instance

/-- Fraction of the temperature difference left at the outlet. -/
noncomputable def left : ℝ := Real.exp (-((g.cond : ℝ) / g.flow))

/-- Heat power. -/
noncomputable def heat : ℝ := (g.flow : ℝ) * (g.hot - g.sat) * (1 - g.left)

/-- Outlet temperature. -/
noncomputable def outlet : ℝ := g.sat + (g.hot - g.sat) * g.left

/-- The hot water loses exactly the heat. -/
theorem heat_eq : g.heat = g.flow * (g.hot - g.outlet) := by
  unfold heat outlet
  ring

variable {g}

private theorem Sound.real (h : g.Sound) :
    (0 : ℝ) < g.flow ∧ (0 : ℝ) < g.cond ∧ (0 : ℝ) < g.hot - g.sat := by
  refine ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, ?_⟩
  have : (g.sat : ℝ) < g.hot := by exact_mod_cast h.2.2
  linarith

/-- **The water never cools below the boiling side.** -/
theorem sat_lt_outlet (h : g.Sound) : (g.sat : ℝ) < g.outlet := by
  have := mul_pos h.real.2.2 (Real.exp_pos (-((g.cond : ℝ) / g.flow)))
  unfold outlet left
  linarith

/-- No more heat than the flow carries. -/
theorem heat_lt (h : g.Sound) : g.heat < g.flow * (g.hot - g.sat) := by
  have := mul_pos (mul_pos h.real.1 h.real.2.2) (Real.exp_pos (-((g.cond : ℝ) / g.flow)))
  unfold heat left
  linarith

/-- No more heat than the area lets through. -/
theorem heat_le_area (h : g.Sound) : g.heat ≤ g.cond * (g.hot - g.sat) := by
  have hf := h.real.1
  have h1 := Real.add_one_le_exp (-((g.cond : ℝ) / g.flow))
  have h2 : 1 - g.left ≤ (g.cond : ℝ) / g.flow := by unfold left; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hf h.real.2.2).le
  have h4 : (g.flow : ℝ) * (g.hot - g.sat) * (g.cond / g.flow) = g.cond * (g.hot - g.sat) := by
    field_simp
  unfold heat
  linarith

/-- **Less conductance (plugged tubes), no more heat.** -/
theorem heat_mono (h : g.Sound) {c : ℚ} (hc : c ≤ g.cond) :
    ({ g with cond := c } : SteamGenerator).heat ≤ g.heat := by
  have hf := h.real.1
  have hc' : (c : ℝ) ≤ g.cond := by exact_mod_cast hc
  have h1 : Real.exp (-((g.cond : ℝ) / g.flow)) ≤ Real.exp (-((c : ℝ) / g.flow)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hc' hf.le))
  unfold heat left
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hf h.real.2.2).le

variable (g)

/-- Rational lower bound of the heat. -/
def guaranteed : ℚ := g.flow * (g.hot - g.sat) * (g.cond / (g.flow + g.cond))

variable {g}

/-- The heat is at least the guaranteed one. -/
theorem guaranteed_le_heat (h : g.Sound) : (g.guaranteed : ℝ) ≤ g.heat := by
  obtain ⟨hf, hc, hT⟩ := h.real
  have hx : 0 < (g.cond : ℝ) / g.flow := div_pos hc hf
  have h1 := Real.add_one_le_exp ((g.cond : ℝ) / g.flow)
  have h2 : g.left ≤ (g.flow : ℝ) / (g.flow + g.cond) := by
    unfold left
    rw [Real.exp_neg, show (g.flow : ℝ) / (g.flow + g.cond) = ((g.cond : ℝ) / g.flow + 1)⁻¹ by
      field_simp; ring]
    exact inv_anti₀ (by linarith) h1
  have h3 : (g.cond : ℝ) / (g.flow + g.cond) = 1 - g.flow / (g.flow + g.cond) := by
    have : (g.flow : ℝ) + g.cond ≠ 0 := by positivity
    field_simp
    ring
  unfold guaranteed heat
  push_cast
  rw [h3]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hf hT).le

/-- Exact check: in the range of the tests, and enough guaranteed heat. -/
def Check (g : SteamGenerator) (tests : List Validity.Point) (use : Validity.Point)
    (needed : ℚ) : Prop :=
  Validity.InHull tests use ∧ g.Sound ∧ needed ≤ g.guaranteed

instance decidableCheck (g : SteamGenerator) (tests : List Validity.Point)
    (use : Validity.Point) (needed : ℚ) :
    Decidable (g.Check tests use needed) := by
  unfold Check; infer_instance

/-- **The check proves the heat.** -/
theorem le_heat_of_check {tests : List Validity.Point} {use : Validity.Point} {needed : ℚ}
    (h : g.Check tests use needed) : (needed : ℝ) ≤ g.heat :=
  le_trans (by exact_mod_cast h.2.2) (guaranteed_le_heat h.2.1)

/-- **Outside the tests: refused.** -/
theorem not_check_of_not_inHull {tests : List Validity.Point} {use : Validity.Point} {needed : ℚ}
    (h : ¬ Validity.InHull tests use) : ¬ g.Check tests use needed := fun hc => h hc.1

end SteamGenerator

/-- Steam flow made by heat `Q`, when each unit of mass takes `gain`. -/
def steamFlow (Q gain : ℚ) : ℚ := Q / gain

/-- This flow takes exactly the heat. -/
theorem steamFlow_balance {Q gain : ℚ} (h : gain ≠ 0) : steamFlow Q gain * gain = Q :=
  div_mul_cancel₀ Q h

/-- Steam flow made by the heat `Q` from feed water at `(pf, Tf)` into steam at `(ps, Ts)`, with the
enthalpies of IAPWS-IF97. **Needs proofs that both water states are in range.** -/
def steamFlowWater (Q pf Tf ps Ts : ℚ) (hf : IF97.Liquid pf Tf) (hs : IF97.Steam ps Ts) : ℚ :=
  steamFlow Q (IF97.enthalpy2 ps Ts hs - IF97.enthalpy1 pf Tf hf)

/-- This flow takes exactly the heat. -/
theorem steamFlowWater_balance {Q pf Tf ps Ts : ℚ} (hf : IF97.Liquid pf Tf) (hs : IF97.Steam ps Ts)
    (h : IF97.enthalpy2 ps Ts hs - IF97.enthalpy1 pf Tf hf ≠ 0) :
    steamFlowWater Q pf Tf ps Ts hf hs * (IF97.enthalpy2 ps Ts hs - IF97.enthalpy1 pf Tf hf) = Q :=
  steamFlow_balance h

/-- **A steam generator that passes its check can feed a boiler balance** that needs no more than
the checked heat: the real heat covers the heat of the water side. -/
theorem SteamGenerator.covers {g : SteamGenerator} {tests : List Validity.Point}
    {use : Validity.Point} {needed : ℚ} (hg : g.Check tests use needed)
    {B : SteamBalance.Boiler} (hQ : B.heat ≤ needed) : (B.heat : ℝ) ≤ g.heat :=
  le_trans (by exact_mod_cast hQ) (SteamGenerator.le_heat_of_check hg)

end Nuclear

end Englib
