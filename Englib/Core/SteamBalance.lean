/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.WetSteam

/-!
# Energy balances with water and steam

Energy balances of a boiler (or the water side of a steam generator) and of a turbine, with the
enthalpies of IAPWS-IF97 (`Core.Water`). The water states must be proved to be in range: liquid
feed water in region 1, steam in region 2.

## Main definitions

* `SteamBalance.Boiler`, `SteamBalance.Boiler.Check`: feed water heated into steam by a heat power.
* `SteamBalance.Turbine`, `SteamBalance.Turbine.Check`: steam expanded from a high to a low
  pressure, giving a power.
* `SteamBalance.WetTurbine`, `SteamBalance.WetTurbine.Check`: the same, with wet steam at the
  outlet (the last stages of most turbines).

## Main statements

* `SteamBalance.Boiler.Check.balance`: **the heat matches the steam flow**, with the enthalpies of
  IAPWS-IF97, within the tolerance.
* `SteamBalance.Boiler.Check.flow_le`: largest steam flow for this heat.
* `SteamBalance.Turbine.Check.balance`, `SteamBalance.Turbine.Check.power_bounds`: the same for a
  turbine.
* `SteamBalance.WetTurbine.Check.balance`: the same with wet steam at the outlet.

## Implementation notes

Units: MPa, K, kg/s, kW (kJ/kg times kg/s). Steady state; no heat lost to the surroundings and no
change of speed or height of the water. Wet steam (a mix of water and steam) is handled by
`WetTurbine`, from 273.15 K to 623.15 K (`Core.WetSteam`).

## Tags

boiler, steam generator, turbine, heat balance, IAPWS-IF97
-/

namespace Englib

namespace SteamBalance

open IF97

/-- Enthalpy gained by heating liquid water at `(pf, Tf)` into steam at `(ps, Ts)`, kJ/kg. -/
def gain (pf Tf ps Ts : ℚ) : ℚ := rawEnthalpy2 ps Ts - rawEnthalpy1 pf Tf

/-- Enthalpy given up by steam expanding from `(pi, Ti)` to `(po, To)`, kJ/kg. -/
def drop (pi Ti po To : ℚ) : ℚ := rawEnthalpy2 pi Ti - rawEnthalpy2 po To

/-- A boiler, or the water side of a steam generator, in steady state. -/
structure Boiler where
  /-- Pressure of the feed water, MPa. -/
  feedPressure : ℚ
  /-- Temperature of the feed water, K. -/
  feedTemperature : ℚ
  /-- Pressure of the steam, MPa. -/
  steamPressure : ℚ
  /-- Temperature of the steam, K. -/
  steamTemperature : ℚ
  /-- Steam flow, kg/s. -/
  flow : ℚ
  /-- Heat power given to the water, kW. -/
  heat : ℚ

namespace Boiler

variable (B : Boiler)

/-- Enthalpy gained by each kilogram. -/
def gain : ℚ :=
  SteamBalance.gain B.feedPressure B.feedTemperature B.steamPressure B.steamTemperature

/-- **Exact check**, with a relative tolerance `tol`. `bf` and `bs` are the hints of `Core.Water`:
`bf ^ 4` at most the feed pressure, `bs ^ 4` at least the steam pressure. -/
def Check (bf bs tol : ℚ) : Prop :=
  Liquid.Check B.feedPressure B.feedTemperature bf ∧
    Steam.Check B.steamPressure B.steamTemperature bs ∧ 0 < B.gain ∧ 0 < B.heat ∧
    0 ≤ tol ∧ |B.flow * B.gain - B.heat| ≤ tol * B.heat

instance decidableCheck (bf bs tol : ℚ) : Decidable (B.Check bf bs tol) := by
  unfold Check; infer_instance

variable {B} {bf bs tol : ℚ}

/-- The feed water is liquid (region 1). -/
theorem Check.feed (h : B.Check bf bs tol) : Liquid B.feedPressure B.feedTemperature :=
  h.1.valid

/-- The steam is in region 2. -/
theorem Check.steam (h : B.Check bf bs tol) : Steam B.steamPressure B.steamTemperature :=
  h.2.1.valid

/-- **The heat matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem Check.balance (h : B.Check bf bs tol) :
    |B.flow * (enthalpy2 _ _ h.steam - enthalpy1 _ _ h.feed) - B.heat| ≤ tol * B.heat :=
  h.2.2.2.2.2

/-- **Largest steam flow** for this heat. -/
theorem Check.flow_le (h : B.Check bf bs tol) : B.flow ≤ B.heat * (1 + tol) / B.gain := by
  rw [le_div_iff₀ h.2.2.1]
  have := (abs_le.mp h.2.2.2.2.2).2
  linarith

/-- **Smallest steam flow** for this heat. -/
theorem Check.le_flow (h : B.Check bf bs tol) : B.heat * (1 - tol) / B.gain ≤ B.flow := by
  rw [div_le_iff₀ h.2.2.1]
  have := (abs_le.mp h.2.2.2.2.2).1
  linarith

end Boiler

/-- A turbine (or a group of stages) in steady state. -/
structure Turbine where
  /-- Inlet pressure, MPa. -/
  inPressure : ℚ
  /-- Inlet temperature, K. -/
  inTemperature : ℚ
  /-- Outlet pressure, MPa. -/
  outPressure : ℚ
  /-- Outlet temperature, K. -/
  outTemperature : ℚ
  /-- Steam flow, kg/s. -/
  flow : ℚ
  /-- Power given to the shaft, kW. -/
  power : ℚ

namespace Turbine

variable (U : Turbine)

/-- Enthalpy given up by each kilogram. -/
def drop : ℚ := SteamBalance.drop U.inPressure U.inTemperature U.outPressure U.outTemperature

/-- **Exact check**: both ends are steam of region 2, the pressure falls, and the power matches. -/
def Check (bi bo tol : ℚ) : Prop :=
  Steam.Check U.inPressure U.inTemperature bi ∧ Steam.Check U.outPressure U.outTemperature bo ∧
    U.outPressure < U.inPressure ∧ 0 ≤ U.flow ∧ 0 ≤ tol ∧
    |U.flow * U.drop - U.power| ≤ tol * U.power

instance decidableCheck (bi bo tol : ℚ) : Decidable (U.Check bi bo tol) := by
  unfold Check; infer_instance

variable {U} {bi bo tol : ℚ}

/-- The inlet is steam of region 2. -/
theorem Check.inlet (h : U.Check bi bo tol) : Steam U.inPressure U.inTemperature := h.1.valid

/-- The outlet is steam of region 2 (not yet wet). -/
theorem Check.outlet (h : U.Check bi bo tol) : Steam U.outPressure U.outTemperature :=
  h.2.1.valid

/-- **The power matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem Check.balance (h : U.Check bi bo tol) :
    |U.flow * (enthalpy2 _ _ h.inlet - enthalpy2 _ _ h.outlet) - U.power| ≤ tol * U.power :=
  h.2.2.2.2.2

/-- **Bounds of the power** from the enthalpies: the flow times the drop is within the tolerance of
the power. -/
theorem Check.power_bounds (h : U.Check bi bo tol) :
    (1 - tol) * U.power ≤ U.flow * U.drop ∧ U.flow * U.drop ≤ (1 + tol) * U.power := by
  have := abs_le.mp h.2.2.2.2.2
  constructor <;> linarith [this.1, this.2]

end Turbine

/-- A turbine whose outlet is wet steam at the temperature `outTemperature` with the dryness
`outDryness`; its pressure is the saturation pressure. -/
structure WetTurbine where
  /-- Inlet pressure, MPa. -/
  inPressure : ℚ
  /-- Inlet temperature, K. -/
  inTemperature : ℚ
  /-- Outlet temperature, K (on the saturation line). -/
  outTemperature : ℚ
  /-- Outlet dryness (share of steam by mass). -/
  outDryness : ℚ
  /-- Steam flow, kg/s. -/
  flow : ℚ
  /-- Power given to the shaft, kW. -/
  power : ℚ

namespace WetTurbine

variable (U : WetTurbine)

/-- Power that the steam gives if the outlet enthalpy is `h`. -/
def powerAt (h : ℚ) : ℚ := U.flow * (rawEnthalpy2 U.inPressure U.inTemperature - h)

/-- **Exact check**: the inlet is steam of region 2; the outlet is wet steam bounded by
`Wet.Box` (hints `lo`, `hi`, `pc`, `w`), at a lower pressure; the power matches at both ends of
the bounds. -/
def Check (bi lo hi pc w tol : ℚ) : Prop :=
  Steam.Check U.inPressure U.inTemperature bi ∧
    Wet.Box U.outTemperature U.outDryness lo hi pc w ∧ pc + w < U.inPressure ∧ 0 ≤ U.flow ∧
    0 ≤ tol ∧
    |U.powerAt (Wet.center U.outTemperature U.outDryness pc -
      Wet.err U.outTemperature U.outDryness pc w) - U.power| ≤ tol * U.power ∧
    |U.powerAt (Wet.center U.outTemperature U.outDryness pc +
      Wet.err U.outTemperature U.outDryness pc w) - U.power| ≤ tol * U.power

instance decidableCheck (bi lo hi pc w tol : ℚ) : Decidable (U.Check bi lo hi pc w tol) := by
  unfold Check; infer_instance

variable {U} {bi lo hi pc w tol : ℚ}

/-- The inlet is steam of region 2. -/
theorem Check.inlet (h : U.Check bi lo hi pc w tol) : Steam U.inPressure U.inTemperature :=
  h.1.valid

/-- **The power matches the steam flow**, with the inlet enthalpy of IAPWS-IF97 and the wet steam
enthalpy at the outlet. -/
theorem Check.balance (h : U.Check bi lo hi pc w tol) :
    |(U.flow : ℝ) * (enthalpy2 _ _ h.inlet - wetEnthalpy U.outTemperature U.outDryness) - U.power| ≤
      tol * U.power := by
  obtain ⟨-, hb, -, hf, -, h1, h2⟩ := h
  have hw := hb.abs_sub_le
  unfold powerAt at h1 h2
  rw [enthalpy2]
  generalize Wet.center U.outTemperature U.outDryness pc = c at h1 h2 hw
  generalize Wet.err U.outTemperature U.outDryness pc w = e at h1 h2 hw
  generalize rawEnthalpy2 U.inPressure U.inTemperature = H at h1 h2 ⊢
  generalize wetEnthalpy U.outTemperature U.outDryness = y at hw ⊢
  have r1 : |(U.flow : ℝ) * (H - (c - e)) - U.power| ≤ tol * U.power := by exact_mod_cast h1
  have r2 : |(U.flow : ℝ) * (H - (c + e)) - U.power| ≤ tol * U.power := by exact_mod_cast h2
  have hf' : (0 : ℝ) ≤ U.flow := by exact_mod_cast hf
  have hy := abs_le.mp hw
  have g1 := abs_le.mp r1
  have g2 := abs_le.mp r2
  have m1 := mul_le_mul_of_nonneg_left (show (c : ℝ) - e ≤ y by linarith [hy.1]) hf'
  have m2 := mul_le_mul_of_nonneg_left (show y ≤ (c : ℝ) + e by linarith [hy.2]) hf'
  rw [abs_le]
  constructor <;> nlinarith

end WetTurbine

end SteamBalance

end Englib
