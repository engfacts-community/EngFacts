/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Water
import Englib.Cert.Core.WetSteam
import Englib.Core.SteamEntropy

/-!
# Boiler and turbine certificates (JSON)

A `boiler` certificate claims that a heat power turns a steam flow of feed water into steam, with
the water and steam values of IAPWS-IF97. A `turbine` certificate claims that a steam flow
expanding between two states gives a shaft power.

```json
{ "kind": "boiler", "feedPressure": {}, "feedTemperature": {}, "steamPressure": {},
  "steamTemperature": {}, "flow": {}, "heat": {}, "tolerance": {} }
{ "kind": "turbine", "inPressure": {}, "inTemperature": {}, "outPressure": {},
  "outTemperature": {}, "flow": {}, "power": {}, "tolerance": {} }
{ "kind": "wet-turbine", "inPressure": {}, "inTemperature": {}, "outTemperature": {},
  "outDryness": {}, "flow": {}, "power": {}, "tolerance": {} }
```

Units: MPa, K, kg/s, kW. The tolerance is relative.

## Main definitions

* `Cert.BoilerLit`, `Cert.VerifiedBoiler`, `Cert.verifyBoilerJson`.
* `Cert.TurbineLit`, `Cert.VerifiedTurbine`, `Cert.verifyTurbineJson`.
* `Cert.WetTurbineLit`, `Cert.VerifiedWetTurbine`, `Cert.verifyWetTurbineJson`: wet steam at the
  outlet.

## Main statements

* `Cert.VerifiedBoiler.balance`, `Cert.VerifiedTurbine.balance`, `Cert.VerifiedWetTurbine.balance`:
  what is proved.
* `Cert.VerifiedTurbine.entropy_le`, `Cert.VerifiedWetTurbine.entropy_le`: **the second law** holds:
  a turbine that would lower the entropy of the steam is refused.

## Implementation notes

The hints for `p ^ (1/4)` are found by `Cert.fourthRoot`; the checks of `Core.Water` decide.

## Tags

certificate, JSON, boiler, steam generator, turbine, IAPWS-IF97
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) boiler certificate. -/
structure BoilerLit where
  /-- Must be `"boiler"`. -/
  kind : String
  /-- Pressure of the feed water, MPa. -/
  feedPressure : RatLit
  /-- Temperature of the feed water, K. -/
  feedTemperature : RatLit
  /-- Pressure of the steam, MPa. -/
  steamPressure : RatLit
  /-- Temperature of the steam, K. -/
  steamTemperature : RatLit
  /-- Steam flow, kg/s. -/
  flow : RatLit
  /-- Heat power, kW. -/
  heat : RatLit
  /-- Relative tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified boiler certificate. -/
structure VerifiedBoiler where
  /-- The boiler. -/
  data : SteamBalance.Boiler
  /-- Hint for the feed water. -/
  bf : ℚ
  /-- Hint for the steam. -/
  bs : ℚ
  /-- Relative tolerance. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : data.Check bf bs tol

/-- **The heat matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem VerifiedBoiler.balance (V : VerifiedBoiler) :
    |V.data.flow * (IF97.enthalpy2 _ _ V.ok.steam - IF97.enthalpy1 _ _ V.ok.feed) - V.data.heat| ≤
      V.tol * V.data.heat :=
  V.ok.balance

/-- Validate a raw `boiler` certificate. -/
def verifyBoiler (c : BoilerLit) : Except String VerifiedBoiler := do
  unless c.kind = "boiler" do throw s!"kind: expected \"boiler\", got \"{c.kind}\""
  checkVector "data" #[c.feedPressure, c.feedTemperature, c.steamPressure, c.steamTemperature,
    c.flow, c.heat, c.tolerance] 7
  let B : SteamBalance.Boiler := ⟨c.feedPressure.toRat, c.feedTemperature.toRat,
    c.steamPressure.toRat, c.steamTemperature.toRat, c.flow.toRat, c.heat.toRat⟩
  let tol := c.tolerance.toRat
  let bf := (fourthRoot B.feedPressure 60).1
  let bs := (fourthRoot B.steamPressure 60).2
  if h : B.Check bf bs tol then pure ⟨B, bf, bs, tol, h⟩
  else
    unless decide (IF97.Liquid.Check B.feedPressure B.feedTemperature bf) do
      throw "feed water: not liquid water of region 1 of IAPWS-IF97"
    unless decide (IF97.Steam.Check B.steamPressure B.steamTemperature bs) do
      throw "steam: not steam of region 2 of IAPWS-IF97"
    unless decide (0 < B.gain ∧ 0 < B.heat ∧ 0 ≤ tol) do
      throw "data: the steam must hold more energy than the feed water, and the heat be positive"
    throw s!"heat: the steam flow needs {(B.flow * B.gain).floor} kW, not within the tolerance \
      of {B.heat}"

/-- Parse a JSON string and `verifyBoiler` it. -/
def verifyBoilerJson (s : String) : Except String VerifiedBoiler := do
  let j ← Json.parse s
  let c ← fromJson? (α := BoilerLit) j
  verifyBoiler c

/-- Raw (untrusted) turbine certificate. -/
structure TurbineLit where
  /-- Must be `"turbine"`. -/
  kind : String
  /-- Inlet pressure, MPa. -/
  inPressure : RatLit
  /-- Inlet temperature, K. -/
  inTemperature : RatLit
  /-- Outlet pressure, MPa. -/
  outPressure : RatLit
  /-- Outlet temperature, K. -/
  outTemperature : RatLit
  /-- Steam flow, kg/s. -/
  flow : RatLit
  /-- Shaft power, kW. -/
  power : RatLit
  /-- Relative tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified turbine certificate. -/
structure VerifiedTurbine where
  /-- The turbine. -/
  data : SteamBalance.Turbine
  /-- Hint for the inlet. -/
  bi : ℚ
  /-- Hint for the outlet. -/
  bo : ℚ
  /-- Relative tolerance. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : data.Check bi bo tol
  /-- Hint for the logarithm at the inlet. -/
  ki : ℤ
  /-- Hint for the logarithm at the outlet. -/
  ko : ℤ
  /-- **Proof** of the second law. -/
  law : data.SecondLaw ki ko 40

/-- **The entropy of the steam does not fall**: the turbine is physically possible. -/
theorem VerifiedTurbine.entropy_le (V : VerifiedTurbine) :
    IF97.entropy2 V.data.inPressure V.data.inTemperature ≤
      IF97.entropy2 V.data.outPressure V.data.outTemperature :=
  V.law.le

/-- **The power matches the steam flow**, with the enthalpies of IAPWS-IF97. -/
theorem VerifiedTurbine.balance (V : VerifiedTurbine) :
    |V.data.flow * (IF97.enthalpy2 _ _ V.ok.inlet - IF97.enthalpy2 _ _ V.ok.outlet) -
      V.data.power| ≤ V.tol * V.data.power :=
  V.ok.balance

/-- Validate a raw `turbine` certificate. -/
def verifyTurbine (c : TurbineLit) : Except String VerifiedTurbine := do
  unless c.kind = "turbine" do throw s!"kind: expected \"turbine\", got \"{c.kind}\""
  checkVector "data" #[c.inPressure, c.inTemperature, c.outPressure, c.outTemperature, c.flow,
    c.power, c.tolerance] 7
  let U : SteamBalance.Turbine := ⟨c.inPressure.toRat, c.inTemperature.toRat,
    c.outPressure.toRat, c.outTemperature.toRat, c.flow.toRat, c.power.toRat⟩
  let tol := c.tolerance.toRat
  let bi := (fourthRoot U.inPressure 60).2
  let bo := (fourthRoot U.outPressure 60).2
  let ki := LogBounds.choose U.inPressure
  let ko := LogBounds.choose U.outPressure
  if h : U.Check bi bo tol then
    if hl : U.SecondLaw ki ko 40 then pure ⟨U, bi, bo, tol, h, ki, ko, hl⟩
    else throw "second law: the entropy of the steam would fall (or is too close to call): \
      no turbine can give this outlet without exchanging heat"
  else
    unless decide (IF97.Steam.Check U.inPressure U.inTemperature bi) do
      throw "inlet: not steam of region 2 of IAPWS-IF97"
    unless decide (IF97.Steam.Check U.outPressure U.outTemperature bo) do
      throw "outlet: not steam of region 2 of IAPWS-IF97 (for wet steam, use the kind wet-turbine)"
    unless decide (U.outPressure < U.inPressure ∧ 0 ≤ U.flow ∧ 0 ≤ tol) do
      throw "data: the pressure must fall, the flow and tolerance must not be negative"
    throw s!"power: the steam gives {(U.flow * U.drop).floor} kW, not within the tolerance \
      of {U.power}"

/-- Parse a JSON string and `verifyTurbine` it. -/
def verifyTurbineJson (s : String) : Except String VerifiedTurbine := do
  let j ← Json.parse s
  let c ← fromJson? (α := TurbineLit) j
  verifyTurbine c

/-- Raw (untrusted) wet turbine certificate. -/
structure WetTurbineLit where
  /-- Must be `"wet-turbine"`. -/
  kind : String
  /-- Inlet pressure, MPa. -/
  inPressure : RatLit
  /-- Inlet temperature, K. -/
  inTemperature : RatLit
  /-- Outlet temperature, K (wet steam). -/
  outTemperature : RatLit
  /-- Outlet dryness, from 0 to 1. -/
  outDryness : RatLit
  /-- Steam flow, kg/s. -/
  flow : RatLit
  /-- Shaft power, kW. -/
  power : RatLit
  /-- Relative tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified wet turbine certificate. -/
structure VerifiedWetTurbine where
  /-- The turbine. -/
  data : SteamBalance.WetTurbine
  /-- Hint for the inlet. -/
  bi : ℚ
  /-- Hints for the outlet. -/
  lo : ℚ
  /-- Hints for the outlet. -/
  hi : ℚ
  /-- Hints for the outlet. -/
  pc : ℚ
  /-- Hints for the outlet. -/
  w : ℚ
  /-- Relative tolerance. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : data.Check bi lo hi pc w tol
  /-- Hints for the logarithms. -/
  ki : ℤ
  /-- Hints for the logarithms. -/
  k1 : ℤ
  /-- Hints for the logarithms. -/
  k2 : ℤ
  /-- **Proof** of the second law. -/
  law : data.SecondLaw lo hi pc w ki k1 k2 40

/-- **The entropy of the steam does not fall**: the turbine is physically possible. -/
theorem VerifiedWetTurbine.entropy_le (V : VerifiedWetTurbine) :
    IF97.entropy2 V.data.inPressure V.data.inTemperature ≤
      IF97.wetEntropy V.data.outTemperature V.data.outDryness :=
  V.law.le

/-- **The power matches the steam flow**, with wet steam at the outlet. -/
theorem VerifiedWetTurbine.balance (V : VerifiedWetTurbine) :
    |(V.data.flow : ℝ) * (IF97.enthalpy2 _ _ V.ok.inlet -
      IF97.wetEnthalpy V.data.outTemperature V.data.outDryness) - V.data.power| ≤
      V.tol * V.data.power :=
  V.ok.balance

/-- Validate a raw `wet-turbine` certificate. -/
def verifyWetTurbine (c : WetTurbineLit) : Except String VerifiedWetTurbine := do
  unless c.kind = "wet-turbine" do throw s!"kind: expected \"wet-turbine\", got \"{c.kind}\""
  checkVector "data" #[c.inPressure, c.inTemperature, c.outTemperature, c.outDryness, c.flow,
    c.power, c.tolerance] 7
  let U : SteamBalance.WetTurbine := ⟨c.inPressure.toRat, c.inTemperature.toRat,
    c.outTemperature.toRat, c.outDryness.toRat, c.flow.toRat, c.power.toRat⟩
  let tol := c.tolerance.toRat
  let bi := (fourthRoot U.inPressure 60).2
  let (lo, hi, pc, w) := wetHints U.outTemperature
  let ki := LogBounds.choose U.inPressure
  let k1 := LogBounds.choose (pc - w)
  let k2 := LogBounds.choose (pc + w)
  if h : U.Check bi lo hi pc w tol then
    if hl : U.SecondLaw lo hi pc w ki k1 k2 40 then
      pure ⟨U, bi, lo, hi, pc, w, tol, h, ki, k1, k2, hl⟩
    else throw "second law: the entropy of the steam would fall (or is too close to call): \
      no turbine can give this outlet without exchanging heat"
  else
    unless decide (IF97.Steam.Check U.inPressure U.inTemperature bi) do
      throw "inlet: not steam of region 2 of IAPWS-IF97"
    unless decide (IF97.Wet.Box U.outTemperature U.outDryness lo hi pc w) do
      throw "outlet: wet steam needs 273.15 K to 623.15 K and a dryness from 0 to 1"
    unless decide (pc + w < U.inPressure ∧ 0 ≤ U.flow ∧ 0 ≤ tol) do
      throw "data: the pressure must fall, the flow and tolerance must not be negative"
    let e := IF97.Wet.center U.outTemperature U.outDryness pc
    throw s!"power: the steam gives about {(U.powerAt e).floor} kW, not within the tolerance \
      of {U.power}"

/-- Parse a JSON string and `verifyWetTurbine` it. -/
def verifyWetTurbineJson (s : String) : Except String VerifiedWetTurbine := do
  let j ← Json.parse s
  let c ← fromJson? (α := WetTurbineLit) j
  verifyWetTurbine c

end Englib.Cert
