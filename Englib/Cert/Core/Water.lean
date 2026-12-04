/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.Water

/-!
# Water and steam certificates (JSON)

A `water` certificate claims that a point is liquid water (region 1 of IAPWS-IF97) or steam
(region 2), and that the given enthalpy and volume agree with IAPWS-IF97 within a relative
tolerance.

```json
{ "kind": "water", "phase": "liquid", "pressure": {}, "temperature": {}, "enthalpy": {},
  "volume": {}, "tolerance": {} }
```

Units: MPa, K, kJ/kg, m³/kg. The tolerance is relative (`1/1000` is 0.1 %).

## Main definitions

* `Cert.WaterLit`, `Cert.VerifiedWater`, `Cert.verifyWaterJson`.
* `Cert.fourthRoot`: rational bounds of `p ^ (1/4)`, found by halving. They are only hints: the
  checks of `Core.Water` decide.

## Main statements

* `Cert.VerifiedWater.liquid`, `Cert.VerifiedWater.steam`: the point is in its region.
* `Cert.VerifiedWater.enthalpy_close`, `Cert.VerifiedWater.volume_close`: what is proved about
  the values.

## Implementation notes

Points too close to the saturation line to be separated with 60 halvings are refused: give a
point clearly inside its region.

## Tags

certificate, JSON, water, steam, IAPWS-IF97
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WaterLit where
  /-- Must be `"water"`. -/
  kind : String
  /-- `"liquid"` or `"steam"`. -/
  phase : String
  /-- Pressure, MPa. -/
  pressure : RatLit
  /-- Temperature, K. -/
  temperature : RatLit
  /-- Claimed specific enthalpy, kJ/kg. -/
  enthalpy : RatLit
  /-- Claimed specific volume, m³/kg. -/
  volume : RatLit
  /-- Relative tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- Enthalpy by IAPWS-IF97 for the given phase (region 1 or 2). -/
def waterEnthalpy (liquid : Bool) (p T : ℚ) : ℚ :=
  if liquid then IF97.rawEnthalpy1 p T else IF97.rawEnthalpy2 p T

/-- Volume by IAPWS-IF97 for the given phase (region 1 or 2). -/
def waterVolume (liquid : Bool) (p T : ℚ) : ℚ :=
  if liquid then IF97.rawVolume1 p T else IF97.rawVolume2 p T

/-- A verified water certificate. -/
structure VerifiedWater where
  /-- Liquid (`true`) or steam. -/
  liquid : Bool
  /-- Pressure, MPa. -/
  p : ℚ
  /-- Temperature, K. -/
  T : ℚ
  /-- Claimed enthalpy. -/
  h : ℚ
  /-- Claimed volume. -/
  v : ℚ
  /-- Relative tolerance. -/
  tol : ℚ
  /-- **Proof** that the point is in its region. -/
  region : (liquid = true → IF97.Liquid p T) ∧ (liquid = false → IF97.Steam p T)
  /-- **Proof** that the values agree. -/
  close : |h - waterEnthalpy liquid p T| ≤ tol * |waterEnthalpy liquid p T| ∧
    |v - waterVolume liquid p T| ≤ tol * |waterVolume liquid p T|

/-- **A liquid point is in region 1.** -/
theorem VerifiedWater.liquid_mem (V : VerifiedWater) (h : V.liquid = true) :
    IF97.Liquid V.p V.T :=
  V.region.1 h

/-- **A steam point is in region 2.** -/
theorem VerifiedWater.steam_mem (V : VerifiedWater) (h : V.liquid = false) :
    IF97.Steam V.p V.T :=
  V.region.2 h

/-- **The enthalpy agrees with IAPWS-IF97** within the relative tolerance. -/
theorem VerifiedWater.enthalpy_close (V : VerifiedWater) :
    |V.h - waterEnthalpy V.liquid V.p V.T| ≤ V.tol * |waterEnthalpy V.liquid V.p V.T| :=
  V.close.1

/-- **The volume agrees with IAPWS-IF97** within the relative tolerance. -/
theorem VerifiedWater.volume_close (V : VerifiedWater) :
    |V.v - waterVolume V.liquid V.p V.T| ≤ V.tol * |waterVolume V.liquid V.p V.T| :=
  V.close.2

/-- Bounds `(lo, hi)` of `p ^ (1/4)`, by `n` halvings (for `p ≥ 0`). -/
def fourthRoot (p : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, max 1 p)
  | n + 1 =>
    let (lo, hi) := fourthRoot p n
    let mid := (lo + hi) / 2
    if mid ^ 4 ≤ p then (mid, hi) else (lo, mid)

/-- Validate a raw `water` certificate. -/
def verifyWater (c : WaterLit) : Except String VerifiedWater := do
  unless c.kind = "water" do throw s!"kind: expected \"water\", got \"{c.kind}\""
  checkVector "data" #[c.pressure, c.temperature, c.enthalpy, c.volume, c.tolerance] 5
  let p := c.pressure.toRat
  let T := c.temperature.toRat
  let h := c.enthalpy.toRat
  let v := c.volume.toRat
  let tol := c.tolerance.toRat
  let (lo, hi) := fourthRoot p 60
  let liquid ← match c.phase with
    | "liquid" => pure true
    | "steam" => pure false
    | s => throw s!"phase: expected \"liquid\" or \"steam\", got \"{s}\""
  let H := waterEnthalpy liquid p T
  let W := waterVolume liquid p T
  let values : Except String (PLift (|h - H| ≤ tol * |H| ∧ |v - W| ≤ tol * |W|)) :=
    if hk : |h - H| ≤ tol * |H| ∧ |v - W| ≤ tol * |W| then pure ⟨hk⟩
    else if decide (|h - H| ≤ tol * |H|) then
      throw s!"volume: IAPWS-IF97 gives about {(W * 10 ^ 9).floor} × 10⁻⁹ m³/kg, not within \
        the tolerance"
    else throw s!"enthalpy: IAPWS-IF97 gives between {H.floor} and {H.ceil} kJ/kg, not within \
      the tolerance"
  if hl : liquid = true then
    if hc : IF97.Liquid.Check p T lo then
      let ⟨hk⟩ ← values
      pure ⟨liquid, p, T, h, v, tol, ⟨fun _ => hc.valid, fun h' => absurd h' (by simp [hl])⟩, hk⟩
    else throw "not liquid water of region 1 (273.15 to 623.15 K, up to 100 MPa, \
      above the saturation pressure)"
  else
    if hc : IF97.Steam.Check p T hi then
      let ⟨hk⟩ ← values
      pure ⟨liquid, p, T, h, v, tol, ⟨fun h' => absurd h' hl, fun _ => hc.valid⟩, hk⟩
    else throw "not steam of region 2 (273.15 to 1073.15 K, up to 100 MPa, below the \
      saturation pressure or the boundary B23)"

/-- Parse a JSON string and `verifyWater` it. -/
def verifyWaterJson (s : String) : Except String VerifiedWater := do
  let j ← Json.parse s
  let c ← fromJson? (α := WaterLit) j
  verifyWater c

end Englib.Cert
