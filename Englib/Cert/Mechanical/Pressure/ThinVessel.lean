/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Mechanical.Pressure.ThinVessel

/-!
# Pressure vessel certificates (JSON)

A `vessel` certificate claims that the wall of a thin cylinder (a tank or a pipe) under inner
pressure is thick enough: both wall stresses stay below an allowable stress.

```json
{ "kind": "vessel", "pressure": {}, "radius": {}, "thickness": {}, "ratio": {},
  "allowable": {} }
```

Units: any consistent set, for example MPa, mm, mm and MPa. The thin-wall formulas hold only when
the radius is at least `ratio` thicknesses; the checker refuses thicker walls. The allowable
stress, with its safety factor, is the user's choice (it comes from the design code they follow).
Ends, nozzles, welds, corrosion and buckling under outer pressure are not checked.

## Main definitions

* `Cert.VesselLit`, `Cert.VerifiedVessel`, `Cert.verifyVesselJson`.

## Main statements

* `Cert.VerifiedVessel.stresses_le`: **the hoop and the axial stress are at most the allowable
  one**.

## Tags

certificate, JSON, pressure vessel, pipe, hoop stress
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VesselLit where
  /-- Must be `"vessel"`. -/
  kind : String
  /-- Inner pressure. -/
  pressure : RatLit
  /-- Mean radius. -/
  radius : RatLit
  /-- Wall thickness. -/
  thickness : RatLit
  /-- The radius must be at least `ratio` thicknesses (range of the thin-wall theory). -/
  ratio : RatLit
  /-- Allowable stress. -/
  allowable : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified vessel certificate. -/
structure VerifiedVessel where
  /-- The vessel. -/
  v : Pressure.Vessel
  /-- Range of the theory. -/
  ratio : ℚ
  /-- Allowable stress. -/
  allow : ℚ
  /-- **Proof** of the check. -/
  ok : v.Check ratio allow

/-- **The hoop and the axial stress are at most the allowable one.** -/
theorem VerifiedVessel.stresses_le (V : VerifiedVessel) :
    V.v.hoop ≤ V.allow ∧ V.v.axial ≤ V.allow :=
  V.v.stresses_le V.ok

/-- Validate a raw `vessel` certificate. -/
def verifyVessel (c : VesselLit) : Except String VerifiedVessel := do
  unless c.kind = "vessel" do throw s!"kind: expected \"vessel\", got \"{c.kind}\""
  checkVector "data" #[c.pressure, c.radius, c.thickness, c.ratio, c.allowable] 5
  let v : Pressure.Vessel := ⟨c.pressure.toRat, c.radius.toRat, c.thickness.toRat⟩
  let ratio := c.ratio.toRat
  let allow := c.allowable.toRat
  if h : v.Check ratio allow then pure ⟨v, ratio, allow, h⟩
  else
    unless decide (0 < v.t) do throw "thickness: must be positive"
    unless decide (ratio * v.t ≤ v.r) do
      throw s!"the radius is {showDec (v.r / v.t) 1} thicknesses, fewer than {showDec ratio 1}: \
        the wall is too thick for the thin-wall formulas"
    unless decide (0 ≤ v.p ∧ 0 ≤ v.r) do throw "pressure, radius: must not be negative"
    throw s!"the hoop stress is {showDec v.hoop 2}, above the allowable {showDec allow 2}; the \
      thickness must be at least {showDecUp (v.p * v.r / allow) 2}"

/-- Parse a JSON string and `verifyVessel` it. -/
def verifyVesselJson (s : String) : Except String VerifiedVessel := do
  let j ← Json.parse s
  let c ← fromJson? (α := VesselLit) j
  verifyVessel c

end Englib.Cert
