/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Geotech.EarthPressure

/-!
# Retaining wall certificates (JSON)

A `retaining-wall` certificate claims that a gravity retaining wall, for one metre of length, does
not slide and does not tip over, with a safety factor, under the thrust of dry soil behind it.

```json
{ "kind": "retaining-wall", "k": {}, "soil": {}, "height": {}, "weight": {}, "arm": {},
  "friction": {}, "factor": {} }
```

Units: no unit, kN/m³, m, kN, m, no unit, no unit. `k` is the largest earth pressure coefficient,
`arm` the distance from the toe to the line of the weight of the wall. Bearing capacity, water
behind the wall, surcharges and earthquakes are not checked.

## Main definitions

* `Cert.RetainingWallLit`, `Cert.VerifiedRetainingWall`, `Cert.verifyRetainingWallJson`.

## Main statements

* `Cert.VerifiedRetainingWall.stable`: **the wall neither slides nor tips over**, for any earth
  pressure coefficient up to `k`.

## Tags

certificate, JSON, retaining wall, sliding, overturning
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RetainingWallLit where
  /-- Must be `"retaining-wall"`. -/
  kind : String
  /-- Largest earth pressure coefficient. -/
  k : RatLit
  /-- Weight of the soil per unit volume (kN/m³). -/
  soil : RatLit
  /-- Height of the soil retained (m). -/
  height : RatLit
  /-- Weight of the wall per metre (kN). -/
  weight : RatLit
  /-- Distance from the toe to the line of the weight (m). -/
  arm : RatLit
  /-- Friction coefficient under the base. -/
  friction : RatLit
  /-- Safety factor asked, at least 1. -/
  factor : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified retaining wall certificate. -/
structure VerifiedRetainingWall where
  /-- The wall. -/
  w : Geotech.Wall
  /-- **Proof** of the check. -/
  ok : w.Check

/-- **The wall neither slides nor tips over**, for any earth pressure coefficient up to `k`. -/
theorem VerifiedRetainingWall.stable (V : VerifiedRetainingWall) {k : ℚ} (hk0 : 0 ≤ k)
    (hk : k ≤ V.w.k) :
    k * V.w.soil * V.w.height ^ 2 / 2 ≤ V.w.friction * V.w.weight ∧
      k * V.w.soil * V.w.height ^ 2 / 2 * (V.w.height / 3) ≤ V.w.weight * V.w.arm :=
  ⟨Geotech.Wall.no_sliding V.ok hk0 hk, Geotech.Wall.no_overturning V.ok hk0 hk⟩

/-- Validate a raw `retaining-wall` certificate. -/
def verifyRetainingWall (c : RetainingWallLit) : Except String VerifiedRetainingWall := do
  unless c.kind = "retaining-wall" do
    throw s!"kind: expected \"retaining-wall\", got \"{c.kind}\""
  checkVector "data" #[c.k, c.soil, c.height, c.weight, c.arm, c.friction, c.factor] 7
  let w : Geotech.Wall := ⟨c.k.toRat, c.soil.toRat, c.height.toRat, c.weight.toRat, c.arm.toRat,
    c.friction.toRat, c.factor.toRat⟩
  if h : w.Check then pure ⟨w, h⟩
  else
    unless decide (0 ≤ w.soil ∧ 0 ≤ w.height) do throw "soil, height: must not be negative"
    unless decide (1 ≤ w.factor) do throw "factor: must be at least 1"
    let push := w.factor * w.thrust
    let hold := w.friction * w.weight
    unless decide (push ≤ hold) do
      throw s!"sliding: the soil pushes {showDec push 1} kN (with the factor), the base holds \
        only {showDec hold 1} kN"
    throw s!"tipping over: the soil turns the wall with {showDec (push * (w.height / 3)) 1} kN m \
      (with the factor), its weight holds only {showDec (w.weight * w.arm) 1} kN m"

/-- Parse a JSON string and `verifyRetainingWall` it. -/
def verifyRetainingWallJson (s : String) : Except String VerifiedRetainingWall := do
  let j ← Json.parse s
  let c ← fromJson? (α := RetainingWallLit) j
  verifyRetainingWall c

end Englib.Cert
