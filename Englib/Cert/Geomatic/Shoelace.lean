/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Geomatic.Shoelace

/-!
# Parcel area certificates (JSON)

A `parcel-area` certificate claims the exact area of a parcel of land from the coordinates of its
corners (shoelace formula).

```json
{ "kind": "parcel-area", "x": [], "y": [], "area": {} }
```

Units: m and m². The corners are given in order around the parcel, on a flat map grid. The area on
the ground differs by the scale factor of the map projection.

## Main definitions

* `Cert.ParcelLit`, `Cert.VerifiedParcel`, `Cert.verifyParcelJson`.

## Main statements

* `Cert.VerifiedParcel.area_eq`: **the area is exactly half the shoelace sum**, wherever the
  origin of the grid is.

## Tags

certificate, JSON, land survey, parcel, area, shoelace
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ParcelLit where
  /-- Must be `"parcel-area"`. -/
  kind : String
  /-- Easting of each corner (m). -/
  x : Array RatLit
  /-- Northing of each corner (m). -/
  y : Array RatLit
  /-- Area claimed (m²). -/
  area : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified parcel certificate. -/
structure VerifiedParcel where
  /-- Number of corners. -/
  n : ℕ
  /-- Eastings. -/
  x : Fin n → ℚ
  /-- Northings. -/
  y : Fin n → ℚ
  /-- Area. -/
  A : ℚ
  /-- **Proof** of the check. -/
  ok : 3 ≤ n ∧ |Shoelace.twiceArea x y| / 2 = A

/-- **The area is exactly half the shoelace sum**, wherever the origin of the grid is. -/
theorem VerifiedParcel.area_eq (V : VerifiedParcel) (a b : ℚ) :
    |Shoelace.twiceArea (fun i => V.x i + a) (fun i => V.y i + b)| / 2 = V.A := by
  rw [Shoelace.twiceArea_translate]
  exact V.ok.2

/-- Validate a raw `parcel-area` certificate. -/
def verifyParcel (c : ParcelLit) : Except String VerifiedParcel := do
  unless c.kind = "parcel-area" do throw s!"kind: expected \"parcel-area\", got \"{c.kind}\""
  let n := c.x.size
  checkVector "x" c.x n
  checkVector "y" c.y n
  checkVector "area" #[c.area] 1
  let x : Fin n → ℚ := fun i => vecEntry c.x i
  let y : Fin n → ℚ := fun i => vecEntry c.y i
  let A := c.area.toRat
  if h : 3 ≤ n ∧ |Shoelace.twiceArea x y| / 2 = A then pure ⟨n, x, y, A, h⟩
  else
    unless 3 ≤ n do throw "x, y: a parcel needs at least three corners"
    throw s!"the area is {|Shoelace.twiceArea x y| / 2} m² (about \
      {showDec (|Shoelace.twiceArea x y| / 2) 2}), not {A}"

/-- Parse a JSON string and `verifyParcel` it. -/
def verifyParcelJson (s : String) : Except String VerifiedParcel := do
  let j ← Json.parse s
  let c ← fromJson? (α := ParcelLit) j
  verifyParcel c

end Englib.Cert
