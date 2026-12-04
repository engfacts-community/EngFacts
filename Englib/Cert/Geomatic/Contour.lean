/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Geomatic.Contour

/-!
# Contour certificates (JSON)

A `contour` certificate claims the height of a point between two surveyed points, found by linear
interpolation.

```json
{ "kind": "contour", "z1": {}, "z2": {}, "fraction": {}, "height": {} }
```

Units: m. `fraction` is how far the point is along the line (0 at the first point, 1 at the second).

## Main definitions

* `Cert.ContourLit`, `Cert.VerifiedContour`, `Cert.verifyContourJson`.

## Main statements

* `Cert.VerifiedContour.between`: **the height lies between the two surveyed heights**.

## Tags

certificate, JSON, contours, interpolation
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ContourLit where
  /-- Must be `"contour"`. -/
  kind : String
  /-- Height of the first point (m). -/
  z1 : RatLit
  /-- Height of the second point (m). -/
  z2 : RatLit
  /-- Fraction of the way. -/
  fraction : RatLit
  /-- Height claimed (m). -/
  height : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `contour` certificate. -/
structure VerifiedContour where
  /-- Height of the first point (m). -/
  z₁ : ℚ
  /-- Height of the second point (m). -/
  z₂ : ℚ
  /-- Fraction of the way. -/
  t : ℚ
  /-- Height claimed (m). -/
  z : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ t ∧ t ≤ 1 ∧ Contour.height z₁ z₂ t = z

/-- **The height lies between the two surveyed heights.** -/
theorem VerifiedContour.between (V : VerifiedContour) :
    min V.z₁ V.z₂ ≤ V.z ∧ V.z ≤ max V.z₁ V.z₂ := by
  rw [← V.ok.2.2]
  exact Contour.between V.ok.1 V.ok.2.1

/-- Validate a raw `contour` certificate. -/
def verifyContour (c : ContourLit) : Except String VerifiedContour := do
  unless c.kind = "contour" do throw s!"kind: expected \"contour\", got \"{c.kind}\""
  checkVector "data" #[c.z1, c.z2, c.fraction, c.height] 4
  let z₁ := c.z1.toRat
  let z₂ := c.z2.toRat
  let t := c.fraction.toRat
  let z := c.height.toRat
  if h : 0 ≤ t ∧ t ≤ 1 ∧ Contour.height z₁ z₂ t = z then
    pure ⟨z₁, z₂, t, z, h⟩
  else
    unless decide (0 ≤ t ∧ t ≤ 1) do throw "fraction: must be between 0 and 1"
    throw s!"the height there is {showDec (Contour.height z₁ z₂ t) 3} m, not {showDec z 3} m"

/-- Parse a JSON string and `verifyContour` it. -/
def verifyContourJson (s : String) : Except String VerifiedContour := do
  let j ← Json.parse s
  let c ← fromJson? (α := ContourLit) j
  verifyContour c

end Englib.Cert
