/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Geotech.Footing

/-!
# Footing certificates (JSON)

A `footing` certificate claims that a rectangular footing respects limits of pressure and
settlement.

```json
{ "kind": "footing", "width": {}, "length": {}, "load": {}, "moment": {}, "pressure": {},
  "layers": [{"thickness": {}, "stiffness": {}}], "settlement": {} }
```

## Main definitions

* `Cert.FootingLit`, `Cert.VerifiedFooting`, `Cert.verifyFootingJson`.

## Main statements

* `Cert.VerifiedFooting.pressure_mem`, `settlement_le`: what is proved.

## Implementation notes

Every layer is assumed to get at most the largest pressure of the footing.

## Tags

certificate, JSON, footing, soil
-/

open Lean Finset

namespace Englib.Cert

/-- A layer of soil (raw). -/
structure LayerLit where
  /-- Thickness. -/
  thickness : RatLit
  /-- Lower bound of the stiffness. -/
  stiffness : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure FootingLit where
  /-- Must be `"footing"`. -/
  kind : String
  /-- Width, in the direction of the moment. -/
  width : RatLit
  /-- Length. -/
  length : RatLit
  /-- Largest load. -/
  load : RatLit
  /-- Largest moment. -/
  moment : RatLit
  /-- Allowed pressure. -/
  pressure : RatLit
  /-- Layers of soil. -/
  layers : Array LayerLit
  /-- Allowed settlement. -/
  settlement : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified footing certificate. -/
structure VerifiedFooting where
  /-- Number of layers. -/
  n : ℕ
  /-- The footing. -/
  footing : Geotech.Footing n
  /-- **Proof** of the check. -/
  ok : footing.Check

/-- **The pressure is within the limit everywhere, and never negative.** -/
theorem VerifiedFooting.pressure_mem (V : VerifiedFooting) {y : ℚ}
    (hy : |y| ≤ V.footing.width / 2) :
    0 ≤ Geotech.linearPressure V.footing.load V.footing.moment V.footing.area V.footing.width y ∧
      Geotech.linearPressure V.footing.load V.footing.moment V.footing.area V.footing.width y ≤
        V.footing.pressure := Geotech.Footing.pressure_mem V.ok hy

/-- **The settlement is within the limit**, if evidence bounds the stress and the stiffness of
every layer. -/
theorem VerifiedFooting.settlement_le (V : VerifiedFooting) {q E : Fin V.n → ℚ}
    (hq0 : ∀ i, 0 ≤ q i) (hq : ∀ i, q i ≤ V.footing.top) (hE : ∀ i, V.footing.stiffness i ≤ E i) :
    ∑ i, V.footing.thickness i * q i / E i ≤ V.footing.settlement :=
  Geotech.Footing.settlement_le V.ok hq0 hq hE

/-- Validate a raw `footing` certificate. -/
def verifyFooting (c : FootingLit) : Except String VerifiedFooting := do
  unless c.kind = "footing" do throw s!"kind: expected \"footing\", got \"{c.kind}\""
  checkVector "data" #[c.width, c.length, c.load, c.moment, c.pressure, c.settlement] 6
  if c.layers.isEmpty then throw "layers: none given"
  for x in c.layers, i in [0:c.layers.size] do
    checkVector s!"layers[{i}]" #[x.thickness, x.stiffness] 2
  let n := c.layers.size
  let f : Geotech.Footing n := ⟨c.width.toRat, c.length.toRat, c.load.toRat, c.moment.toRat,
    c.pressure.toRat, fun i => c.layers[i].thickness.toRat, fun i => c.layers[i].stiffness.toRat,
    c.settlement.toRat⟩
  if h : f.Check then pure ⟨n, f, h⟩
  else
    unless decide f.Sound do throw "data: a value has the wrong sign"
    if f.load * f.width < 6 * f.moment then
      throw "the load is outside the middle third: a side of the footing lifts"
    if f.pressure < f.top then throw s!"the pressure {f.top} is above the allowed one {f.pressure}"
    throw (s!"the settlement {∑ i, f.thickness i * f.top / f.stiffness i} is above the allowed " ++
      s!"one {f.settlement}")

/-- Parse a JSON string and `verifyFooting` it. -/
def verifyFootingJson (s : String) : Except String VerifiedFooting := do
  let j ← Json.parse s
  let c ← fromJson? (α := FootingLit) j
  verifyFooting c

end Englib.Cert
