/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Building.HeatLoss

/-!
# Heat loss certificates (JSON)

A `heat-loss` certificate claims that the heating of a building is strong enough and that its
inside surfaces are warm enough.

```json
{ "kind": "heat-loss", "room": {}, "cold": {}, "extra": {}, "heating": {}, "dew": {},
  "walls": [{"area": {}, "inside": {}, "outside": {},
    "layers": [{"thickness": {}, "conductivity": {}}]}] }
```

## Main definitions

* `Cert.HeatLossLit`, `Cert.VerifiedHeatLoss`, `Cert.verifyHeatLossJson`.

## Main statements

* `Cert.VerifiedHeatLoss.loss_le`, `dew_le`: what is proved.

## Implementation notes

A window is a wall with one layer.

## Tags

certificate, JSON, building, insulation
-/

open Lean

namespace Englib.Cert

/-- A layer of a wall (raw). -/
structure WallLayerLit where
  /-- Thickness. -/
  thickness : RatLit
  /-- Upper bound of the conductivity. -/
  conductivity : RatLit
  deriving FromJson, ToJson, Repr

/-- A wall (raw). -/
structure WallLit where
  /-- Area. -/
  area : RatLit
  /-- Resistance of the air at the inside surface. -/
  inside : RatLit
  /-- Resistance of the air at the outside surface. -/
  outside : RatLit
  /-- Layers. -/
  layers : Array WallLayerLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure HeatLossLit where
  /-- Must be `"heat-loss"`. -/
  kind : String
  /-- Room temperature. -/
  room : RatLit
  /-- Coldest outside temperature. -/
  cold : RatLit
  /-- Loss per degree through joints and by air changes. -/
  extra : RatLit
  /-- Power of the heating. -/
  heating : RatLit
  /-- Lowest allowed surface temperature. -/
  dew : RatLit
  /-- Walls, roof, floor, windows. -/
  walls : Array WallLit
  deriving FromJson, ToJson, Repr

/-- A verified heat loss certificate. -/
structure VerifiedHeatLoss where
  /-- The building. -/
  house : Building.House
  /-- **Proof** of the check. -/
  ok : house.Check

/-- **The heating is enough**, whenever it is no colder outside than `cold`. -/
theorem VerifiedHeatLoss.loss_le (V : VerifiedHeatLoss) {t : ℚ} (ht : V.house.cold ≤ t) :
    V.house.total t ≤ V.house.heating := Building.House.loss_le V.ok ht

/-- **Every inside surface is warm enough.** -/
theorem VerifiedHeatLoss.dew_le (V : VerifiedHeatLoss) {t : ℚ} (ht : V.house.cold ≤ t)
    {w : Building.Wall} (hm : w ∈ V.house.walls) :
    V.house.dew ≤ Building.surface V.house.room t w.resistance w.inside :=
  Building.House.dew_le V.ok ht hm

/-- Validate a raw `heat-loss` certificate. -/
def verifyHeatLoss (c : HeatLossLit) : Except String VerifiedHeatLoss := do
  unless c.kind = "heat-loss" do throw s!"kind: expected \"heat-loss\", got \"{c.kind}\""
  checkVector "data" #[c.room, c.cold, c.extra, c.heating, c.dew] 5
  if c.walls.isEmpty then throw "walls: none given"
  for x in c.walls, i in [0:c.walls.size] do
    checkVector s!"walls[{i}]" #[x.area, x.inside, x.outside] 3
    for l in x.layers do checkVector s!"walls[{i}].layers" #[l.thickness, l.conductivity] 2
  let walls := c.walls.toList.map fun x => (⟨x.area.toRat, x.inside.toRat, x.outside.toRat,
    x.layers.toList.map fun l => (l.thickness.toRat, l.conductivity.toRat)⟩ : Building.Wall)
  let p : Building.House := ⟨c.room.toRat, c.cold.toRat, walls, c.extra.toRat, c.heating.toRat,
    c.dew.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (p.cold ≤ p.room ∧ 0 ≤ p.extra ∧ ∀ w ∈ p.walls, w.Sound) do
      throw "data: a value has the wrong sign, or it is warmer outside than in the room"
    if p.heating < p.total p.cold then
      throw s!"the loss {p.total p.cold} is above the heating {p.heating}"
    throw s!"an inside surface is colder than {p.dew}"

/-- Parse a JSON string and `verifyHeatLoss` it. -/
def verifyHeatLossJson (s : String) : Except String VerifiedHeatLoss := do
  let j ← Json.parse s
  let c ← fromJson? (α := HeatLossLit) j
  verifyHeatLoss c

end Englib.Cert
