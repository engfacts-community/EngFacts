/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Power.Storage

/-!
# Storage certificates (JSON)

A `storage` certificate claims that solar panels, a battery and bought energy meet a demand.

```json
{ "kind": "storage", "into": {}, "out": {}, "start": {}, "reserve": {}, "capacity": {},
  "maxCharge": {}, "maxDischarge": {}, "maxBought": {},
  "hours": [{"solar": {}, "demand": {}, "bought": {}, "charge": {}, "discharge": {}}] }
```

## Main definitions

* `Cert.StorageLit`, `Cert.VerifiedStorage`, `Cert.verifyStorageJson`.

## Main statements

* `Cert.VerifiedStorage.supplied`, `level_mem`: what is proved.

## Implementation notes

The battery ends at least as full as it started.

## Tags

certificate, JSON, solar power, battery
-/

open Lean

namespace Englib.Cert

/-- One step (raw). -/
structure HourLit where
  /-- Solar energy, at least. -/
  solar : RatLit
  /-- Demand, at most. -/
  demand : RatLit
  /-- Energy bought. -/
  bought : RatLit
  /-- Energy to the battery. -/
  charge : RatLit
  /-- Energy from the battery. -/
  discharge : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure StorageLit where
  /-- Must be `"storage"`. -/
  kind : String
  /-- Efficiency into the battery. -/
  into : RatLit
  /-- Efficiency out of the battery. -/
  out : RatLit
  /-- Energy at the start. -/
  start : RatLit
  /-- Lowest allowed energy. -/
  reserve : RatLit
  /-- Highest allowed energy. -/
  capacity : RatLit
  /-- Largest energy into the battery in a step. -/
  maxCharge : RatLit
  /-- Largest energy out of the battery in a step. -/
  maxDischarge : RatLit
  /-- Largest energy bought in a step. -/
  maxBought : RatLit
  /-- The schedule. -/
  hours : Array HourLit
  deriving FromJson, ToJson, Repr

/-- A verified storage certificate. -/
structure VerifiedStorage where
  /-- The plant and its schedule. -/
  plant : Storage.Plant
  /-- **Proof** of the check. -/
  ok : plant.Check

/-- **The demand is met at every step**, if the forecasts are cautious. -/
theorem VerifiedStorage.supplied (V : VerifiedStorage) {h : Storage.Hour}
    (hm : h ∈ V.plant.hours) {sun need : ℚ} (hs : h.solar ≤ sun) (hn : need ≤ h.demand) :
    need + h.charge ≤ sun + h.bought + h.discharge := Storage.Plant.supplied V.ok hm hs hn

/-- **Never below the reserve, never overfull.** -/
theorem VerifiedStorage.level_mem (V : VerifiedStorage) (m : ℕ) :
    V.plant.reserve ≤ V.plant.after m ∧ V.plant.after m ≤ V.plant.capacity :=
  Storage.Plant.level_mem V.ok m

/-- Validate a raw `storage` certificate. -/
def verifyStorage (c : StorageLit) : Except String VerifiedStorage := do
  unless c.kind = "storage" do throw s!"kind: expected \"storage\", got \"{c.kind}\""
  checkVector "data" #[c.into, c.out, c.start, c.reserve, c.capacity, c.maxCharge,
    c.maxDischarge, c.maxBought] 8
  if c.hours.isEmpty then throw "hours: none given"
  for x in c.hours, i in [0:c.hours.size] do
    checkVector s!"hours[{i}]" #[x.solar, x.demand, x.bought, x.charge, x.discharge] 5
  let hours := c.hours.toList.map fun x => (⟨x.solar.toRat, x.demand.toRat, x.bought.toRat,
    x.charge.toRat, x.discharge.toRat⟩ : Storage.Hour)
  let p : Storage.Plant := ⟨c.into.toRat, c.out.toRat, c.start.toRat, c.reserve.toRat,
    c.capacity.toRat, c.maxCharge.toRat, c.maxDischarge.toRat, c.maxBought.toRat, hours⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: an efficiency or the reserve has a wrong value"
    for x in hours, i in [0:hours.length] do
      if x.solar + x.bought + x.discharge < x.demand + x.charge then
        throw s!"hours[{i}]: the demand is not met"
      unless decide (p.StepOk x) do throw s!"hours[{i}]: a value is negative or above its limit"
    for m in [0:hours.length + 1] do
      if p.after m < p.reserve then throw s!"after {m} steps the battery is below its reserve"
      if p.capacity < p.after m then throw s!"after {m} steps the battery is overfull"
    throw "the battery ends less full than it started"

/-- Parse a JSON string and `verifyStorage` it. -/
def verifyStorageJson (s : String) : Except String VerifiedStorage := do
  let j ← Json.parse s
  let c ← fromJson? (α := StorageLit) j
  verifyStorage c

end Englib.Cert
