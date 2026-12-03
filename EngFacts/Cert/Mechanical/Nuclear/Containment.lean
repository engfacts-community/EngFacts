/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.Containment

/-!
# Containment certificates (JSON)

A `containment` certificate claims that the pressure stays within the design one after
a release of steam. **Outside the tests it is refused.** All in SI units (m³, Pa, K,
J/(kg K), kg):

```json
{ "kind": "containment", "volume": {}, "airPressure": {}, "airTemperature": {},
  "steamConstant": {}, "steam": {}, "temperature": {}, "design": {},
  "tests": [[{"name": "...", "value": {}}]], "conditions": [] }
```

## Main definitions

* `Cert.ContainmentLit`, `Cert.VerifiedContainment`, `Cert.verifyContainmentJson`.

## Main statements

* `Cert.VerifiedContainment.real_le_design`: the real pressure is within the design one,
  given the evidence that the model does not underestimate **in range**.

## Implementation notes

`volume` and `steam` are always in the range check, with the values of the calculation.
Other limits of the tests (such as the temperature) are checked if the tests record them.

## Tags

certificate, containment, range of validity, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) containment certificate. -/
structure ContainmentLit where
  /-- Must be `"containment"`. -/
  kind : String
  /-- Free volume. -/
  volume : RatLit
  /-- Initial air pressure, absolute. -/
  airPressure : RatLit
  /-- Initial temperature. -/
  airTemperature : RatLit
  /-- Gas constant of steam. -/
  steamConstant : RatLit
  /-- Largest mass of steam. -/
  steam : RatLit
  /-- Highest temperature. -/
  temperature : RatLit
  /-- Design pressure, absolute. -/
  design : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified containment certificate. -/
structure VerifiedContainment where
  /-- The containment. -/
  containment : Containment
  /-- Largest mass of steam. -/
  steam : ℚ
  /-- Highest temperature. -/
  temperature : ℚ
  /-- Design pressure. -/
  design : ℚ
  /-- The tests. -/
  tests : List Validity.Point
  /-- The conditions of use. -/
  use : Validity.Point
  /-- The range check uses the values of the calculation. -/
  computed : ("volume", containment.volume) ∈ use ∧ ("steam", steam) ∈ use
  /-- **Proof** of the check, range included. -/
  ok : containment.Check tests use steam temperature design

/-- **Within the design pressure**, for any smaller release and temperature. -/
theorem VerifiedContainment.real_le_design (V : VerifiedContainment) {m T real : ℚ}
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hmM : m ≤ V.steam) (hTT : T ≤ V.temperature)
    (hreal : Validity.InHull V.tests V.use → real ≤ V.containment.pressure m T) :
    real ≤ V.design :=
  Containment.real_le_design V.ok hm hT hmM hTT hreal

/-- Validate a raw containment certificate. -/
def verifyContainment (c : ContainmentLit) : Except String VerifiedContainment := do
  unless c.kind = "containment" do
    throw s!"kind: expected \"containment\", got \"{c.kind}\""
  checkVector "data" #[c.volume, c.airPressure, c.airTemperature, c.steamConstant, c.steam,
    c.temperature, c.design] 7
  let k : Containment :=
    ⟨c.volume.toRat, c.airPressure.toRat, c.airTemperature.toRat, c.steamConstant.toRat⟩
  let m := c.steam.toRat
  let T := c.temperature.toRat
  let design := c.design.toRat
  if m < 0 then throw "steam: negative mass"
  if T < k.airTemp then throw "temperature: below the initial one"
  let tests ← parseTests c.tests
  let use ← parseConditions [("volume", k.volume), ("steam", m)] c.conditions
  for x in use do
    unless decide (Validity.Between tests x.1 x.2) do
      throw s!"out of range: {x.1} = {x.2} is not between two tests"
  if hu : ("volume", k.volume) ∈ use ∧ ("steam", m) ∈ use then
    if hs : k.Sound then
      if hr : Validity.InHull tests use then
        if hp : k.pressure m T ≤ design then
          pure ⟨k, m, T, design, tests, use, hu, hr, hs, hp⟩
        else throw s!"the pressure may reach {k.pressure m T}, above the design one {design}"
      else throw "out of range: a parameter of the tests is missing"
    else throw "data: volume and air temperature must be positive, the rest not negative"
  else throw "conditions: internal error"

/-- Parse a JSON string and `verifyContainment` it. -/
def verifyContainmentJson (s : String) : Except String VerifiedContainment := do
  let j ← Json.parse s
  let c ← fromJson? (α := ContainmentLit) j
  verifyContainment c

end EngFacts.Cert
