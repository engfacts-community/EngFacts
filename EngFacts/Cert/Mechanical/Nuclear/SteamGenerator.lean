/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.SteamGenerator

/-!
# Steam generator certificates (JSON)

A `steam-generator` certificate claims that a steam generator transfers at least the
heat `needed`. **Outside the tests it is refused.**

```json
{ "kind": "steam-generator", "flow": {}, "conductance": {}, "hot": {},
  "saturation": {}, "needed": {}, "tests": [[{"name": "...", "value": {}}]],
  "conditions": [] }
```

## Main definitions

* `Cert.SteamGeneratorLit`, `Cert.VerifiedSteamGenerator`, `Cert.verifySteamGeneratorJson`.

## Main statements

* `Cert.VerifiedSteamGenerator.le_heat`: the heat of the model is at least `needed`.

## Implementation notes

`flow`, `conductance`, `hot` and `saturation` are always in the range check, with the
values of the calculation: every test must be recorded with them.

## Tags

certificate, steam generator, range of validity, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) steam generator certificate. -/
structure SteamGeneratorLit where
  /-- Must be `"steam-generator"`. -/
  kind : String
  /-- Heat capacity flow of the hot water. -/
  flow : RatLit
  /-- Conductance. -/
  conductance : RatLit
  /-- Inlet temperature. -/
  hot : RatLit
  /-- Boiling temperature. -/
  saturation : RatLit
  /-- Heat needed. -/
  needed : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified steam generator certificate. -/
structure VerifiedSteamGenerator where
  /-- The steam generator. -/
  generator : SteamGenerator
  /-- The tests. -/
  tests : List Validity.Point
  /-- The conditions of use. -/
  use : Validity.Point
  /-- The heat needed. -/
  needed : ℚ
  /-- The range check uses the values of the calculation. -/
  computed : ("flow", generator.flow) ∈ use ∧ ("conductance", generator.cond) ∈ use ∧
    ("hot", generator.hot) ∈ use ∧ ("saturation", generator.sat) ∈ use
  /-- **Proof** of the check, range included. -/
  ok : generator.Check tests use needed

/-- Enough heat. -/
theorem VerifiedSteamGenerator.le_heat (V : VerifiedSteamGenerator) :
    (V.needed : ℝ) ≤ V.generator.heat :=
  SteamGenerator.le_heat_of_check V.ok

/-- Validate a raw steam generator certificate. -/
def verifySteamGenerator (c : SteamGeneratorLit) : Except String VerifiedSteamGenerator := do
  unless c.kind = "steam-generator" do
    throw s!"kind: expected \"steam-generator\", got \"{c.kind}\""
  checkVector "data" #[c.flow, c.conductance, c.hot, c.saturation, c.needed] 5
  let g : SteamGenerator := ⟨c.flow.toRat, c.conductance.toRat, c.hot.toRat, c.saturation.toRat⟩
  let needed := c.needed.toRat
  unless 0 < needed do throw "needed: must be positive"
  let tests ← parseTests c.tests
  let use ← parseConditions [("flow", g.flow), ("conductance", g.cond), ("hot", g.hot),
    ("saturation", g.sat)] c.conditions
  for x in use do
    unless decide (Validity.Between tests x.1 x.2) do
      throw s!"out of range: {x.1} = {x.2} is not between two tests"
  if hu : ("flow", g.flow) ∈ use ∧ ("conductance", g.cond) ∈ use ∧ ("hot", g.hot) ∈ use ∧
      ("saturation", g.sat) ∈ use then
    if hs : g.Sound then
      if hr : Validity.InHull tests use then
        if hn : needed ≤ g.guaranteed then
          pure ⟨g, tests, use, needed, hu, hr, hs, hn⟩
        else throw s!"only {g.guaranteed} of heat is guaranteed, {needed} is needed"
      else throw "out of range: a parameter of the tests is missing"
    else throw "data: flow and conductance must be positive, and hot above saturation"
  else throw "conditions: internal error"

/-- Parse a JSON string and `verifySteamGenerator` it. -/
def verifySteamGeneratorJson (s : String) : Except String VerifiedSteamGenerator := do
  let j ← Json.parse s
  let c ← fromJson? (α := SteamGeneratorLit) j
  verifySteamGenerator c

end EngFacts.Cert
