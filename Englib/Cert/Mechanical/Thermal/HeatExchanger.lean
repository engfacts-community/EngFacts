/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Mechanical.Thermal.HeatExchanger

/-!
# Heat exchanger certificates (JSON)

A `heat-exchanger` certificate claims that at least `needed` heat passes between two streams.
**Outside the tests it is refused.** In consistent units:

```json
{ "kind": "heat-exchanger", "arrangement": "counter", "hotFlow": {}, "coldFlow": {},
  "conductance": {}, "hot": {}, "cold": {}, "needed": {},
  "tests": [[{"name": "hotFlow", "value": {}}]], "conditions": [] }
```

## Main definitions

* `Cert.HeatExchangerLit`, `Cert.VerifiedHeatExchanger`, `Cert.verifyHeatExchangerJson`.

## Main statements

* `Cert.VerifiedHeatExchanger.needed_le_heat`: enough heat passes.

## Implementation notes

Flows and inlet temperatures are always compared with the tests, with the values of the
calculation. Flows are heat capacity flows (mass flow times heat capacity).

## Tags

certificate, heat exchanger, range of validity, JSON
-/

open Lean

namespace Englib.Cert

open Thermal

/-- Raw (untrusted) heat exchanger certificate. -/
structure HeatExchangerLit where
  /-- Must be `"heat-exchanger"`. -/
  kind : String
  /-- `"parallel"` or `"counter"`. -/
  arrangement : String
  /-- Heat capacity flow of the hot stream. -/
  hotFlow : RatLit
  /-- Heat capacity flow of the cold stream. -/
  coldFlow : RatLit
  /-- Conductance of the wall, dirt included. -/
  conductance : RatLit
  /-- Inlet temperature of the hot stream. -/
  hot : RatLit
  /-- Inlet temperature of the cold stream. -/
  cold : RatLit
  /-- Heat needed. -/
  needed : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified heat exchanger certificate. -/
structure VerifiedHeatExchanger where
  /-- The heat exchanger. -/
  exchanger : Exchanger
  /-- The tests. -/
  tests : List Validity.Point
  /-- The conditions of use. -/
  use : Validity.Point
  /-- The heat needed. -/
  needed : ℚ
  /-- The range check uses the values of the calculation. -/
  computed : ("hotFlow", exchanger.hotFlow) ∈ use ∧ ("coldFlow", exchanger.coldFlow) ∈ use ∧
    ("hot", exchanger.hot) ∈ use ∧ ("cold", exchanger.cold) ∈ use
  /-- **Proof** of the check, range included. -/
  ok : exchanger.Check tests use needed

/-- **Enough heat**, for every conductance `G` at least the stated one. -/
theorem VerifiedHeatExchanger.needed_le_heat (V : VerifiedHeatExchanger) {G : ℝ}
    (hG : V.exchanger.conductance ≤ G) {h c : ℝ → ℝ}
    (e : Exchange V.exchanger.arrangement V.exchanger.hotFlow V.exchanger.coldFlow G h c)
    (hh : h 0 = V.exchanger.hot) (hc : c V.exchanger.arrangement.inlet = V.exchanger.cold) :
    V.needed ≤ V.exchanger.hotFlow * (h 0 - h 1) :=
  Exchanger.needed_le_heat V.ok hG e hh hc

/-- Validate a raw heat exchanger certificate. -/
def verifyHeatExchanger (c : HeatExchangerLit) : Except String VerifiedHeatExchanger := do
  unless c.kind = "heat-exchanger" do
    throw s!"kind: expected \"heat-exchanger\", got \"{c.kind}\""
  checkVector "data" #[c.hotFlow, c.coldFlow, c.conductance, c.hot, c.cold, c.needed] 6
  let arrangement ← match c.arrangement with
    | "parallel" => pure Arrangement.parallel
    | "counter" => pure Arrangement.counter
    | s => throw s!"arrangement: expected \"parallel\" or \"counter\", got \"{s}\""
  let x : Exchanger := ⟨arrangement, c.hotFlow.toRat, c.coldFlow.toRat, c.conductance.toRat,
    c.hot.toRat, c.cold.toRat⟩
  let needed := c.needed.toRat
  unless 0 < needed do throw "needed: must be positive"
  let tests ← parseTests c.tests
  let use ← parseConditions [("hotFlow", x.hotFlow), ("coldFlow", x.coldFlow), ("hot", x.hot),
    ("cold", x.cold)] c.conditions
  for y in use do
    unless decide (Validity.Between tests y.1 y.2) do
      throw s!"out of range: {y.1} = {y.2} is not between two tests"
  if hu : ("hotFlow", x.hotFlow) ∈ use ∧ ("coldFlow", x.coldFlow) ∈ use ∧ ("hot", x.hot) ∈ use ∧
      ("cold", x.cold) ∈ use then
    if hs : x.Sound then
      if hr : Validity.InHull tests use then
        if hn : x.Enough needed then
          pure ⟨x, tests, use, needed, hu, hr, hs, hn⟩
        else throw s!"not enough heat: {needed} is not guaranteed"
      else throw "out of range: a parameter of the tests is missing"
    else throw "data: flows and conductance must be positive, and hot above cold"
  else throw "conditions: internal error"

/-- Parse a JSON string and `verifyHeatExchanger` it. -/
def verifyHeatExchangerJson (s : String) : Except String VerifiedHeatExchanger := do
  let j ← Json.parse s
  let c ← fromJson? (α := HeatExchangerLit) j
  verifyHeatExchanger c

end Englib.Cert
