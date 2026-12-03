/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.FluidThermal.Fluid.Pump

/-!
# Pump certificates (JSON)

A `pump` certificate claims that the flow of a pump joined to its pipes lies between `lo` and
`hi`, that the water does not boil at the suction, and that the motor is strong enough.
**Outside the tests it is refused.** In consistent units:

```json
{ "kind": "pump", "shutoff": {}, "fall": {}, "curveError": {}, "static": {}, "loss": {},
  "pipeError": {}, "suction": {}, "suctionLoss": {}, "required": {}, "margin": {},
  "weight": {}, "efficiency": {}, "motor": {}, "lo": {}, "hi": {},
  "tests": [[{"name": "flow", "value": {}}]], "conditions": [] }
```

## Main definitions

* `Cert.PumpLit`, `Cert.VerifiedPump`, `Cert.verifyPumpJson`.

## Main statements

* `Cert.VerifiedPump.flow_mem`: the flow is in the bracket, given the evidence.
* `Cert.VerifiedPump.power_le`: the motor is strong enough.

## Implementation notes

Both ends of the bracket are compared with the parameter `flow` of the tests.

## Tags

certificate, pump, range of validity, JSON
-/

open Lean

namespace Englib.Cert

open Fluid

/-- Raw (untrusted) pump certificate. -/
structure PumpLit where
  /-- Must be `"pump"`. -/
  kind : String
  /-- Head without flow. -/
  shutoff : RatLit
  /-- Fall of the head with the squared flow. -/
  fall : RatLit
  /-- Largest error of the pump curve. -/
  curveError : RatLit
  /-- Height to overcome. -/
  static : RatLit
  /-- Resistance of the pipes. -/
  loss : RatLit
  /-- Largest error of the head asked by the pipes. -/
  pipeError : RatLit
  /-- Suction head above boiling, without flow. -/
  suction : RatLit
  /-- Resistance of the suction pipe. -/
  suctionLoss : RatLit
  /-- Largest suction head required in the bracket. -/
  required : RatLit
  /-- Margin on the suction head. -/
  margin : RatLit
  /-- Weight of the fluid per unit volume. -/
  weight : RatLit
  /-- Smallest efficiency in the bracket. -/
  efficiency : RatLit
  /-- Power of the motor. -/
  motor : RatLit
  /-- Start of the bracket of the flow. -/
  lo : RatLit
  /-- End of the bracket. -/
  hi : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified pump certificate. -/
structure VerifiedPump where
  /-- The pump. -/
  pump : Pump
  /-- The tests. -/
  tests : List Validity.Point
  /-- Conditions of use other than the flow. -/
  others : Validity.Point
  /-- **Proof** of the check, range included. -/
  ok : pump.Check tests others

/-- **The flow lies in the bracket**, given the evidence about the real curves. -/
theorem VerifiedPump.flow_mem (V : VerifiedPump) {h s : ℝ → ℝ} (e : V.pump.Evidence h s) {q : ℝ}
    (hq : 0 ≤ q) (ho : h q = s q) : V.pump.lo ≤ q ∧ q ≤ V.pump.hi :=
  Pump.flow_mem V.ok e hq ho

/-- The motor is strong enough, given the evidence about the real curves. -/
theorem VerifiedPump.power_le (V : VerifiedPump) {h s : ℝ → ℝ} (e : V.pump.Evidence h s)
    {q η : ℝ} (hq : 0 ≤ q) (ho : h q = s q) (hη : V.pump.efficiency ≤ η) (hH : 0 ≤ h q) :
    V.pump.weight * q * h q / η ≤ V.pump.motor :=
  Pump.power_le V.ok e (V.flow_mem e hq ho).1 (V.flow_mem e hq ho).2 hη hH

/-- Validate a raw pump certificate. -/
def verifyPump (c : PumpLit) : Except String VerifiedPump := do
  unless c.kind = "pump" do throw s!"kind: expected \"pump\", got \"{c.kind}\""
  checkVector "data" #[c.shutoff, c.fall, c.curveError, c.static, c.loss, c.pipeError, c.suction,
    c.suctionLoss, c.required, c.margin, c.weight, c.efficiency, c.motor, c.lo, c.hi] 15
  let p : Pump :=
    { shutoff := c.shutoff.toRat, fall := c.fall.toRat, curveError := c.curveError.toRat
      static := c.static.toRat, loss := c.loss.toRat, pipeError := c.pipeError.toRat
      suction := c.suction.toRat, suctionLoss := c.suctionLoss.toRat
      required := c.required.toRat, margin := c.margin.toRat, weight := c.weight.toRat
      efficiency := c.efficiency.toRat, motor := c.motor.toRat, lo := c.lo.toRat, hi := c.hi.toRat }
  let tests ← parseTests c.tests
  let others := (← parseConditions [("flow", p.lo)] c.conditions).drop 1
  for x in ("flow", p.lo) :: ("flow", p.hi) :: others do
    unless decide (Validity.Between tests x.1 x.2) do
      throw s!"out of range: {x.1} = {x.2} is not between two tests"
  if hr : Validity.InHull tests (("flow", p.lo) :: others) ∧
      Validity.InHull tests (("flow", p.hi) :: others) then
    if hs : p.Sound then
      if hb : p.Bracket then
        if hn : p.Suction then
          if hm : p.Motor then
            pure ⟨p, tests, others, hr, hs, hb, hn, hm⟩
          else throw "motor: not strong enough in the bracket"
        else throw "suction: not enough suction head, the fluid may boil"
      else throw "bracket: the flow may lie outside it"
    else throw ("data: a value has the wrong sign, the efficiency is not between 0 and 1, or " ++
      "lo is above hi")
  else throw "out of range: a parameter of the tests is missing"

/-- Parse a JSON string and `verifyPump` it. -/
def verifyPumpJson (s : String) : Except String VerifiedPump := do
  let j ← Json.parse s
  let c ← fromJson? (α := PumpLit) j
  verifyPump c

end Englib.Cert
