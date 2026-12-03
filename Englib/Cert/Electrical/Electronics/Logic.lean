/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Electronics.Logic

/-!
# Logic certificates (JSON)

A `logic` certificate claims that two circuits of NAND gates give the same outputs for all inputs.

```json
{ "kind": "logic", "inputs": 2, "left": {"gates": [[0, 1]],
  "outputs": [2]},
  "right": {"gates": [[0, 1]], "outputs": [2]} }
```

## Main definitions

* `Cert.LogicLit`, `Cert.VerifiedLogic`, `Cert.verifyLogicJson`.

## Main statements

* `Cert.VerifiedLogic.same`: what is proved.

## Implementation notes

Values only; delays are not modelled. All inputs are tried, so their number is limited.

## Tags

certificate, JSON, logic, equivalence
-/

open Lean

namespace Englib.Cert

/-- A circuit (raw). Wires are numbered: first the inputs, then one per gate. -/
structure LogicCircuitLit where
  /-- The two wires each NAND gate reads. -/
  gates : Array (Array Nat)
  /-- Output wires. -/
  outputs : Array Nat
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure LogicLit where
  /-- Must be `"logic"`. -/
  kind : String
  /-- Number of inputs. -/
  inputs : Nat
  /-- First circuit. -/
  left : LogicCircuitLit
  /-- Second circuit. -/
  right : LogicCircuitLit
  deriving FromJson, ToJson, Repr

/-- A verified logic certificate. -/
structure VerifiedLogic where
  /-- The data. -/
  data : Logic.Pair
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The circuits give the same outputs for all inputs.** -/
theorem VerifiedLogic.same (V : VerifiedLogic) (x : Fin V.data.inputs → Bool) :
    V.data.left.eval x = V.data.right.eval x := Logic.Pair.same V.ok x

/-- Largest number of inputs tried: a limit of time, not of the model. -/
def maxLogicInputs : ℕ := 12

/-- Validate a raw `logic` certificate. -/
def verifyLogic (c : LogicLit) : Except String VerifiedLogic := do
  unless c.kind = "logic" do throw s!"kind: expected \"logic\", got \"{c.kind}\""
  if maxLogicInputs < c.inputs then throw s!"inputs: more than {maxLogicInputs}"
  let circuit (name : String) (l : LogicCircuitLit) : Except String Logic.Circuit := do
    if l.outputs.isEmpty then throw s!"{name}: no output"
    let gates ← l.gates.toList.mapM fun e => do
      unless e.size = 2 do throw s!"{name}: each gate must read two wires"
      pure (e.getD 0 0, e.getD 1 0)
    let r : Logic.Circuit := ⟨gates, l.outputs.toList⟩
    unless decide (r.Wired c.inputs) do throw s!"{name}: a wire does not exist yet"
    pure r
  let p : Logic.Pair := ⟨c.inputs, ← circuit "left" c.left, ← circuit "right" c.right⟩
  if h : p.Check then pure ⟨p, h⟩
  else throw "the circuits differ for some input"

/-- Parse a JSON string and `verifyLogic` it. -/
def verifyLogicJson (s : String) : Except String VerifiedLogic := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicLit) j
  verifyLogic c

end Englib.Cert
