/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Seismic.Storeys

/-!
# Storey certificates (JSON)

A `storeys` certificate claims that a building pushed sideways is strong and stiff enough.

```json
{ "kind": "storeys", "force": {}, "stiffness": {}, "strength": {}, "drift": {} }
```

## Main definitions

* `Cert.StoreysLit`, `Cert.VerifiedStoreys`, `Cert.verifyStoreysJson`.

## Main statements

* `Cert.VerifiedStoreys.storey`: what is proved.

## Implementation notes

The side forces are given: **no seismic standard is checked**.

## Tags

certificate, JSON, storey, drift
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StoreysLit where
  /-- Must be `"storeys"`. -/
  kind : String
  /-- Side force on each floor, lowest first. -/
  force : Array RatLit
  /-- Side stiffness of each storey. -/
  stiffness : Array RatLit
  /-- Side strength of each storey. -/
  strength : Array RatLit
  /-- Largest allowed drift of each storey. -/
  drift : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified storeys certificate. -/
structure VerifiedStoreys where
  /-- The data. -/
  data : Seismic.Building
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **No storey is overloaded nor drifts too much.** -/
theorem VerifiedStoreys.storey (V : VerifiedStoreys) {f d : ℕ → ℝ}
    (hf : Seismic.Balanced V.data.floors (fun i => (V.data.force i : ℝ)) f)
    (hd : ∀ i < V.data.floors, f i = V.data.stiffness i * d i) {i : ℕ} (hi : i < V.data.floors) :
    |f i| ≤ V.data.strength i ∧ |d i| ≤ V.data.drift i := Seismic.Building.ok V.ok hf hd hi

/-- Validate a raw `storeys` certificate. -/
def verifyStoreys (c : StoreysLit) : Except String VerifiedStoreys := do
  unless c.kind = "storeys" do throw s!"kind: expected \"storeys\", got \"{c.kind}\""
  let n := c.force.size
  if n = 0 then throw "force: no floor given"
  checkVector "force" c.force n
  checkVector "stiffness" c.stiffness n
  checkVector "strength" c.strength n
  checkVector "drift" c.drift n
  let b : Seismic.Building := ⟨n, vecEntry c.force, vecEntry c.stiffness, vecEntry c.strength,
    vecEntry c.drift⟩
  if h : b.Check then pure ⟨b, h⟩
  else
    for i in [0:n] do
      if b.stiffness i ≤ 0 then throw s!"storey {i}: the stiffness is not positive"
      if b.strength i < |b.shear i| then
        throw s!"storey {i}: the force {b.shear i} is more than the strength {b.strength i}"
      if b.stiffness i * b.drift i < |b.shear i| then
        throw s!"storey {i}: the drift is {b.shear i / b.stiffness i}, more than {b.drift i}"
    throw "refused"

/-- Parse a JSON string and `verifyStoreys` it. -/
def verifyStoreysJson (s : String) : Except String VerifiedStoreys := do
  let j ← Json.parse s
  let c ← fromJson? (α := StoreysLit) j
  verifyStoreys c

end Englib.Cert
