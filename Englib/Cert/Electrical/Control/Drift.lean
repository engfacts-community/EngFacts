/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Control.Drift

/-!
# Drift certificates (JSON)

A `drift` certificate claims that a controlled machine never goes beyond a limit.

```json
{ "kind": "drift", "A": [[{}]], "spread": [[{}]], "disturbance": [{}], "start": [{}],
  "box": [{}], "limit": [{}] }
```

## Main definitions

* `Cert.DriftLit`, `Cert.VerifiedDrift`, `Cert.verifyDriftJson`.

## Main statements

* `Cert.VerifiedDrift.abs_le`: no step goes beyond the limit.

## Implementation notes

The check is exact; the box is found by an untrusted program.

## Tags

certificate, JSON, control, invariant box
-/

open Lean Finset

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DriftLit where
  /-- Must be `"drift"`. -/
  kind : String
  /-- Matrix. -/
  A : Array (Array RatLit)
  /-- Tolerance of each entry. -/
  spread : Array (Array RatLit)
  /-- Largest disturbances. -/
  disturbance : Array RatLit
  /-- Largest start. -/
  start : Array RatLit
  /-- The claimed box. -/
  box : Array RatLit
  /-- Limits. -/
  limit : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified drift certificate. -/
structure VerifiedDrift where
  /-- Number of states. -/
  n : ℕ
  /-- The loop. -/
  loop : Drift.Loop n
  /-- **Proof** of the check. -/
  ok : loop.Check

/-- **No step goes beyond the limit.** -/
theorem VerifiedDrift.abs_le (V : VerifiedDrift) {x : ℕ → Fin V.n → ℝ} (hx : V.loop.Follows x)
    (k : ℕ) (i : Fin V.n) : |x k i| ≤ V.loop.limit i := Drift.Loop.abs_le V.ok hx k i

/-- Validate a raw `drift` certificate. -/
def verifyDrift (c : DriftLit) : Except String VerifiedDrift := do
  unless c.kind = "drift" do throw s!"kind: expected \"drift\", got \"{c.kind}\""
  let n := c.A.size
  if n = 0 then throw "A: no state"
  checkMatrix "A" c.A n n
  checkMatrix "spread" c.spread n n
  checkVector "disturbance" c.disturbance n
  checkVector "start" c.start n
  checkVector "box" c.box n
  checkVector "limit" c.limit n
  let l : Drift.Loop n := ⟨fun i j => entry c.A i j, fun i j => entry c.spread i j,
    fun i => vecEntry c.disturbance i, fun i => vecEntry c.start i, fun i => vecEntry c.box i,
    fun i => vecEntry c.limit i⟩
  if h : l.Check then pure ⟨n, l, h⟩
  else
    for i in List.finRange n do
      if l.box i < l.start i then throw s!"state {i}: the start is outside the box"
      if l.limit i < l.box i then throw s!"state {i}: the box is beyond the limit"
      let reach := ∑ j, (|l.A i j| + l.spread i j) * l.box j + l.disturbance i
      if l.box i < reach then throw s!"state {i}: one step can reach {reach}, outside the box"
    throw "a tolerance, a disturbance or a start is negative"

/-- Parse a JSON string and `verifyDrift` it. -/
def verifyDriftJson (s : String) : Except String VerifiedDrift := do
  let j ← Json.parse s
  let c ← fromJson? (α := DriftLit) j
  verifyDrift c

end Englib.Cert
