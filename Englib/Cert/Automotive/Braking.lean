/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Automotive.Braking

/-!
# Braking certificates (JSON)

A `braking` certificate claims that a car stops within a free distance.

```json
{ "kind": "braking", "speed": {}, "reaction": {}, "slowing": {}, "distance": {} }
```

## Main definitions

* `Cert.BrakingLit`, `Cert.VerifiedBraking`, `Cert.verifyBrakingJson`.

## Main statements

* `Cert.VerifiedBraking.stops`: what is proved.

## Implementation notes

Straight, flat road; the same grip all along.

## Tags

certificate, JSON, braking
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BrakingLit where
  /-- Must be `"braking"`. -/
  kind : String
  /-- Largest speed. -/
  speed : RatLit
  /-- Longest reaction time. -/
  reaction : RatLit
  /-- Smallest slowing down. -/
  slowing : RatLit
  /-- Free distance. -/
  distance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified braking certificate. -/
structure VerifiedBraking where
  /-- The data. -/
  data : Braking.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The car stops in time.** -/
theorem VerifiedBraking.stops (V : VerifiedBraking) {v r a t : ℝ} (v0 : 0 ≤ v)
    (hv : v ≤ V.data.speed) (r0 : 0 ≤ r) (hr : r ≤ V.data.reaction)
    (ha : (V.data.slowing : ℝ) ≤ a) : v * r + Braking.travel v a t ≤ V.data.distance :=
  Braking.Design.stops V.ok v0 hv r0 hr ha

/-- Validate a raw `braking` certificate. -/
def verifyBraking (c : BrakingLit) : Except String VerifiedBraking := do
  unless c.kind = "braking" do throw s!"kind: expected \"braking\", got \"{c.kind}\""
  checkVector "data" #[c.speed, c.reaction, c.slowing, c.distance] 4
  let p : Braking.Design :=
    ⟨c.speed.toRat, c.reaction.toRat, c.slowing.toRat, c.distance.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 ≤ p.speed ∧ 0 ≤ p.reaction ∧ 0 < p.slowing) do
      throw "data: a value has the wrong sign"
    throw s!"the car needs {p.stopping}, more than {p.distance}"

/-- Parse a JSON string and `verifyBraking` it. -/
def verifyBrakingJson (s : String) : Except String VerifiedBraking := do
  let j ← Json.parse s
  let c ← fromJson? (α := BrakingLit) j
  verifyBraking c

end Englib.Cert
