/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Mechanical.Machine.Spring

/-!
# Spring certificates (JSON)

A `spring` certificate claims that the stress of a coil spring is allowed and that its coils do not
touch.

```json
{ "kind": "spring", "force": {}, "coil": {}, "wire": {}, "turns": {}, "modulus": {},
  "correction": {}, "allowed": {}, "room": {} }
```

## Main definitions

* `Cert.SpringLit`, `Cert.VerifiedSpring`, `Cert.verifySpringJson`.

## Main statements

* `Cert.VerifiedSpring.stress_room`: what is proved.

## Implementation notes

Steady load; buckling of the spring is not checked.

## Tags

certificate, JSON, spring
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SpringLit where
  /-- Must be `"spring"`. -/
  kind : String
  /-- Largest force. -/
  force : RatLit
  /-- Diameter of the coil. -/
  coil : RatLit
  /-- Diameter of the wire. -/
  wire : RatLit
  /-- Active turns. -/
  turns : RatLit
  /-- Shear modulus. -/
  modulus : RatLit
  /-- Correction for the curved wire. -/
  correction : RatLit
  /-- Allowed stress. -/
  allowed : RatLit
  /-- Room between the coils. -/
  room : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified spring certificate. -/
structure VerifiedSpring where
  /-- The data. -/
  data : Spring.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The stress is allowed and the coils do not touch.** -/
theorem VerifiedSpring.stress_room (V : VerifiedSpring) {F : ℝ} (h0 : 0 ≤ F)
    (hF : F ≤ V.data.force) :
    Spring.shear F V.data.coil V.data.wire V.data.correction ≤ V.data.allowed ∧
      8 * F * (V.data.coil : ℝ) ^ 3 * V.data.turns /
        (V.data.modulus * (V.data.wire : ℝ) ^ 4) ≤ V.data.room := Spring.Design.ok V.ok h0 hF

/-- Validate a raw `spring` certificate. -/
def verifySpring (c : SpringLit) : Except String VerifiedSpring := do
  unless c.kind = "spring" do throw s!"kind: expected \"spring\", got \"{c.kind}\""
  checkVector "data" #[c.force, c.coil, c.wire, c.turns, c.modulus, c.correction, c.allowed,
    c.room] 8
  let p : Spring.Design := ⟨c.force.toRat, c.coil.toRat, c.wire.toRat, c.turns.toRat,
    c.modulus.toRat, c.correction.toRat, c.allowed.toRat, c.room.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    if p.allowed < p.stress then throw s!"the stress is up to {p.stress}, more than {p.allowed}"
    throw s!"the spring moves by {p.stretch}, more than the room {p.room}"

/-- Parse a JSON string and `verifySpring` it. -/
def verifySpringJson (s : String) : Except String VerifiedSpring := do
  let j ← Json.parse s
  let c ← fromJson? (α := SpringLit) j
  verifySpring c

end Englib.Cert
