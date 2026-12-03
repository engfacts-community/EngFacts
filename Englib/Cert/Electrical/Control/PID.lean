/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Control.PID

/-!
# Controller certificates (JSON)

A `pid` certificate claims that a controller with three actions keeps a mass with damper and spring
stable.

```json
{ "kind": "pid", "massLow": {}, "massHigh": {}, "damping": {}, "stiffness": {}, "kp": {},
  "ki": {}, "kd": {} }
```

## Main definitions

* `Cert.PIDLit`, `Cert.VerifiedPID`, `Cert.verifyPIDJson`.

## Main statements

* `Cert.VerifiedPID.stable`: what is proved.

## Implementation notes

No delay, no limit of the actuator, no noise.

## Tags

certificate, JSON, PID
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PIDLit where
  /-- Must be `"pid"`. -/
  kind : String
  /-- Smallest mass. -/
  massLow : RatLit
  /-- Largest mass. -/
  massHigh : RatLit
  /-- Smallest damping of the plant. -/
  damping : RatLit
  /-- Smallest stiffness of the plant. -/
  stiffness : RatLit
  /-- Gain on the error. -/
  kp : RatLit
  /-- Gain on the sum of the error. -/
  ki : RatLit
  /-- Gain on the rate of the error. -/
  kd : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified pid certificate. -/
structure VerifiedPID where
  /-- The data. -/
  data : PID.Loop
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The loop is stable**: every root has a negative real part. -/
theorem VerifiedPID.stable (V : VerifiedPID) {m d k : ℝ} (hm : (V.data.massLow : ℝ) ≤ m)
    (hm' : m ≤ V.data.massHigh) (hd : (V.data.damping : ℝ) ≤ d) (hk : (V.data.stiffness : ℝ) ≤ k)
    {s : ℂ} (hs : (m : ℂ) * s ^ 3 + ((d + V.data.kd : ℝ) : ℂ) * s ^ 2 +
      ((k + V.data.kp : ℝ) : ℂ) * s + ((V.data.ki : ℝ) : ℂ) = 0) : s.re < 0 :=
  PID.Loop.stable V.ok hm hm' hd hk hs

/-- Validate a raw `pid` certificate. -/
def verifyPID (c : PIDLit) : Except String VerifiedPID := do
  unless c.kind = "pid" do throw s!"kind: expected \"pid\", got \"{c.kind}\""
  checkVector "data" #[c.massLow, c.massHigh, c.damping, c.stiffness, c.kp, c.ki, c.kd] 7
  let p : PID.Loop := ⟨c.massLow.toRat, c.massHigh.toRat, c.damping.toRat, c.stiffness.toRat,
    c.kp.toRat, c.ki.toRat, c.kd.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 < p.massLow ∧ p.massLow ≤ p.massHigh) do throw "mass: not a positive range"
    if p.damping + p.kd ≤ 0 then throw "the total damping is not positive"
    if p.stiffness + p.kp ≤ 0 then throw "the total stiffness is not positive"
    if p.ki ≤ 0 then throw "ki is not positive: the error may stay"
    throw "the loop may be unstable: ki is too large"

/-- Parse a JSON string and `verifyPID` it. -/
def verifyPIDJson (s : String) : Except String VerifiedPID := do
  let j ← Json.parse s
  let c ← fromJson? (α := PIDLit) j
  verifyPID c

end Englib.Cert
