/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Control.MotionProfile

/-!
# Motion profile certificates (JSON)

A `motion-profile` certificate claims that a trapezoidal move (accelerate, cruise, brake) covers a
distance within a time limit.

```json
{ "kind": "motion-profile", "distance": {}, "speed": {}, "acceleration": {}, "time": {} }
```

Units: m, m/s (cruise speed), m/s² (acceleration and braking), s.

## Main definitions

* `Cert.MotionProfileLit`, `Cert.VerifiedMotionProfile`, `Cert.verifyMotionProfileJson`.

## Main statements

* `Cert.VerifiedMotionProfile.within`: **the move has a cruise phase and ends within `T`**.

## Tags

certificate, JSON, motion profile, trapezoidal move
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MotionProfileLit where
  /-- Must be `"motion-profile"`. -/
  kind : String
  /-- Distance (m). -/
  distance : RatLit
  /-- Cruise speed (m/s). -/
  speed : RatLit
  /-- Acceleration (m/s²). -/
  acceleration : RatLit
  /-- Time allowed (s). -/
  time : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `motion-profile` certificate. -/
structure VerifiedMotionProfile where
  /-- Distance (m). -/
  d : ℚ
  /-- Cruise speed (m/s). -/
  v : ℚ
  /-- Acceleration (m/s²). -/
  a : ℚ
  /-- Time allowed (s). -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < v ∧ 0 < a ∧ v ^ 2 / a ≤ d ∧ MotionProfile.time v a (MotionProfile.cruise d v a) ≤ T

/-- **The move has a cruise phase and ends within `T`.** -/
theorem VerifiedMotionProfile.within (V : VerifiedMotionProfile) :
    0 ≤ MotionProfile.cruise V.d V.v V.a ∧ V.d / V.v + V.v / V.a ≤ V.T := by
  refine ⟨(MotionProfile.cruise_nonneg_iff V.ok.1 V.ok.2.1).2 V.ok.2.2.1, ?_⟩
  rw [← MotionProfile.time_cruise V.ok.2.1.ne']
  exact V.ok.2.2.2

/-- Validate a raw `motion-profile` certificate. -/
def verifyMotionProfile (c : MotionProfileLit) : Except String VerifiedMotionProfile := do
  unless c.kind = "motion-profile" do throw s!"kind: expected \"motion-profile\", got \"{c.kind}\""
  checkVector "data" #[c.distance, c.speed, c.acceleration, c.time] 4
  let d := c.distance.toRat
  let v := c.speed.toRat
  let a := c.acceleration.toRat
  let T := c.time.toRat
  if h : 0 < v ∧ 0 < a ∧ v ^ 2 / a ≤ d ∧
      MotionProfile.time v a (MotionProfile.cruise d v a) ≤ T then
    pure ⟨d, v, a, T, h⟩
  else
    unless decide (0 < v ∧ 0 < a) do throw "speed, acceleration: must be positive"
    unless decide (v ^ 2 / a ≤ d) do throw "the move is too short to reach the cruise speed"
    throw s!"the move takes {showDecUp (MotionProfile.time v a (MotionProfile.cruise d v a)) 3} s; {
      showDec T 3} s are allowed"

/-- Parse a JSON string and `verifyMotionProfile` it. -/
def verifyMotionProfileJson (s : String) : Except String VerifiedMotionProfile := do
  let j ← Json.parse s
  let c ← fromJson? (α := MotionProfileLit) j
  verifyMotionProfile c

end Englib.Cert
