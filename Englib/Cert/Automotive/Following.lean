/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Automotive.Following

/-!
# Following distance certificates (JSON)

A `following` certificate claims that a car behind another one, at the same speed, stops before
the place where the car in front stops, even if the car in front brakes at once.

```json
{ "kind": "following", "speed": {}, "reaction": {}, "leaderBraking": {}, "followerBraking": {},
  "gap": {} }
```

Units: m/s, s, m/s², m/s², m. The check needs the car behind to brake at least as hard as the car
in front; then a gap of one reaction distance `v t` is enough. Road, tyres and the driver set the
real values.

## Main definitions

* `Cert.FollowingLit`, `Cert.VerifiedFollowing`, `Cert.verifyFollowingJson`.

## Main statements

* `Cert.VerifiedFollowing.no_collision`: **the car behind stops before the car in front does**.

## Tags

certificate, JSON, following distance, braking, road safety
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FollowingLit where
  /-- Must be `"following"`. -/
  kind : String
  /-- Speed of both cars (m/s). -/
  speed : RatLit
  /-- Reaction time of the driver behind (s). -/
  reaction : RatLit
  /-- Braking of the car in front (m/s²). -/
  leaderBraking : RatLit
  /-- Braking of the car behind (m/s²). -/
  followerBraking : RatLit
  /-- Gap between the cars (m). -/
  gap : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified following certificate. -/
structure VerifiedFollowing where
  /-- Speed. -/
  v : ℚ
  /-- Reaction time. -/
  t : ℚ
  /-- Braking in front. -/
  aL : ℚ
  /-- Braking behind. -/
  aF : ℚ
  /-- Gap. -/
  g : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < aL ∧ aL ≤ aF ∧ v * t ≤ g

/-- **The car behind stops before the car in front does.** -/
theorem VerifiedFollowing.no_collision (V : VerifiedFollowing) (x : ℚ) :
    Following.stopAt x V.v V.t V.aF ≤ Following.stopAt (x + V.g) V.v 0 V.aL :=
  Following.no_collision V.ok.1 V.ok.2.1 (by linarith [V.ok.2.2])

/-- Validate a raw `following` certificate. -/
def verifyFollowing (c : FollowingLit) : Except String VerifiedFollowing := do
  unless c.kind = "following" do throw s!"kind: expected \"following\", got \"{c.kind}\""
  checkVector "data" #[c.speed, c.reaction, c.leaderBraking, c.followerBraking, c.gap] 5
  let v := c.speed.toRat
  let t := c.reaction.toRat
  let aL := c.leaderBraking.toRat
  let aF := c.followerBraking.toRat
  let g := c.gap.toRat
  if h : 0 < aL ∧ aL ≤ aF ∧ v * t ≤ g then pure ⟨v, t, aL, aF, g, h⟩
  else
    unless decide (0 < aL) do throw "leaderBraking: must be positive"
    unless decide (aL ≤ aF) do
      throw "the car behind brakes less hard than the car in front: this check does not cover it"
    throw s!"the gap is {showDec g 1} m; at least {showDecUp (v * t) 1} m are needed"

/-- Parse a JSON string and `verifyFollowing` it. -/
def verifyFollowingJson (s : String) : Except String VerifiedFollowing := do
  let j ← Json.parse s
  let c ← fromJson? (α := FollowingLit) j
  verifyFollowing c

end Englib.Cert
