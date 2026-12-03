/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Mechanical.Marine.Floating

/-!
# Floating certificates (JSON)

A `floating` certificate claims that a box-shaped barge comes back after a tilt.

```json
{ "kind": "floating", "length": {}, "breadth": {}, "deck": {}, "mass": {}, "centre": {},
  "water": {}, "tilt": {}, "margin": {} }
```

## Main definitions

* `Cert.FloatingLit`, `Cert.VerifiedFloating`, `Cert.verifyFloatingJson`.

## Main statements

* `Cert.VerifiedFloating.arm_pos`, `dry_wet`: what is proved.

## Implementation notes

Calm water and fixed cargo.

## Tags

certificate, JSON, ship stability
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FloatingLit where
  /-- Must be `"floating"`. -/
  kind : String
  /-- Length. -/
  length : RatLit
  /-- Breadth. -/
  breadth : RatLit
  /-- Height of the deck. -/
  deck : RatLit
  /-- Mass. -/
  mass : RatLit
  /-- Height of the centre of mass. -/
  centre : RatLit
  /-- Density of the water. -/
  water : RatLit
  /-- Largest tilt (tangent). -/
  tilt : RatLit
  /-- Smallest allowed metacentric height. -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified floating certificate. -/
structure VerifiedFloating where
  /-- The barge. -/
  barge : Floating.Barge
  /-- **Proof** of the check. -/
  ok : barge.Check

/-- **The barge comes back**: the lever is positive. -/
theorem VerifiedFloating.arm_pos (V : VerifiedFloating) {t c yb zb : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hy : yb = (V.barge.breadth : ℝ) ^ 2 / (12 * V.barge.draft) * t)
    (hz : zb = (V.barge.draft : ℝ) / 2 +
      (V.barge.breadth : ℝ) ^ 2 / (12 * V.barge.draft) * t ^ 2 / 2) :
    0 < c * yb + c * t * (zb - V.barge.centre) := Floating.Barge.arm_pos V.ok ht hc hy hz

/-- **The deck stays dry and the bottom wet.** -/
theorem VerifiedFloating.dry_wet (V : VerifiedFloating) {t y : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ V.barge.tilt) (hy : |y| ≤ V.barge.breadth / 2) :
    0 ≤ V.barge.draft + t * y ∧ V.barge.draft + t * y ≤ V.barge.deck :=
  Floating.Barge.dry_wet V.ok ht0 ht hy

/-- Validate a raw `floating` certificate. -/
def verifyFloating (c : FloatingLit) : Except String VerifiedFloating := do
  unless c.kind = "floating" do throw s!"kind: expected \"floating\", got \"{c.kind}\""
  checkVector "data" #[c.length, c.breadth, c.deck, c.mass, c.centre, c.water, c.tilt, c.margin] 8
  let b : Floating.Barge := ⟨c.length.toRat, c.breadth.toRat, c.deck.toRat, c.mass.toRat,
    c.centre.toRat, c.water.toRat, c.tilt.toRat, c.margin.toRat⟩
  if h : b.Check then pure ⟨b, h⟩
  else
    unless decide b.Sound do throw "data: a value has the wrong sign"
    if b.deck < b.draft + b.breadth / 2 * b.tilt then throw "water reaches the deck"
    if b.draft < b.breadth / 2 * b.tilt then throw "the bottom comes out of the water"
    throw s!"the metacentric height {b.metacentric} is below the margin {b.margin}"

/-- Parse a JSON string and `verifyFloating` it. -/
def verifyFloatingJson (s : String) : Except String VerifiedFloating := do
  let j ← Json.parse s
  let c ← fromJson? (α := FloatingLit) j
  verifyFloating c

end Englib.Cert
