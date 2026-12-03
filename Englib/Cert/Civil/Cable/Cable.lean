/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Cable.Cable

/-!
# Cable certificates (JSON)

A `cable` certificate claims that a cable carries a uniform load and does not sag too much.

```json
{ "kind": "cable", "span": {}, "load": {}, "pull": {}, "strength": {}, "sag": {} }
```

## Main definitions

* `Cert.CableLit`, `Cert.VerifiedCable`, `Cert.verifyCableJson`.

## Main statements

* `Cert.VerifiedCable.ok'`: what is proved.

## Implementation notes

Load uniform along the span; no wind, no temperature.

## Tags

certificate, JSON, cable
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CableLit where
  /-- Must be `"cable"`. -/
  kind : String
  /-- Span. -/
  span : RatLit
  /-- Load per unit of span. -/
  load : RatLit
  /-- Horizontal pull. -/
  pull : RatLit
  /-- Largest pull the cable can carry. -/
  strength : RatLit
  /-- Largest allowed sag. -/
  sag : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified cable certificate. -/
structure VerifiedCable where
  /-- The data. -/
  data : Cable.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The cable carries the load and does not sag too much.** -/
theorem VerifiedCable.ok' (V : VerifiedCable) {y s : ℝ → ℝ}
    (hc : Cable.IsCable V.data.pull V.data.load V.data.span y s) :
    (∀ x : ℝ, 0 ≤ x → x ≤ V.data.span →
      (V.data.pull : ℝ) ^ 2 * (1 + s x ^ 2) ≤ (V.data.strength : ℝ) ^ 2) ∧
      -y (V.data.span / 2) ≤ V.data.sag := Cable.Design.ok V.ok hc

/-- Validate a raw `cable` certificate. -/
def verifyCable (c : CableLit) : Except String VerifiedCable := do
  unless c.kind = "cable" do throw s!"kind: expected \"cable\", got \"{c.kind}\""
  checkVector "data" #[c.span, c.load, c.pull, c.strength, c.sag] 5
  let p : Cable.Design :=
    ⟨c.span.toRat, c.load.toRat, c.pull.toRat, c.strength.toRat, c.sag.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 < p.span ∧ 0 ≤ p.load ∧ 0 < p.pull ∧ 0 ≤ p.strength) do
      throw "data: a value has the wrong sign"
    if p.sag < p.load * p.span ^ 2 / (8 * p.pull) then
      throw s!"the sag is {p.load * p.span ^ 2 / (8 * p.pull)}, more than {p.sag}"
    throw "the pull at the supports is more than the strength"

/-- Parse a JSON string and `verifyCable` it. -/
def verifyCableJson (s : String) : Except String VerifiedCable := do
  let j ← Json.parse s
  let c ← fromJson? (α := CableLit) j
  verifyCable c

end Englib.Cert
