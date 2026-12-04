/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Maritime.Deadweight

/-!
# Deadweight certificates (JSON)

A `deadweight` certificate claims that a cargo fits: lightship, consumables and cargo together
weigh at most the displacement at the load line.

```json
{ "kind": "deadweight", "displacement": {}, "lightship": {}, "consumables": {}, "cargo": {} }
```

Units: t. The displacement at the load line comes from the hydrostatic tables.

## Main definitions

* `Cert.DeadweightLit`, `Cert.VerifiedDeadweight`, `Cert.verifyDeadweightJson`.

## Main statements

* `Cert.VerifiedDeadweight.fits`: **`L + w + x ≤ Δ`**.

## Tags

certificate, JSON, deadweight, cargo
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DeadweightLit where
  /-- Must be `"deadweight"`. -/
  kind : String
  /-- Displacement at the load line (t). -/
  displacement : RatLit
  /-- Lightship (t). -/
  lightship : RatLit
  /-- Fuel, water, stores and crew (t). -/
  consumables : RatLit
  /-- Cargo (t). -/
  cargo : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `deadweight` certificate. -/
structure VerifiedDeadweight where
  /-- Displacement at the load line (t). -/
  Δ : ℚ
  /-- Lightship (t). -/
  L : ℚ
  /-- Fuel, water, stores and crew (t). -/
  w : ℚ
  /-- Cargo (t). -/
  x : ℚ
  /-- **Proof** of the check. -/
  ok : x ≤ Deadweight.cargo Δ L w

/-- **Lightship, consumables and cargo weigh at most the displacement.** -/
theorem VerifiedDeadweight.fits (V : VerifiedDeadweight) : V.L + V.w + V.x ≤ V.Δ :=
  Deadweight.fits_iff.1 V.ok

/-- Validate a raw `deadweight` certificate. -/
def verifyDeadweight (c : DeadweightLit) : Except String VerifiedDeadweight := do
  unless c.kind = "deadweight" do throw s!"kind: expected \"deadweight\", got \"{c.kind}\""
  checkVector "data" #[c.displacement, c.lightship, c.consumables, c.cargo] 4
  let Δ := c.displacement.toRat
  let L := c.lightship.toRat
  let w := c.consumables.toRat
  let x := c.cargo.toRat
  if h : x ≤ Deadweight.cargo Δ L w then
    pure ⟨Δ, L, w, x, h⟩
  else
    throw s!"the cargo is {showDec x 1} t; the ship can take {showDec (Deadweight.cargo Δ L w) 1} t"

/-- Parse a JSON string and `verifyDeadweight` it. -/
def verifyDeadweightJson (s : String) : Except String VerifiedDeadweight := do
  let j ← Json.parse s
  let c ← fromJson? (α := DeadweightLit) j
  verifyDeadweight c

end Englib.Cert
