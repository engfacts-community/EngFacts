/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Communications.FibreLink

/-!
# Fibre link certificates (JSON)

A `fibre` certificate claims that the light reaching the receiver of an optical fibre link is
strong enough, with a safety margin.

```json
{ "kind": "fibre", "power": {}, "attenuation": {}, "length": {}, "losses": {},
  "sensitivity": {}, "margin": {} }
```

Units: dBm, dB/km, km, dB, dBm, dB. `losses` is the total loss of splices and connectors.

## Main definitions

* `Cert.FibreLit`, `Cert.VerifiedFibre`, `Cert.verifyFibreJson`.

## Main statements

* `Cert.VerifiedFibre.works`: **the received power is at least the sensitivity plus the margin**,
  also for any shorter link.

## Tags

certificate, JSON, optical fibre, power budget
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FibreLit where
  /-- Must be `"fibre"`. -/
  kind : String
  /-- Power sent into the fibre (dBm). -/
  power : RatLit
  /-- Loss of the fibre (dB/km). -/
  attenuation : RatLit
  /-- Length (km). -/
  length : RatLit
  /-- Total loss of splices and connectors (dB). -/
  losses : RatLit
  /-- Weakest power the receiver can read (dBm). -/
  sensitivity : RatLit
  /-- Safety margin (dB). -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified fibre certificate. -/
structure VerifiedFibre where
  /-- Power sent. -/
  P : ℚ
  /-- Attenuation. -/
  α : ℚ
  /-- Length. -/
  L : ℚ
  /-- Splice and connector losses. -/
  S : ℚ
  /-- Sensitivity. -/
  s : ℚ
  /-- Margin. -/
  m : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < α ∧ s + m ≤ FibreLink.received P α L S

/-- **The received power is at least the sensitivity plus the margin**, also for any shorter
link. -/
theorem VerifiedFibre.works (V : VerifiedFibre) {L : ℚ} (h : L ≤ V.L) :
    V.s + V.m ≤ FibreLink.received V.P V.α L V.S := by
  have := V.ok.2
  have := mul_le_mul_of_nonneg_left h V.ok.1.le
  unfold FibreLink.received at *
  linarith

/-- Validate a raw `fibre` certificate. -/
def verifyFibre (c : FibreLit) : Except String VerifiedFibre := do
  unless c.kind = "fibre" do throw s!"kind: expected \"fibre\", got \"{c.kind}\""
  checkVector "data" #[c.power, c.attenuation, c.length, c.losses, c.sensitivity, c.margin] 6
  let P := c.power.toRat
  let α := c.attenuation.toRat
  let L := c.length.toRat
  let S := c.losses.toRat
  let s := c.sensitivity.toRat
  let m := c.margin.toRat
  if h : 0 < α ∧ s + m ≤ FibreLink.received P α L S then pure ⟨P, α, L, S, s, m, h⟩
  else
    unless decide (0 < α) do throw "attenuation: must be positive"
    throw s!"the receiver gets {showDec (FibreLink.received P α L S) 2} dBm, below \
      {showDec (s + m) 2} dBm (sensitivity plus margin); the longest link is \
      {showDec (FibreLink.maxLength P α S s m) 2} km"

/-- Parse a JSON string and `verifyFibre` it. -/
def verifyFibreJson (s : String) : Except String VerifiedFibre := do
  let j ← Json.parse s
  let c ← fromJson? (α := FibreLit) j
  verifyFibre c

end Englib.Cert
