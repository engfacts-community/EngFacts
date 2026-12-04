/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Nanotechnology.Landauer

/-!
# Landauer certificates (JSON)

A `landauer` certificate claims that a nanoscale conductor with given channel transmissions
conducts at least a required conductance (Landauer formula `G₀ ∑ Tᵢ`).

```json
{ "kind": "landauer", "quantum": {}, "transmission": [], "required": {} }
```

Units: S. `quantum` is the conductance quantum `G₀ = 2e²/h` given as an input; one `transmission`
(between 0 and 1) per channel.

## Main definitions

* `Cert.LandauerLit`, `Cert.VerifiedLandauer`, `Cert.verifyLandauerJson`.

## Main statements

* `Cert.VerifiedLandauer.enough`: **the conductance is at least the required one**.
* `Cert.VerifiedLandauer.required_le`: the requirement is at most `N G₀`, the most that `N`
  channels give.

## Tags

certificate, JSON, Landauer, quantum conductance
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LandauerLit where
  /-- Must be `"landauer"`. -/
  kind : String
  /-- Conductance quantum `G₀` (S). -/
  quantum : RatLit
  /-- Transmission of each channel. -/
  transmission : Array RatLit
  /-- Conductance required (S). -/
  required : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `landauer` certificate. -/
structure VerifiedLandauer where
  /-- Number of channels. -/
  N : ℕ
  /-- Conductance quantum. -/
  G₀ : ℚ
  /-- Transmissions. -/
  T : Fin N → ℚ
  /-- Required conductance. -/
  need : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ G₀ ∧ (∀ i, 0 ≤ T i ∧ T i ≤ 1) ∧ need ≤ Landauer.conductance G₀ T

/-- **The conductance is at least the required one.** -/
theorem VerifiedLandauer.enough (V : VerifiedLandauer) : V.need ≤ Landauer.conductance V.G₀ V.T :=
  V.ok.2.2

/-- The requirement is at most `N G₀`. -/
theorem VerifiedLandauer.required_le (V : VerifiedLandauer) : V.need ≤ V.N * V.G₀ :=
  V.ok.2.2.trans (Landauer.conductance_le V.ok.1 fun i => (V.ok.2.1 i).2)

/-- Validate a raw `landauer` certificate. -/
def verifyLandauer (c : LandauerLit) : Except String VerifiedLandauer := do
  unless c.kind = "landauer" do throw s!"kind: expected \"landauer\", got \"{c.kind}\""
  let N := c.transmission.size
  if N = 0 then throw "transmission: no channel given"
  checkVector "transmission" c.transmission N
  checkVector "data" #[c.quantum, c.required] 2
  let G₀ := c.quantum.toRat
  let T : Fin N → ℚ := fun i => vecEntry c.transmission i
  let need := c.required.toRat
  if h : 0 ≤ G₀ ∧ (∀ i, 0 ≤ T i ∧ T i ≤ 1) ∧ need ≤ Landauer.conductance G₀ T then
    pure ⟨N, G₀, T, need, h⟩
  else
    unless decide (0 ≤ G₀) do throw "quantum: must not be negative"
    for i in List.finRange N do
      unless decide (0 ≤ T i ∧ T i ≤ 1) do
        throw s!"channel {i.val + 1}: the transmission must be between 0 and 1"
    throw s!"the conductance is {showDec (Landauer.conductance G₀ T * 1000000) 3} µS; {
      showDec (need * 1000000) 3} µS are required"

/-- Parse a JSON string and `verifyLandauer` it. -/
def verifyLandauerJson (s : String) : Except String VerifiedLandauer := do
  let j ← Json.parse s
  let c ← fromJson? (α := LandauerLit) j
  verifyLandauer c

end Englib.Cert
