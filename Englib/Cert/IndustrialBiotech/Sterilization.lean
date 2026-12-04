/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.IndustrialBiotech.Sterilization

/-!
# Sterilization certificates (JSON)

A `sterilization` certificate claims that a number of decimal reductions leaves at most a target
number of survivors (for example a sterility assurance level).

```json
{ "kind": "sterilization", "initial": {}, "reductions": 0, "target": {} }
```

`reductions` is the number of D-values the process gives; the D-value is measured for the
organism and the conditions.

## Main definitions

* `Cert.SterilizationLit`, `Cert.VerifiedSterilization`, `Cert.verifySterilizationJson`.

## Main statements

* `Cert.VerifiedSterilization.more`: **the target holds, also with more reductions**.

## Tags

certificate, JSON, sterilization, D-value
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SterilizationLit where
  /-- Must be `"sterilization"`. -/
  kind : String
  /-- Number alive at the start. -/
  initial : RatLit
  /-- Decimal reductions. -/
  reductions : Nat
  /-- Largest number of survivors allowed. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `sterilization` certificate. -/
structure VerifiedSterilization where
  /-- Number alive at the start. -/
  N₀ : ℚ
  /-- Decimal reductions. -/
  n : ℕ
  /-- Largest number of survivors allowed. -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ N₀ ∧ Sterilization.survivors N₀ n ≤ T

/-- **The target holds, also with more reductions.** -/
theorem VerifiedSterilization.more (V : VerifiedSterilization) {m : ℕ} (hm : V.n ≤ m) :
    Sterilization.survivors V.N₀ m ≤ V.T :=
  (Sterilization.anti V.ok.1 hm).trans V.ok.2

/-- Validate a raw `sterilization` certificate. -/
def verifySterilization (c : SterilizationLit) : Except String VerifiedSterilization := do
  unless c.kind = "sterilization" do throw s!"kind: expected \"sterilization\", got \"{c.kind}\""
  checkVector "data" #[c.initial, c.target] 2
  let N₀ := c.initial.toRat
  let n := c.reductions
  let T := c.target.toRat
  if h : 0 ≤ N₀ ∧ Sterilization.survivors N₀ n ≤ T then
    pure ⟨N₀, n, T, h⟩
  else
    unless decide (0 ≤ N₀) do throw "initial: must not be negative"
    throw s!"after {n} reductions {showDecUp (Sterilization.survivors N₀ n) 8} survive; at most {
      showDec T 8} are allowed"

/-- Parse a JSON string and `verifySterilization` it. -/
def verifySterilizationJson (s : String) : Except String VerifiedSterilization := do
  let j ← Json.parse s
  let c ← fromJson? (α := SterilizationLit) j
  verifySterilization c

end Englib.Cert
