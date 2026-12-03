/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Electronics.Amplifier

/-!
# Amplifier certificates (JSON)

An `amplifier` certificate claims that the gain of a circuit with an operational amplifier and two
resistors stays within limits.

```json
{ "kind": "amplifier", "alone": {}, "rLow": {}, "rHigh": {}, "sLow": {}, "sHigh": {},
  "low": {}, "high": {} }
```

## Main definitions

* `Cert.AmplifierLit`, `Cert.VerifiedAmplifier`, `Cert.verifyAmplifierJson`.

## Main statements

* `Cert.VerifiedAmplifier.mem`: what is proved.

## Implementation notes

Steady values; frequency and noise are not checked.

## Tags

certificate, JSON, amplifier
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AmplifierLit where
  /-- Must be `"amplifier"`. -/
  kind : String
  /-- Smallest gain of the amplifier alone. -/
  alone : RatLit
  /-- Smallest resistance to ground. -/
  rLow : RatLit
  /-- Largest resistance to ground. -/
  rHigh : RatLit
  /-- Smallest feedback resistance. -/
  sLow : RatLit
  /-- Largest feedback resistance. -/
  sHigh : RatLit
  /-- Smallest allowed gain. -/
  low : RatLit
  /-- Largest allowed gain. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified amplifier certificate. -/
structure VerifiedAmplifier where
  /-- The data. -/
  data : Amplifier.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The gain is within its limits** for all parts within their tolerances. -/
theorem VerifiedAmplifier.mem (V : VerifiedAmplifier) {a r s v u : ℝ} (hA : (V.data.alone : ℝ) ≤ a)
    (hr : (V.data.rLow : ℝ) ≤ r) (hr' : r ≤ V.data.rHigh) (hs : (V.data.sLow : ℝ) ≤ s)
    (hs' : s ≤ V.data.sHigh) (hv : 0 < v) (hu : Amplifier.IsAmplifier a r s v u) :
    V.data.low * v ≤ u ∧ u ≤ V.data.high * v :=
  Amplifier.Design.mem V.ok hA hr hr' hs hs' hv hu

/-- Validate a raw `amplifier` certificate. -/
def verifyAmplifier (c : AmplifierLit) : Except String VerifiedAmplifier := do
  unless c.kind = "amplifier" do throw s!"kind: expected \"amplifier\", got \"{c.kind}\""
  checkVector "data" #[c.alone, c.rLow, c.rHigh, c.sLow, c.sHigh, c.low, c.high] 7
  let p : Amplifier.Design := ⟨c.alone.toRat, c.rLow.toRat, c.rHigh.toRat, c.sLow.toRat,
    c.sHigh.toRat, c.low.toRat, c.high.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    throw (s!"the gain can be from {1 / p.worstLow} to {1 / p.worstHigh}, " ++
      s!"beyond the limits {p.low} and {p.high}")

/-- Parse a JSON string and `verifyAmplifier` it. -/
def verifyAmplifierJson (s : String) : Except String VerifiedAmplifier := do
  let j ← Json.parse s
  let c ← fromJson? (α := AmplifierLit) j
  verifyAmplifier c

end Englib.Cert
