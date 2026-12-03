/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Practice.Risk

/-!
# Risk certificates (JSON)

A `risk` certificate claims that the chance of an accident is below a limit.

```json
{ "kind": "risk", "parts": {}, "causes": {}, "limit": {} }
```

## Main definitions

* `Cert.RiskLit`, `Cert.VerifiedRisk`, `Cert.verifyRiskJson`.

## Main statements

* `Cert.VerifiedRisk.accident_le`: what is proved.

## Implementation notes

Parts fail independently: **a common cause must be a part of its own**.

## Tags

certificate, JSON, risk
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RiskLit where
  /-- Must be `"risk"`. -/
  kind : String
  /-- Largest chance that each part fails. -/
  parts : Array RatLit
  /-- Sets of parts that must all fail. -/
  causes : Array (Array Nat)
  /-- Largest allowed chance. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified risk certificate. -/
structure VerifiedRisk where
  /-- Number of parts. -/
  n : ℕ
  /-- The study. -/
  data : Risk.Study n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The chance of the accident is at most the limit.** -/
theorem VerifiedRisk.accident_le (V : VerifiedRisk) {p : Fin V.n → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hp : ∀ i, p i ≤ V.data.part i) : Risk.accident p V.data.causes ≤ V.data.limit :=
  Risk.Study.ok V.ok h0 hp

/-- Validate a raw `risk` certificate. -/
def verifyRisk (c : RiskLit) : Except String VerifiedRisk := do
  unless c.kind = "risk" do throw s!"kind: expected \"risk\", got \"{c.kind}\""
  let n := c.parts.size
  checkVector "parts" c.parts n
  checkVector "limit" #[c.limit] 1
  if c.causes.isEmpty then throw "causes: none given"
  let part (i : Nat) : Except String (Fin n) :=
    if h : i < n then pure ⟨i, h⟩ else throw s!"causes: there is no part {i}"
  let causes ← c.causes.toList.mapM fun s => do pure (← s.toList.mapM part).toFinset
  let p : Risk.Study n := ⟨fun i => vecEntry c.parts i, causes, c.limit.toRat⟩
  if h : p.Check then pure ⟨n, p, h⟩
  else
    unless decide (∀ i, 0 ≤ p.part i ∧ p.part i ≤ 1) do throw "parts: a chance is not from 0 to 1"
    throw s!"the chance may be {p.bound}, more than {p.limit}"

/-- Parse a JSON string and `verifyRisk` it. -/
def verifyRiskJson (s : String) : Except String VerifiedRisk := do
  let j ← Json.parse s
  let c ← fromJson? (α := RiskLit) j
  verifyRisk c

end Englib.Cert
