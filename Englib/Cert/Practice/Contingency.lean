/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Practice.Contingency

/-!
# Risk reserve certificates (JSON)

A `risk-reserve` certificate claims that a reserve covers the expected cost of the risks of a
project.

```json
{ "kind": "risk-reserve", "probability": [], "cost": [], "reserve": {} }
```

One `probability` (fraction) and one `cost` (any currency) per risk; the `reserve` in the same
currency. The expected cost is a common basis, not a bound on what can happen.

## Main definitions

* `Cert.RiskReserveLit`, `Cert.VerifiedRiskReserve`, `Cert.verifyRiskReserveJson`.

## Main statements

* `Cert.VerifiedRiskReserve.covers`: **the expected cost is at most the reserve**.

## Tags

certificate, JSON, risk, contingency
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RiskReserveLit where
  /-- Must be `"risk-reserve"`. -/
  kind : String
  /-- Probability of each risk. -/
  probability : Array RatLit
  /-- Cost of each risk. -/
  cost : Array RatLit
  /-- Reserve. -/
  reserve : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `risk-reserve` certificate. -/
structure VerifiedRiskReserve where
  /-- Number of risks. -/
  n : ℕ
  /-- Probabilities. -/
  p : Fin n → ℚ
  /-- Costs. -/
  k : Fin n → ℚ
  /-- Reserve. -/
  R : ℚ
  /-- **Proof** of the check. -/
  ok : (∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ k i) ∧ Contingency.expected p k ≤ R

/-- **The expected cost is at most the reserve.** -/
theorem VerifiedRiskReserve.covers (V : VerifiedRiskReserve) : Contingency.expected V.p V.k ≤ V.R :=
  V.ok.2

/-- The reserve is not negative. -/
theorem VerifiedRiskReserve.reserve_nonneg (V : VerifiedRiskReserve) : 0 ≤ V.R :=
  (Contingency.expected_nonneg (fun i => (V.ok.1 i).1) (fun i => (V.ok.1 i).2.2)).trans V.ok.2

/-- Validate a raw `risk-reserve` certificate. -/
def verifyRiskReserve (c : RiskReserveLit) : Except String VerifiedRiskReserve := do
  unless c.kind = "risk-reserve" do throw s!"kind: expected \"risk-reserve\", got \"{c.kind}\""
  let n := c.cost.size
  if n = 0 then throw "cost: no risk given"
  checkVector "probability" c.probability n
  checkVector "cost" c.cost n
  checkVector "reserve" #[c.reserve] 1
  let p : Fin n → ℚ := fun i => vecEntry c.probability i
  let k : Fin n → ℚ := fun i => vecEntry c.cost i
  let R := c.reserve.toRat
  if h : (∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ k i) ∧ Contingency.expected p k ≤ R then
    pure ⟨n, p, k, R, h⟩
  else
    for i in List.finRange n do
      unless decide (0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ k i) do
        throw s!"risk {i.val + 1}: probability must be between 0 and 1, cost not negative"
    throw s!"the expected cost is {showDecUp (Contingency.expected p k) 2}; the reserve is {
      showDec R 2}"

/-- Parse a JSON string and `verifyRiskReserve` it. -/
def verifyRiskReserveJson (s : String) : Except String VerifiedRiskReserve := do
  let j ← Json.parse s
  let c ← fromJson? (α := RiskReserveLit) j
  verifyRiskReserve c

end Englib.Cert
