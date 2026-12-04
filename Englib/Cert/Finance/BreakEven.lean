/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Finance.BreakEven

/-!
# Break-even certificates (JSON)

A `break-even` certificate claims that a planned quantity is at or above the break-even quantity,
so the plan makes no loss.

```json
{ "kind": "break-even", "price": {}, "variableCost": {}, "fixedCost": {}, "quantity": {} }
```

Units: any currency per unit for the price and the variable cost, the same currency for the fixed
cost; units of product for the quantity.

## Main definitions

* `Cert.BreakEvenLit`, `Cert.VerifiedBreakEven`, `Cert.verifyBreakEvenJson`.

## Main statements

* `Cert.VerifiedBreakEven.no_loss`: **the profit is not negative**.

## Tags

certificate, JSON, break-even, profit
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BreakEvenLit where
  /-- Must be `"break-even"`. -/
  kind : String
  /-- Price per unit. -/
  price : RatLit
  /-- Variable cost per unit. -/
  variableCost : RatLit
  /-- Fixed cost. -/
  fixedCost : RatLit
  /-- Planned quantity. -/
  quantity : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `break-even` certificate. -/
structure VerifiedBreakEven where
  /-- Price per unit. -/
  p : ℚ
  /-- Variable cost per unit. -/
  v : ℚ
  /-- Fixed cost. -/
  F : ℚ
  /-- Planned quantity. -/
  q : ℚ
  /-- **Proof** of the check. -/
  ok : v < p ∧ BreakEven.quantity p v F ≤ q

/-- **The profit is not negative.** -/
theorem VerifiedBreakEven.no_loss (V : VerifiedBreakEven) : 0 ≤ BreakEven.profit V.q V.p V.v V.F :=
  (BreakEven.profit_nonneg_iff V.ok.1).2 V.ok.2

/-- Validate a raw `break-even` certificate. -/
def verifyBreakEven (c : BreakEvenLit) : Except String VerifiedBreakEven := do
  unless c.kind = "break-even" do throw s!"kind: expected \"break-even\", got \"{c.kind}\""
  checkVector "data" #[c.price, c.variableCost, c.fixedCost, c.quantity] 4
  let p := c.price.toRat
  let v := c.variableCost.toRat
  let F := c.fixedCost.toRat
  let q := c.quantity.toRat
  if h : v < p ∧ BreakEven.quantity p v F ≤ q then
    pure ⟨p, v, F, q, h⟩
  else
    unless decide (v < p) do throw "the price must be above the variable cost"
    throw s!"the break-even quantity is {showDecUp (BreakEven.quantity p v F) 1}; the plan is {
      showDec q 1}"

/-- Parse a JSON string and `verifyBreakEven` it. -/
def verifyBreakEvenJson (s : String) : Except String VerifiedBreakEven := do
  let j ← Json.parse s
  let c ← fromJson? (α := BreakEvenLit) j
  verifyBreakEven c

end Englib.Cert
