/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Building.Quantities

/-!
# Bill certificates (JSON)

A `bill` certificate claims that a bill of quantities stays within a budget.

```json
{ "kind": "bill", "quantity": {}, "price": {}, "budget": {} }
```

## Main definitions

* `Cert.BillLit`, `Cert.VerifiedBill`, `Cert.verifyBillJson`.

## Main statements

* `Cert.VerifiedBill.within`: what is proved.

## Implementation notes

Cost is quantity times price for each item.

## Tags

certificate, JSON, bill of quantities
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BillLit where
  /-- Must be `"bill"`. -/
  kind : String
  /-- Largest quantity of each item. -/
  quantity : Array RatLit
  /-- Largest price of each item. -/
  price : Array RatLit
  /-- Budget. -/
  budget : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified bill certificate. -/
structure VerifiedBill where
  /-- Number of items. -/
  n : ℕ
  /-- The bill. -/
  data : Quantities.Bill n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **Any quantities and prices up to the largest ones stay in the budget.** -/
theorem VerifiedBill.within (V : VerifiedBill) {q p : Fin V.n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i, q i ≤ V.data.quantity i) (hP : ∀ i, p i ≤ V.data.price i) :
    Quantities.cost q p ≤ V.data.budget :=
  Quantities.Bill.ok V.ok hq hp hQ hP

/-- Validate a raw `bill` certificate. -/
def verifyBill (c : BillLit) : Except String VerifiedBill := do
  unless c.kind = "bill" do throw s!"kind: expected \"bill\", got \"{c.kind}\""
  let n := c.quantity.size
  checkVector "quantity" c.quantity n
  checkVector "price" c.price n
  checkVector "budget" #[c.budget] 1
  let p : Quantities.Bill n :=
    ⟨fun i => vecEntry c.quantity i, fun i => vecEntry c.price i, c.budget.toRat⟩
  if h : p.Check then pure ⟨n, p, h⟩
  else
    unless decide (∀ i, 0 ≤ p.price i) do throw "price: a price is negative"
    throw s!"the bill may cost {Quantities.cost p.quantity p.price}, more than {p.budget}"

/-- Parse a JSON string and `verifyBill` it. -/
def verifyBillJson (s : String) : Except String VerifiedBill := do
  let j ← Json.parse s
  let c ← fromJson? (α := BillLit) j
  verifyBill c

end Englib.Cert
