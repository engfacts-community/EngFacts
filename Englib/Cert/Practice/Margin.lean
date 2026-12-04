/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Practice.Margin

/-!
# Capacity certificates (JSON)

A `capacity` certificate claims that every item of a list (a beam, a fuse, a pump, a server)
carries its demand: demand at most capacity.

```json
{ "kind": "capacity", "capacity": [], "demand": [] }
```

Any unit, the same for the capacity and the demand of one item. Safety factors, if any, must
already be in the numbers.

## Main definitions

* `Cert.CapacityLit`, `Cert.VerifiedCapacity`, `Cert.verifyCapacityJson`.

## Main statements

* `Cert.VerifiedCapacity.within`: **every utilization is at most 1** and every margin is not
  negative.

## Tags

certificate, JSON, capacity, demand, utilization, margin
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CapacityLit where
  /-- Must be `"capacity"`. -/
  kind : String
  /-- Capacity of each item. -/
  capacity : Array RatLit
  /-- Demand on each item. -/
  demand : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified capacity certificate. -/
structure VerifiedCapacity where
  /-- Number of items. -/
  n : ℕ
  /-- Capacities. -/
  C : Fin n → ℚ
  /-- Demands. -/
  D : Fin n → ℚ
  /-- **Proof** of the check. -/
  ok : ∀ i, 0 < C i ∧ 0 < D i ∧ D i ≤ C i

/-- **Every utilization is at most 1 and every margin is not negative.** -/
theorem VerifiedCapacity.within (V : VerifiedCapacity) (i : Fin V.n) :
    Margin.utilization (V.C i) (V.D i) ≤ 1 ∧ 0 ≤ Margin.margin (V.C i) (V.D i) :=
  ⟨(Margin.utilization_le_one_iff (V.ok i).1).2 (V.ok i).2.2,
    (Margin.margin_nonneg_iff (V.ok i).2.1).2 (V.ok i).2.2⟩

/-- Validate a raw `capacity` certificate. -/
def verifyCapacity (c : CapacityLit) : Except String VerifiedCapacity := do
  unless c.kind = "capacity" do throw s!"kind: expected \"capacity\", got \"{c.kind}\""
  let n := c.capacity.size
  if n = 0 then throw "capacity: no item given"
  checkVector "capacity" c.capacity n
  checkVector "demand" c.demand n
  let C : Fin n → ℚ := fun i => vecEntry c.capacity i
  let D : Fin n → ℚ := fun i => vecEntry c.demand i
  if h : ∀ i, 0 < C i ∧ 0 < D i ∧ D i ≤ C i then pure ⟨n, C, D, h⟩
  else
    for i in List.finRange n do
      unless decide (0 < C i ∧ 0 < D i) do
        throw s!"item {i.val + 1}: capacity and demand must be positive"
      unless decide (D i ≤ C i) do
        throw s!"item {i.val + 1}: the demand is {showDec (100 * (D i / C i)) 1} % of the capacity"
    throw "an item fails the check"

/-- Parse a JSON string and `verifyCapacity` it. -/
def verifyCapacityJson (s : String) : Except String VerifiedCapacity := do
  let j ← Json.parse s
  let c ← fromJson? (α := CapacityLit) j
  verifyCapacity c

end Englib.Cert
