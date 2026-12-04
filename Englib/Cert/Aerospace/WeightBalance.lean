/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Aerospace.WeightBalance

/-!
# Weight and balance certificates (JSON)

A `weight-balance` certificate claims that a loaded aircraft is within its mass limit and that its
centre of gravity lies between the forward and aft limits.

```json
{ "kind": "weight-balance", "mass": [], "arm": [], "forward": {}, "aft": {}, "maxMass": {} }
```

Units: kg and m from the datum of the flight manual. One mass and one arm per item (empty
aircraft, crew, fuel, baggage). Only one axis; the limits come from the flight manual.

## Main definitions

* `Cert.WeightBalanceLit`, `Cert.VerifiedWeightBalance`, `Cert.verifyWeightBalanceJson`.

## Main statements

* `Cert.VerifiedWeightBalance.within`: **the mass and the centre of gravity are within the limits**.

## Tags

certificate, JSON, weight and balance, centre of gravity
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WeightBalanceLit where
  /-- Must be `"weight-balance"`. -/
  kind : String
  /-- Mass of each item (kg). -/
  mass : Array RatLit
  /-- Arm of each item (m from the datum). -/
  arm : Array RatLit
  /-- Forward limit of the centre of gravity (m). -/
  forward : RatLit
  /-- Aft limit (m). -/
  aft : RatLit
  /-- Largest total mass (kg). -/
  maxMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check. -/
def WeightBalanceOk {n : ℕ} (m x : Fin n → ℚ) (a b M : ℚ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ 0 < WeightBalance.mass m ∧ WeightBalance.mass m ≤ M ∧
    a ≤ WeightBalance.cg m x ∧ WeightBalance.cg m x ≤ b

instance {n : ℕ} (m x : Fin n → ℚ) (a b M : ℚ) : Decidable (WeightBalanceOk m x a b M) := by
  unfold WeightBalanceOk
  infer_instance

/-- A verified weight and balance certificate. -/
structure VerifiedWeightBalance where
  /-- Number of items. -/
  n : ℕ
  /-- Masses. -/
  m : Fin n → ℚ
  /-- Arms. -/
  x : Fin n → ℚ
  /-- Forward limit. -/
  a : ℚ
  /-- Aft limit. -/
  b : ℚ
  /-- Largest mass. -/
  M : ℚ
  /-- **Proof** of the check. -/
  ok : WeightBalanceOk m x a b M

/-- **The mass and the centre of gravity are within the limits.** -/
theorem VerifiedWeightBalance.within (V : VerifiedWeightBalance) :
    WeightBalance.mass V.m ≤ V.M ∧ V.a ≤ WeightBalance.cg V.m V.x ∧
      WeightBalance.cg V.m V.x ≤ V.b :=
  ⟨V.ok.2.2.1, V.ok.2.2.2⟩

/-- Validate a raw `weight-balance` certificate. -/
def verifyWeightBalance (c : WeightBalanceLit) : Except String VerifiedWeightBalance := do
  unless c.kind = "weight-balance" do
    throw s!"kind: expected \"weight-balance\", got \"{c.kind}\""
  let n := c.mass.size
  if n = 0 then throw "mass: no item given"
  checkVector "mass" c.mass n
  checkVector "arm" c.arm n
  checkVector "limits" #[c.forward, c.aft, c.maxMass] 3
  let m : Fin n → ℚ := fun i => vecEntry c.mass i
  let x : Fin n → ℚ := fun i => vecEntry c.arm i
  let a := c.forward.toRat
  let b := c.aft.toRat
  let M := c.maxMass.toRat
  if h : WeightBalanceOk m x a b M then pure ⟨n, m, x, a, b, M, h⟩
  else
    unless decide (∀ i, 0 ≤ m i) do throw "mass: a mass is negative"
    let tot := WeightBalance.mass m
    unless decide (0 < tot) do throw "mass: the total is zero"
    unless decide (tot ≤ M) do
      throw s!"the aircraft weighs {showDec tot 1} kg, more than {showDec M 1} kg"
    let g := WeightBalance.cg m x
    throw s!"the centre of gravity is at {showDec g 3} m, outside {showDec a 3} to \
      {showDec b 3} m"

/-- Parse a JSON string and `verifyWeightBalance` it. -/
def verifyWeightBalanceJson (s : String) : Except String VerifiedWeightBalance := do
  let j ← Json.parse s
  let c ← fromJson? (α := WeightBalanceLit) j
  verifyWeightBalance c

end Englib.Cert
