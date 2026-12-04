/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Environmental.Recycling

/-!
# Recycling certificates (JSON)

A `recycling` certificate claims that several waste streams together reach a recycling target.

```json
{ "kind": "recycling", "recycled": [], "generated": [], "target": {} }
```

One `recycled` and one `generated` mass per stream (t, or any unit); `target` as a fraction.

## Main definitions

* `Cert.RecyclingLit`, `Cert.VerifiedRecycling`, `Cert.verifyRecyclingJson`.

## Main statements

* `Cert.VerifiedRecycling.reaches`: **the total recycled is at least `target × total generated`**.

## Tags

certificate, JSON, recycling, waste
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RecyclingLit where
  /-- Must be `"recycling"`. -/
  kind : String
  /-- Recycled mass of each stream. -/
  recycled : Array RatLit
  /-- Generated mass of each stream. -/
  generated : Array RatLit
  /-- Target rate (fraction). -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `recycling` certificate. -/
structure VerifiedRecycling where
  /-- Number of streams. -/
  n : ℕ
  /-- Recycled masses. -/
  r : Fin n → ℚ
  /-- Generated masses. -/
  g : Fin n → ℚ
  /-- Target. -/
  t : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < ∑ i, g i ∧ t ≤ Recycling.rate (∑ i, r i) (∑ i, g i)

/-- **The total recycled is at least `target × total generated`.** -/
theorem VerifiedRecycling.reaches (V : VerifiedRecycling) : V.t * ∑ i, V.g i ≤ ∑ i, V.r i := by
  have h := V.ok.2
  unfold Recycling.rate at h
  exact (le_div_iff₀ V.ok.1).1 h

/-- Validate a raw `recycling` certificate. -/
def verifyRecycling (c : RecyclingLit) : Except String VerifiedRecycling := do
  unless c.kind = "recycling" do throw s!"kind: expected \"recycling\", got \"{c.kind}\""
  let n := c.generated.size
  if n = 0 then throw "generated: no stream given"
  checkVector "recycled" c.recycled n
  checkVector "generated" c.generated n
  checkVector "target" #[c.target] 1
  let r : Fin n → ℚ := fun i => vecEntry c.recycled i
  let g : Fin n → ℚ := fun i => vecEntry c.generated i
  let t := c.target.toRat
  if h : 0 < ∑ i, g i ∧ t ≤ Recycling.rate (∑ i, r i) (∑ i, g i) then pure ⟨n, r, g, t, h⟩
  else
    unless decide (0 < ∑ i, g i) do throw "generated: the total must be positive"
    let rate := Recycling.rate (∑ i, r i) (∑ i, g i)
    throw s!"the recycling rate is {showDec rate 3}; the target is {showDec t 3}"

/-- Parse a JSON string and `verifyRecycling` it. -/
def verifyRecyclingJson (s : String) : Except String VerifiedRecycling := do
  let j ← Json.parse s
  let c ← fromJson? (α := RecyclingLit) j
  verifyRecycling c

end Englib.Cert
