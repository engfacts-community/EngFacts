/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Environmental.Runoff

/-!
# Runoff certificates (JSON)

A `runoff` certificate claims that the area-weighted runoff coefficient of a site is at most a
limit (for example the one a drainage rule sets for new building).

```json
{ "kind": "runoff", "coefficient": [], "area": [], "limit": {} }
```

One `coefficient` and one `area` (m², or any unit) per surface. The coefficients and the limit
come from the method or the rule followed.

## Main definitions

* `Cert.RunoffLit`, `Cert.VerifiedRunoff`, `Cert.verifyRunoffJson`.

## Main statements

* `Cert.VerifiedRunoff.within`: **the composite coefficient is at most the limit**.

## Tags

certificate, JSON, stormwater, runoff coefficient
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RunoffLit where
  /-- Must be `"runoff"`. -/
  kind : String
  /-- Runoff coefficient of each surface. -/
  coefficient : Array RatLit
  /-- Area of each surface. -/
  area : Array RatLit
  /-- Largest composite coefficient allowed. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified runoff certificate. -/
structure VerifiedRunoff where
  /-- Number of surfaces. -/
  n : ℕ
  /-- Coefficients. -/
  C : Fin n → ℚ
  /-- Areas. -/
  A : Fin n → ℚ
  /-- Limit. -/
  limit : ℚ
  /-- **Proof** of the check. -/
  ok : (∀ j, 0 ≤ A j) ∧ 0 < ∑ j, A j ∧ Runoff.composite C A ≤ limit

/-- **The composite coefficient is at most the limit.** -/
theorem VerifiedRunoff.within (V : VerifiedRunoff) : Runoff.composite V.C V.A ≤ V.limit :=
  V.ok.2.2

/-- Validate a raw `runoff` certificate. -/
def verifyRunoff (c : RunoffLit) : Except String VerifiedRunoff := do
  unless c.kind = "runoff" do throw s!"kind: expected \"runoff\", got \"{c.kind}\""
  let n := c.area.size
  if n = 0 then throw "area: no surface given"
  checkVector "coefficient" c.coefficient n
  checkVector "area" c.area n
  checkVector "limit" #[c.limit] 1
  let C : Fin n → ℚ := fun i => vecEntry c.coefficient i
  let A : Fin n → ℚ := fun i => vecEntry c.area i
  let L := c.limit.toRat
  if h : (∀ j, 0 ≤ A j) ∧ 0 < ∑ j, A j ∧ Runoff.composite C A ≤ L then pure ⟨n, C, A, L, h⟩
  else
    unless decide ((∀ j, 0 ≤ A j) ∧ 0 < ∑ j, A j) do
      throw "area: must not be negative, and the total must be positive"
    throw s!"the composite coefficient is {showDecUp (Runoff.composite C A) 3}; the limit is {
      showDec L 3}"

/-- Parse a JSON string and `verifyRunoff` it. -/
def verifyRunoffJson (s : String) : Except String VerifiedRunoff := do
  let j ← Json.parse s
  let c ← fromJson? (α := RunoffLit) j
  verifyRunoff c

end Englib.Cert
