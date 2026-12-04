/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electronics.Divider

/-!
# Divider certificates (JSON)

A `divider` certificate claims that the output of a voltage divider stays in a window for every
value of the two resistors within their tolerances (worst case).

```json
{ "kind": "divider", "supply": {}, "r1Low": {}, "r1High": {}, "r2Low": {}, "r2High": {},
  "low": {}, "high": {} }
```

Units: V and Ω. `r1Low` to `r1High` and `r2Low` to `r2High` are the ranges of the resistors.

## Main definitions

* `Cert.DividerLit`, `Cert.VerifiedDivider`, `Cert.verifyDividerJson`.

## Main statements

* `Cert.VerifiedDivider.within`: **for any resistances in their ranges, the output is in the
  window**.

## Tags

certificate, JSON, voltage divider, tolerance, worst case
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DividerLit where
  /-- Must be `"divider"`. -/
  kind : String
  /-- Supply (V). -/
  supply : RatLit
  /-- Lowest top resistor (Ω). -/
  r1Low : RatLit
  /-- Highest top resistor (Ω). -/
  r1High : RatLit
  /-- Lowest bottom resistor (Ω). -/
  r2Low : RatLit
  /-- Highest bottom resistor (Ω). -/
  r2High : RatLit
  /-- Lowest output allowed (V). -/
  low : RatLit
  /-- Highest output allowed (V). -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `divider` certificate. -/
structure VerifiedDivider where
  /-- Supply (V). -/
  Vs : ℚ
  /-- Lowest top resistor (Ω). -/
  a₁ : ℚ
  /-- Highest top resistor (Ω). -/
  b₁ : ℚ
  /-- Lowest bottom resistor (Ω). -/
  a₂ : ℚ
  /-- Highest bottom resistor (Ω). -/
  b₂ : ℚ
  /-- Lowest output allowed (V). -/
  lo : ℚ
  /-- Highest output allowed (V). -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂ ∧ lo ≤ Divider.out Vs b₁ a₂ ∧ Divider.out Vs a₁ b₂ ≤ hi

/-- **For any resistances in their ranges, the output is in the window.** -/
theorem VerifiedDivider.within (V : VerifiedDivider) {R₁ R₂ : ℚ} (h₁ : V.a₁ ≤ R₁) (h₁' : R₁ ≤ V.b₁)
    (h₂ : V.a₂ ≤ R₂) (h₂' : R₂ ≤ V.b₂) :
    V.lo ≤ Divider.out V.Vs R₁ R₂ ∧ Divider.out V.Vs R₁ R₂ ≤ V.hi := by
  obtain ⟨l, u⟩ := Divider.out_bounds V.ok.1 V.ok.2.1 h₁ h₁' V.ok.2.2.1 h₂ h₂'
  exact ⟨V.ok.2.2.2.1.trans l, u.trans V.ok.2.2.2.2⟩

/-- Validate a raw `divider` certificate. -/
def verifyDivider (c : DividerLit) : Except String VerifiedDivider := do
  unless c.kind = "divider" do throw s!"kind: expected \"divider\", got \"{c.kind}\""
  checkVector "data" #[c.supply, c.r1Low, c.r1High, c.r2Low, c.r2High, c.low, c.high] 7
  let Vs := c.supply.toRat
  let a₁ := c.r1Low.toRat
  let b₁ := c.r1High.toRat
  let a₂ := c.r2Low.toRat
  let b₂ := c.r2High.toRat
  let lo := c.low.toRat
  let hi := c.high.toRat
  if h : 0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂ ∧ lo ≤ Divider.out Vs b₁ a₂ ∧ Divider.out Vs a₁ b₂ ≤ hi then
    pure ⟨Vs, a₁, b₁, a₂, b₂, lo, hi, h⟩
  else
    unless decide (0 ≤ Vs ∧ 0 < a₁ ∧ 0 < a₂) do
      throw "supply must not be negative, resistances must be positive"
    throw s!"the output ranges from {showDec (Divider.out Vs b₁ a₂) 3} V to {
      showDecUp (Divider.out Vs a₁ b₂) 3} V; the window is {showDec lo 3} V to {showDec hi 3} V"

/-- Parse a JSON string and `verifyDivider` it. -/
def verifyDividerJson (s : String) : Except String VerifiedDivider := do
  let j ← Json.parse s
  let c ← fromJson? (α := DividerLit) j
  verifyDivider c

end Englib.Cert
