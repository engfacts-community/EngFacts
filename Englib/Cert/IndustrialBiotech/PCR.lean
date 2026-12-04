/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.IndustrialBiotech.PCR

/-!
# PCR certificates (JSON)

A `pcr` certificate claims that a PCR run gives at least a target number of copies:
`N₀ (1 + e)ⁿ ≥ target` after `n` cycles at efficiency `e`.

```json
{ "kind": "pcr", "initial": {}, "efficiency": {}, "cycles": 0, "target": {} }
```

`efficiency` is a fraction (1 means each cycle doubles). Use the lowest efficiency measured on the
assay: the claim then holds for any higher efficiency.

## Main definitions

* `Cert.PcrLit`, `Cert.VerifiedPcr`, `Cert.verifyPcrJson`.

## Main statements

* `Cert.VerifiedPcr.reaches`: **the target is reached, also with more cycles or a higher
  efficiency**.

## Tags

certificate, JSON, PCR, amplification
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PcrLit where
  /-- Must be `"pcr"`. -/
  kind : String
  /-- Copies at the start. -/
  initial : RatLit
  /-- Efficiency of a cycle (fraction). -/
  efficiency : RatLit
  /-- Number of cycles. -/
  cycles : Nat
  /-- Copies needed. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified PCR certificate. -/
structure VerifiedPcr where
  /-- Copies at the start. -/
  N₀ : ℚ
  /-- Efficiency. -/
  e : ℚ
  /-- Cycles. -/
  n : ℕ
  /-- Target. -/
  target : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ N₀ ∧ 0 ≤ e ∧ target ≤ PCR.copies N₀ e n

/-- **The target is reached, also with more cycles or a higher efficiency.** -/
theorem VerifiedPcr.reaches (V : VerifiedPcr) {e' : ℚ} {m : ℕ} (he : V.e ≤ e') (hm : V.n ≤ m) :
    V.target ≤ PCR.copies V.N₀ e' m :=
  V.ok.2.2.trans ((PCR.copies_mono V.ok.1 V.ok.2.1 hm).trans
    (PCR.copies_eff V.ok.1 V.ok.2.1 he m))

/-- Validate a raw `pcr` certificate. -/
def verifyPcr (c : PcrLit) : Except String VerifiedPcr := do
  unless c.kind = "pcr" do throw s!"kind: expected \"pcr\", got \"{c.kind}\""
  checkVector "data" #[c.initial, c.efficiency, c.target] 3
  let N₀ := c.initial.toRat
  let e := c.efficiency.toRat
  let T := c.target.toRat
  if h : 0 ≤ N₀ ∧ 0 ≤ e ∧ T ≤ PCR.copies N₀ e c.cycles then pure ⟨N₀, e, c.cycles, T, h⟩
  else
    unless decide (0 ≤ N₀ ∧ 0 ≤ e) do throw "initial, efficiency: must not be negative"
    throw s!"after {c.cycles} cycles there are {showDec (PCR.copies N₀ e c.cycles) 0} copies; {
      showDec T 0} are needed"

/-- Parse a JSON string and `verifyPcr` it. -/
def verifyPcrJson (s : String) : Except String VerifiedPcr := do
  let j ← Json.parse s
  let c ← fromJson? (α := PcrLit) j
  verifyPcr c

end Englib.Cert
