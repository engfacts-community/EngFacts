/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Nanotechnology.AtomicLayer

/-!
# Atomic layer deposition certificates (JSON)

An `ald` certificate claims that a number of deposition cycles grows a film at least as thick as a
target.

```json
{ "kind": "ald", "target": {}, "growth": {}, "cycles": 100 }
```

Units: nm and nm per cycle. The growth per cycle comes from the process (steady growth).

## Main definitions

* `Cert.AldLit`, `Cert.VerifiedAld`, `Cert.verifyAldJson`.

## Main statements

* `Cert.VerifiedAld.reaches`: **the film is at least the target**.
* `Cert.VerifiedAld.least_le`: the recipe uses at least the fewest cycles that work.

## Tags

certificate, JSON, atomic layer deposition, thin film
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AldLit where
  /-- Must be `"ald"`. -/
  kind : String
  /-- Thickness wanted (nm). -/
  target : RatLit
  /-- Growth per cycle (nm). -/
  growth : RatLit
  /-- Number of cycles. -/
  cycles : Nat
  deriving FromJson, ToJson, Repr

/-- A verified ALD certificate. -/
structure VerifiedAld where
  /-- Target. -/
  t : ℚ
  /-- Growth per cycle. -/
  g : ℚ
  /-- Cycles. -/
  n : ℕ
  /-- **Proof** of the check. -/
  ok : 0 < g ∧ t ≤ n * g

/-- **The film is at least the target.** -/
theorem VerifiedAld.reaches (V : VerifiedAld) : V.t ≤ V.n * V.g := V.ok.2

/-- The recipe uses at least the fewest cycles that work. -/
theorem VerifiedAld.least_le (V : VerifiedAld) : AtomicLayer.cycles V.t V.g ≤ V.n :=
  AtomicLayer.cycles_least V.ok.1 V.ok.2

/-- Validate a raw `ald` certificate. -/
def verifyAld (c : AldLit) : Except String VerifiedAld := do
  unless c.kind = "ald" do throw s!"kind: expected \"ald\", got \"{c.kind}\""
  checkVector "data" #[c.target, c.growth] 2
  let t := c.target.toRat
  let g := c.growth.toRat
  let n := c.cycles
  if h : 0 < g ∧ t ≤ n * g then pure ⟨t, g, n, h⟩
  else
    unless decide (0 < g) do throw "growth: must be positive"
    throw s!"{n} cycles grow {showDec (n * g) 2} nm, less than {showDec t 2} nm; \
      {AtomicLayer.cycles t g} cycles are needed"

/-- Parse a JSON string and `verifyAld` it. -/
def verifyAldJson (s : String) : Except String VerifiedAld := do
  let j ← Json.parse s
  let c ← fromJson? (α := AldLit) j
  verifyAld c

end Englib.Cert
