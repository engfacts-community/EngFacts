/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Materials.Fracture

/-!
# Crack certificates (JSON)

A `crack` certificate claims that a crack in a part stays below the size at which it would grow
suddenly (linear elastic fracture mechanics): `Y σ √(π a) ≤ K_IC`.

```json
{ "kind": "crack", "shape": {}, "stress": {}, "size": {}, "toughness": {} }
```

Units: no unit, MPa, m, MPa √m. `size` is the largest crack depth that inspection could miss,
`toughness` the fracture toughness `K_IC` of the material. The check uses an upper bound of `π`, so
it is slightly on the safe side. Fatigue growth, plasticity at the crack tip and thin sheets are not
covered.

## Main definitions

* `Cert.CrackLit`, `Cert.VerifiedCrack`, `Cert.verifyCrackJson`.

## Main statements

* `Cert.VerifiedCrack.intensity_le`: **the stress intensity is at most the toughness**, also for any
  smaller stress or crack.

## Tags

certificate, JSON, fracture mechanics, crack, toughness
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CrackLit where
  /-- Must be `"crack"`. -/
  kind : String
  /-- Shape factor `Y` (about 1.12 for a small edge crack). -/
  shape : RatLit
  /-- Largest stress across the crack (MPa). -/
  stress : RatLit
  /-- Largest crack depth (m). -/
  size : RatLit
  /-- Fracture toughness (MPa √m). -/
  toughness : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified crack certificate. -/
structure VerifiedCrack where
  /-- The crack. -/
  c : Fracture.Crack
  /-- **Proof** of the check. -/
  ok : c.Check

/-- **The stress intensity is at most the toughness**, also for any smaller stress or crack. -/
theorem VerifiedCrack.intensity_le (V : VerifiedCrack) {s a : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ V.c.stress) (ha0 : 0 ≤ a) (ha : a ≤ V.c.size) :
    V.c.shape * s * √(Real.pi * a) ≤ V.c.toughness :=
  Fracture.Crack.intensity_le V.ok hs0 hs ha0 ha

/-- Validate a raw `crack` certificate. -/
def verifyCrack (c : CrackLit) : Except String VerifiedCrack := do
  unless c.kind = "crack" do throw s!"kind: expected \"crack\", got \"{c.kind}\""
  checkVector "data" #[c.shape, c.stress, c.size, c.toughness] 4
  let k : Fracture.Crack := ⟨c.shape.toRat, c.stress.toRat, c.size.toRat, c.toughness.toRat⟩
  if h : k.Check then pure ⟨k, h⟩
  else
    unless decide (0 ≤ k.shape ∧ 0 ≤ k.stress ∧ 0 ≤ k.size ∧ 0 ≤ k.toughness) do
      throw "shape, stress, size, toughness: must not be negative"
    let crit := k.toughness ^ 2 / (k.shape ^ 2 * k.stress ^ 2 * Fracture.piUpper)
    throw s!"a crack of {showDec (1000 * k.size) 2} mm may grow suddenly; at this stress the \
      crack must stay below {showDec (1000 * crit) 2} mm"

/-- Parse a JSON string and `verifyCrack` it. -/
def verifyCrackJson (s : String) : Except String VerifiedCrack := do
  let j ← Json.parse s
  let c ← fromJson? (α := CrackLit) j
  verifyCrack c

end Englib.Cert
