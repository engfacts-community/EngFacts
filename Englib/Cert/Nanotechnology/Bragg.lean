/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Nanotechnology.Bragg

/-!
# Bragg mirror certificates (JSON)

A `bragg` certificate claims that every layer of a mirror is a quarter-wave layer for a design
wavelength: thickness `w / (4 n)`, so that its optical thickness `n × thickness` is `w / 4`.

```json
{ "kind": "bragg", "wavelength": {}, "index": [], "thickness": [] }
```

Units: nm for the wavelength and the thicknesses; the refractive indices at that wavelength.

## Main definitions

* `Cert.BraggLit`, `Cert.VerifiedBragg`, `Cert.verifyBraggJson`.

## Main statements

* `Cert.VerifiedBragg.quarter_wave`: **every layer has optical thickness `w / 4`**.

## Tags

certificate, JSON, Bragg mirror, thin film, quarter wave
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BraggLit where
  /-- Must be `"bragg"`. -/
  kind : String
  /-- Design wavelength (nm). -/
  wavelength : RatLit
  /-- Refractive index of each layer. -/
  index : Array RatLit
  /-- Thickness of each layer (nm). -/
  thickness : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Bragg mirror certificate. -/
structure VerifiedBragg where
  /-- Number of layers. -/
  k : ℕ
  /-- Wavelength. -/
  w : ℚ
  /-- Indices. -/
  n : Fin k → ℚ
  /-- Thicknesses. -/
  t : Fin k → ℚ
  /-- **Proof** of the check. -/
  ok : 0 < w ∧ ∀ i, 0 < n i ∧ t i = Bragg.thickness w (n i)

/-- **Every layer has optical thickness `w / 4`.** -/
theorem VerifiedBragg.quarter_wave (V : VerifiedBragg) (i : Fin V.k) : V.n i * V.t i = V.w / 4 := by
  rw [(V.ok.2 i).2]
  exact Bragg.optical V.w (V.ok.2 i).1.ne'

/-- Validate a raw `bragg` certificate. -/
def verifyBragg (c : BraggLit) : Except String VerifiedBragg := do
  unless c.kind = "bragg" do throw s!"kind: expected \"bragg\", got \"{c.kind}\""
  let k := c.index.size
  if k = 0 then throw "index: no layer given"
  checkVector "wavelength" #[c.wavelength] 1
  checkVector "index" c.index k
  checkVector "thickness" c.thickness k
  let w := c.wavelength.toRat
  let n : Fin k → ℚ := fun i => vecEntry c.index i
  let t : Fin k → ℚ := fun i => vecEntry c.thickness i
  if h : 0 < w ∧ ∀ i, 0 < n i ∧ t i = Bragg.thickness w (n i) then pure ⟨k, w, n, t, h⟩
  else
    unless decide (0 < w) do throw "wavelength: must be positive"
    for i in List.finRange k do
      unless decide (0 < n i) do throw s!"layer {i.val + 1}: the index must be positive"
      unless decide (t i = Bragg.thickness w (n i)) do
        throw s!"layer {i.val + 1}: thickness {showDec (t i) 3} nm, a quarter wave is {
          showDec (Bragg.thickness w (n i)) 3} nm"
    throw "a layer fails the check"

/-- Parse a JSON string and `verifyBragg` it. -/
def verifyBraggJson (s : String) : Except String VerifiedBragg := do
  let j ← Json.parse s
  let c ← fromJson? (α := BraggLit) j
  verifyBragg c

end Englib.Cert
