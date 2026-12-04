/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Cable.VoltageDrop

/-!
# Cable certificates (JSON)

A `cables` certificate claims that every circuit of a list stays within its voltage-drop limit.

```json
{ "kind": "cables", "resistivity": [], "length": [], "current": [], "area": [], "maxDrop": [] }
```

Units: Ω mm²/m, m, A, mm², V. One entry per circuit (single phase, out and back).

## Main definitions

* `Cert.CablesLit`, `Cert.VerifiedCables`, `Cert.verifyCablesJson`.

## Main statements

* `Cert.VerifiedCables.within`: **every circuit is within its limit**, also for any shorter length
  or smaller current.
* `Cert.VerifiedCables.area_ok`: every section is at least the smallest one allowed.

## Tags

certificate, JSON, cable sizing, voltage drop
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CablesLit where
  /-- Must be `"cables"`. -/
  kind : String
  /-- Resistivity of each conductor at its working temperature (Ω mm²/m). -/
  resistivity : Array RatLit
  /-- Length of each circuit (m). -/
  length : Array RatLit
  /-- Largest current of each circuit (A). -/
  current : Array RatLit
  /-- Section of each conductor (mm²). -/
  area : Array RatLit
  /-- Largest drop allowed for each circuit (V). -/
  maxDrop : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The check of one circuit. -/
def CircuitOk (ρ L I A U : ℚ) : Prop := 0 ≤ ρ ∧ 0 < A ∧ VoltageDrop.drop ρ L I A ≤ U

instance (ρ L I A U : ℚ) : Decidable (CircuitOk ρ L I A U) := by unfold CircuitOk; infer_instance

/-- A verified cables certificate. -/
structure VerifiedCables where
  /-- Number of circuits. -/
  n : ℕ
  /-- Resistivities. -/
  ρ : Fin n → ℚ
  /-- Lengths. -/
  L : Fin n → ℚ
  /-- Currents. -/
  I : Fin n → ℚ
  /-- Sections. -/
  A : Fin n → ℚ
  /-- Limits. -/
  U : Fin n → ℚ
  /-- **Proof** of the check. -/
  ok : ∀ i, CircuitOk (ρ i) (L i) (I i) (A i) (U i)

/-- **Every circuit is within its limit**, also for any shorter length or smaller current. -/
theorem VerifiedCables.within (V : VerifiedCables) (i : Fin V.n) {L I : ℚ} (hL : 0 ≤ L)
    (hI : 0 ≤ I) (hL' : L ≤ V.L i) (hI' : I ≤ V.I i) :
    VoltageDrop.drop (V.ρ i) L I (V.A i) ≤ V.U i := by
  obtain ⟨hρ, hA, h⟩ := V.ok i
  refine le_trans ?_ h
  unfold VoltageDrop.drop
  apply div_le_div_of_nonneg_right _ hA.le
  have := mul_le_mul hL' hI' hI (hL.trans hL')
  nlinarith [mul_le_mul_of_nonneg_right this hρ]

/-- Every section is at least the smallest one allowed. -/
theorem VerifiedCables.area_ok (V : VerifiedCables) (i : Fin V.n) (hU : 0 < V.U i) :
    VoltageDrop.minSection (V.ρ i) (V.L i) (V.I i) (V.U i) ≤ V.A i :=
  (VoltageDrop.drop_le_iff (V.ok i).2.1 hU).1 (V.ok i).2.2

/-- Validate a raw `cables` certificate. -/
def verifyCables (c : CablesLit) : Except String VerifiedCables := do
  unless c.kind = "cables" do throw s!"kind: expected \"cables\", got \"{c.kind}\""
  let n := c.length.size
  if n = 0 then throw "length: no circuit given"
  checkVector "resistivity" c.resistivity n
  checkVector "length" c.length n
  checkVector "current" c.current n
  checkVector "area" c.area n
  checkVector "maxDrop" c.maxDrop n
  let ρ : Fin n → ℚ := fun i => vecEntry c.resistivity i
  let L : Fin n → ℚ := fun i => vecEntry c.length i
  let I : Fin n → ℚ := fun i => vecEntry c.current i
  let A : Fin n → ℚ := fun i => vecEntry c.area i
  let U : Fin n → ℚ := fun i => vecEntry c.maxDrop i
  if h : ∀ i, CircuitOk (ρ i) (L i) (I i) (A i) (U i) then pure ⟨n, ρ, L, I, A, U, h⟩
  else
    for i in List.finRange n do
      unless decide (0 ≤ ρ i ∧ 0 < A i) do
        throw s!"circuit {i.val + 1}: the resistivity must not be negative and the section must \
          be positive"
      unless decide (VoltageDrop.drop (ρ i) (L i) (I i) (A i) ≤ U i) do
        let need := VoltageDrop.minSection (ρ i) (L i) (I i) (U i)
        let d := VoltageDrop.drop (ρ i) (L i) (I i) (A i)
        throw s!"circuit {i.val + 1}: the drop is {showDec d 2} V, \
          above the limit of {showDec (U i) 2} V; the section must be at least \
          {showDecUp need 2} mm²"
    throw "a circuit fails the check"

/-- Parse a JSON string and `verifyCables` it. -/
def verifyCablesJson (s : String) : Except String VerifiedCables := do
  let j ← Json.parse s
  let c ← fromJson? (α := CablesLit) j
  verifyCables c

end Englib.Cert
