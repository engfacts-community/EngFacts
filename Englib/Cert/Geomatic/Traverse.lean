/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Geomatic.Traverse

/-!
# Traverse certificates (JSON)

A `traverse` certificate claims that the corrected legs of a closed traverse are those of the
Bowditch (compass) rule. Then the corrected traverse closes exactly.

```json
{ "kind": "traverse", "legs": [], "lengths": [], "corrected": [] }
```

Units: m. Give the eastings and the northings in two certificates. `legs` are the measured
components, `lengths` the lengths of the legs, `corrected` the values the program computed.

## Main definitions

* `Cert.TraverseLit`, `Cert.VerifiedTraverse`, `Cert.verifyTraverseJson`.

## Main statements

* `Cert.VerifiedTraverse.closes`: **the corrected legs sum to zero**.

## Tags

certificate, JSON, surveying, traverse, Bowditch rule
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TraverseLit where
  /-- Must be `"traverse"`. -/
  kind : String
  /-- Measured components of the legs (m). -/
  legs : Array RatLit
  /-- Lengths of the legs (m). -/
  lengths : Array RatLit
  /-- Corrected components claimed (m). -/
  corrected : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified traverse certificate. -/
structure VerifiedTraverse where
  /-- Number of legs. -/
  n : ℕ
  /-- Measured components. -/
  d : Fin n → ℚ
  /-- Lengths. -/
  l : Fin n → ℚ
  /-- Corrected components. -/
  c : Fin n → ℚ
  /-- **Proof** of the check. -/
  ok : (∀ i, 0 < l i) ∧ ∑ j, l j ≠ 0 ∧ ∀ i, c i = Traverse.corrected d l i

/-- **The corrected legs sum to zero.** -/
theorem VerifiedTraverse.closes (V : VerifiedTraverse) : ∑ i, V.c i = 0 := by
  have h : V.c = Traverse.corrected V.d V.l := funext V.ok.2.2
  rw [h]
  exact Traverse.closes V.ok.2.1

/-- Validate a raw `traverse` certificate. -/
def verifyTraverse (c : TraverseLit) : Except String VerifiedTraverse := do
  unless c.kind = "traverse" do throw s!"kind: expected \"traverse\", got \"{c.kind}\""
  let n := c.legs.size
  if n = 0 then throw "legs: no leg given"
  checkVector "legs" c.legs n
  checkVector "lengths" c.lengths n
  checkVector "corrected" c.corrected n
  let d : Fin n → ℚ := fun i => vecEntry c.legs i
  let l : Fin n → ℚ := fun i => vecEntry c.lengths i
  let x : Fin n → ℚ := fun i => vecEntry c.corrected i
  if h : (∀ i, 0 < l i) ∧ ∑ j, l j ≠ 0 ∧ ∀ i, x i = Traverse.corrected d l i then
    pure ⟨n, d, l, x, h⟩
  else
    for i in List.finRange n do
      unless decide (0 < l i) do throw s!"leg {i.val + 1}: the length must be positive"
    for i in List.finRange n do
      unless decide (x i = Traverse.corrected d l i) do
        throw s!"leg {i.val + 1}: corrected value {showDec (x i) 4} m, the rule gives {
          showDec (Traverse.corrected d l i) 4} m"
    throw "the traverse fails the check"

/-- Parse a JSON string and `verifyTraverse` it. -/
def verifyTraverseJson (s : String) : Except String VerifiedTraverse := do
  let j ← Json.parse s
  let c ← fromJson? (α := TraverseLit) j
  verifyTraverse c

end Englib.Cert
