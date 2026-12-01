/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Civil.Truss.Equilibrium
import EngFacts.Civil.Truss.Strength

/-!
# Truss design certificates (equilibrium, strength, buckling)

A `truss-design` certificate is a `truss-equilibrium` certificate (geometry,
force densities, loads, supports, reactions) plus, for every member, its
section and material properties, and a buckling safety factor:

```json
{ "kind": "truss-design", "dim": 2, "coords": ..., "elements": ...,
  "loads": ..., "supports": ..., "reactions": ...,
  "members": [{"area": {...}, "allowableStress": {...},
               "youngModulus": {...}, "secondMoment": {...}}, ...],
  "bucklingFactor": {...} }
```

The checker verifies equilibrium (as for `truss-equilibrium`), then the
strength check of every member and the Euler buckling check of every member
in compression (`TrussSolution.DesignOK`).

## Main definitions

* `Cert.MemberLit`, `Cert.DesignLit`: the extra raw fields.
* `Cert.VerifiedDesign`: a `VerifiedTruss` with member properties and a
  **proof** of `TrussSolution.DesignOK`.
* `Cert.verifyDesignJson`.

## Main statements

* `Cert.VerifiedDesign.strength`: `|N| ≤ A σ_allow` for every member.
* `Cert.VerifiedDesign.buckling`: `|N| ≤ π² E I / (γ L²)` for every member
  in compression.

## Tags

certificate, truss design, strength, buckling, JSON
-/

open Lean

namespace EngFacts.Cert

/-- Section and material properties of one member (raw). -/
structure MemberLit where
  /-- Cross-section area `A`. -/
  area : RatLit
  /-- Allowable axial stress `σ_allow`. -/
  allowableStress : RatLit
  /-- Young's modulus `E`. -/
  youngModulus : RatLit
  /-- Second moment of area `I` about the weak axis. -/
  secondMoment : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- The design-specific fields of a `truss-design` certificate (raw). -/
structure DesignLit where
  /-- Must be `"truss-design"`. -/
  kind : String
  /-- One entry per element, in element order. -/
  members : Array MemberLit
  /-- Safety factor `γ > 0` on the Euler load. -/
  bucklingFactor : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified design: equilibrium plus member checks. -/
structure VerifiedDesign where
  /-- The verified equilibrium state. -/
  truss : VerifiedTruss
  /-- Member properties. -/
  props : Fin truss.mesh.numElements → MemberProps ℚ
  /-- Buckling safety factor. -/
  gamma : ℚ
  /-- **Proof** that every member passes its checks. -/
  ok : truss.sol.DesignOK props gamma

/-- Every member of a verified design satisfies `|N| ≤ A σ_allow`, with the
axial force `N = q · L`, `L = √ℓ²`. -/
theorem VerifiedDesign.strength (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      (((V.props j).area * (V.props j).allowStress : ℚ) : ℝ) :=
  V.ok.strength j

/-- Every compressed member of a verified design satisfies
`|N| ≤ π² E I / (γ L²)`. -/
theorem VerifiedDesign.buckling (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements)
    (hq : V.truss.sol.q j < 0) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      Real.pi ^ 2 * ((((V.props j).young * (V.props j).inertia : ℚ)) : ℝ) /
        ((V.gamma : ℝ) * (V.truss.mesh.sqLength (V.truss.mesh.elem j) : ℝ)) :=
  V.ok.buckling j hq

section Parse

/-- Parse a JSON string and verify equilibrium, strength and buckling. -/
def verifyDesignJson (s : String) : Except String VerifiedDesign := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrussCert) j
  let dl ← fromJson? (α := DesignLit) j
  unless dl.kind = "truss-design" do
    throw s!"kind: expected \"truss-design\", got \"{dl.kind}\""
  let V ← verify c
  let m := V.mesh.numElements
  unless dl.members.size = m do
    throw s!"members: expected {m} entries (one per element), got {dl.members.size}"
  for (ml, j) in dl.members.toList.zip (List.range m) do
    for (r, name) in [(ml.area, "area"), (ml.allowableStress, "allowableStress"),
        (ml.youngModulus, "youngModulus"), (ml.secondMoment, "secondMoment")] do
      if r.den = 0 then throw s!"members[{j}].{name}: zero denominator"
      unless decide (0 < r.toRat) do throw s!"members[{j}].{name} must be > 0"
  if dl.bucklingFactor.den = 0 then throw "bucklingFactor: zero denominator"
  let γ := dl.bucklingFactor.toRat
  unless decide (0 < γ) do throw "bucklingFactor must be > 0"
  let props : Fin m → MemberProps ℚ := fun j =>
    let ml := dl.members.getD j default
    ⟨ml.area.toRat, ml.allowableStress.toRat, ml.youngModulus.toRat, ml.secondMoment.toRat⟩
  -- specific diagnostics first
  if let some j := (List.finRange m).find? fun j =>
      ¬ V.mesh.StrengthOK (props j) (V.mesh.elem j) (V.sol.q j) then
    throw s!"members[{j}]: strength check fails (axial force exceeds area × allowableStress)"
  if let some j := (List.finRange m).find? fun j =>
      ¬ V.mesh.BucklingOK (props j) γ (V.mesh.elem j) (V.sol.q j) then
    throw s!"members[{j}]: Euler buckling check fails (compression exceeds \
      9.869·E·I / (bucklingFactor · L²))"
  if h : V.sol.DesignOK props γ then pure ⟨V, props, γ, h⟩
  else throw "certificate invalid"

end Parse

end EngFacts.Cert
