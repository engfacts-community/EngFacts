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
section and material properties, and the laws to check, by name and version,
with all their parameters:

```json
{ "kind": "truss-design", "dim": 2, "coords": ..., "elements": ...,
  "loads": ..., "supports": ..., "reactions": ...,
  "members": [{"area": {...}, "allowableStress": {...},
               "yieldStress": {...}, "youngModulus": {...},
               "secondMoment": {...}}, ...],
  "strengthLaw": {"name": "allowable-stress", "version": 1},
  "bucklingLaw": {"name": "euler", "version": 1},
  "bucklingFactor": {...}, "effectiveLengthFactor": {...}, "piSqLower": {...} }
```

The checker verifies equilibrium (as for `truss-equilibrium`), then the
strength check of every member and the chosen buckling check of every member
in compression (`TrussSolution.DesignOK`).

## Main definitions

* `Cert.MemberLit`, `Cert.DesignLit`: the extra raw fields.
* `Cert.VerifiedDesign`: a `VerifiedTruss` with member properties and a
  **proof** of `TrussSolution.DesignOK`.
* `Cert.verifyDesignJson`.

## Main statements

* `Cert.VerifiedDesign.strength`: `|N| ≤ A σ_allow` for every member.
* `Cert.VerifiedDesign.buckling`: `|N| ≤ law.capacity` for every member in
  compression (`BucklingLaw.capacity` is the formula of each law).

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
  /-- Yield stress `σ_y`. -/
  yieldStress : RatLit
  /-- Young's modulus `E`. -/
  youngModulus : RatLit
  /-- Second moment of area `I` about the weak axis. -/
  secondMoment : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A law, by exact name and version. -/
structure LawLit where
  /-- Name of the law. -/
  name : String
  /-- Version of the law. -/
  version : Nat
  deriving FromJson, ToJson, Repr, DecidableEq

/-- The only strength law so far: `|N| ≤ A σ_allow` (`Mesh.StrengthOK`). -/
def allowableStressV1 : LawLit := ⟨"allowable-stress", 1⟩

/-- The design-specific fields of a `truss-design` certificate (raw). -/
structure DesignLit where
  /-- Must be `"truss-design"`. -/
  kind : String
  /-- One entry per element, in element order. -/
  members : Array MemberLit
  /-- Strength law; must be `allowableStressV1`. -/
  strengthLaw : LawLit
  /-- Buckling law; must match a `BucklingLaw`. -/
  bucklingLaw : LawLit
  /-- Safety factor `γ > 0` on the buckling load. -/
  bucklingFactor : RatLit
  /-- Effective length factor `k > 0`. -/
  effectiveLengthFactor : RatLit
  /-- Positive rational used in place of `π²`, at most `piSqCertified`. -/
  piSqLower : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified design: equilibrium plus member checks. -/
structure VerifiedDesign where
  /-- The verified equilibrium state. -/
  truss : VerifiedTruss
  /-- Member properties. -/
  props : Fin truss.mesh.numElements → MemberProps ℚ
  /-- The buckling law. -/
  law : BucklingLaw
  /-- Parameters of the buckling law. -/
  params : BucklingParams ℚ
  /-- **Proof** that the rational used for `π²` is safe. -/
  piSq_le : params.piSq ≤ piSqCertified
  /-- **Proof** that every member passes its checks. -/
  ok : truss.sol.DesignOK law props params

/-- Every member of a verified design satisfies `|N| ≤ A σ_allow`, with the
axial force `N = q · L`, `L = √ℓ²`. -/
theorem VerifiedDesign.strength (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      (((V.props j).area * (V.props j).allowStress : ℚ) : ℝ) :=
  V.ok.strength j

/-- Every compressed member of a verified design is below the capacity of the
chosen law. -/
theorem VerifiedDesign.buckling (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements)
    (hq : V.truss.sol.q j < 0) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      V.law.capacity (V.props j) V.params (V.truss.mesh.sqLength (V.truss.mesh.elem j)) :=
  V.ok.buckling (piSqCertified_le V.piSq_le) j hq

section Parse

/-- Parse a JSON string and verify equilibrium, strength and the chosen buckling law. -/
def verifyDesignJson (s : String) : Except String VerifiedDesign := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrussCert) j
  let dl ← fromJson? (α := DesignLit) j
  unless dl.kind = "truss-design" do
    throw s!"kind: expected \"truss-design\", got \"{dl.kind}\""
  unless dl.strengthLaw = allowableStressV1 do
    throw s!"strengthLaw: unknown law \"{dl.strengthLaw.name}\" \
      version {dl.strengthLaw.version}"
  let some law := BucklingLaw.find? dl.bucklingLaw.name dl.bucklingLaw.version
    | throw s!"bucklingLaw: unknown law \"{dl.bucklingLaw.name}\" \
        version {dl.bucklingLaw.version}"
  let V ← verify c
  let m := V.mesh.numElements
  unless dl.members.size = m do
    throw s!"members: expected {m} entries (one per element), got {dl.members.size}"
  for (ml, j) in dl.members.toList.zip (List.range m) do
    for (r, name) in [(ml.area, "area"), (ml.allowableStress, "allowableStress"),
        (ml.yieldStress, "yieldStress"),
        (ml.youngModulus, "youngModulus"),
        (ml.secondMoment, "secondMoment")] do
      if r.den = 0 then throw s!"members[{j}].{name}: zero denominator"
      unless decide (0 < r.toRat) do throw s!"members[{j}].{name} must be > 0"
  for (r, name) in [(dl.bucklingFactor, "bucklingFactor"),
      (dl.effectiveLengthFactor, "effectiveLengthFactor"), (dl.piSqLower, "piSqLower")] do
    if r.den = 0 then throw s!"{name}: zero denominator"
    unless decide (0 < r.toRat) do throw s!"{name} must be > 0"
  let b : BucklingParams ℚ :=
    ⟨dl.bucklingFactor.toRat, dl.effectiveLengthFactor.toRat, dl.piSqLower.toRat⟩
  let props : Fin m → MemberProps ℚ := fun j =>
    let ml := dl.members.getD j default
    ⟨ml.area.toRat, ml.allowableStress.toRat, ml.yieldStress.toRat, ml.youngModulus.toRat,
      ml.secondMoment.toRat⟩
  -- specific diagnostics first
  if let some j := (List.finRange m).find? fun j =>
      ¬ V.mesh.StrengthOK (props j) (V.mesh.elem j) (V.sol.q j) then
    throw s!"members[{j}]: strength check fails (axial force exceeds area × allowableStress)"
  if let some j := (List.finRange m).find? fun j =>
      ¬ V.mesh.BucklingOK law (props j) b (V.mesh.elem j) (V.sol.q j) then
    throw s!"members[{j}]: buckling check fails (law {law.name} version {law.version}: \
      above its capacity or outside its range)"
  if hpi : b.piSq ≤ piSqCertified then
    if h : V.sol.DesignOK law props b then pure ⟨V, props, law, b, hpi, h⟩
    else throw "certificate invalid"
  else throw "piSqLower is not a certified lower bound of π²"

end Parse

end EngFacts.Cert
