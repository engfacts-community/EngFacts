/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Automotive.Grade

/-!
# Grade certificates (JSON)

A `grade` certificate claims that a vehicle can climb a grade with the force available at the
wheels.

```json
{ "kind": "grade", "mass": {}, "gravity": {}, "rolling": {}, "grade": {}, "force": {} }
```

Units: kg, m/s², no unit (rolling coefficient), rise over run, N. Small grades only (the model
takes the sine of the angle as the grade).

## Main definitions

* `Cert.GradeLit`, `Cert.VerifiedGrade`, `Cert.verifyGradeJson`.

## Main statements

* `Cert.VerifiedGrade.climbs`: **`s ≤ F / (m g) − f`**.

## Tags

certificate, JSON, grade, traction
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GradeLit where
  /-- Must be `"grade"`. -/
  kind : String
  /-- Mass (kg). -/
  mass : RatLit
  /-- Gravity (m/s²). -/
  gravity : RatLit
  /-- Rolling coefficient. -/
  rolling : RatLit
  /-- Grade (rise over run). -/
  grade : RatLit
  /-- Force at the wheels (N). -/
  force : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `grade` certificate. -/
structure VerifiedGrade where
  /-- Mass (kg). -/
  m : ℚ
  /-- Gravity (m/s²). -/
  g : ℚ
  /-- Rolling coefficient. -/
  f : ℚ
  /-- Grade (rise over run). -/
  s : ℚ
  /-- Force at the wheels (N). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < m * g ∧ Grade.force m g f s ≤ F

/-- **The grade is at most `F / (m g) − f`.** -/
theorem VerifiedGrade.climbs (V : VerifiedGrade) : V.s ≤ V.F / (V.m * V.g) - V.f :=
  (Grade.climbs_iff V.ok.1).1 V.ok.2

/-- Validate a raw `grade` certificate. -/
def verifyGrade (c : GradeLit) : Except String VerifiedGrade := do
  unless c.kind = "grade" do throw s!"kind: expected \"grade\", got \"{c.kind}\""
  checkVector "data" #[c.mass, c.gravity, c.rolling, c.grade, c.force] 5
  let m := c.mass.toRat
  let g := c.gravity.toRat
  let f := c.rolling.toRat
  let s := c.grade.toRat
  let F := c.force.toRat
  if h : 0 < m * g ∧ Grade.force m g f s ≤ F then
    pure ⟨m, g, f, s, F, h⟩
  else
    unless decide (0 < m * g) do throw "mass, gravity: must be positive"
    throw s!"climbing needs {showDecUp (Grade.force m g f s) 0} N; {showDec F 0} N are available"

/-- Parse a JSON string and `verifyGrade` it. -/
def verifyGradeJson (s : String) : Except String VerifiedGrade := do
  let j ← Json.parse s
  let c ← fromJson? (α := GradeLit) j
  verifyGrade c

end Englib.Cert
