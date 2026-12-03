/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Beam.Design

/-!
# Beam certificates (JSON)

A `beam` certificate claims that the bending stress and the deflection of a straight beam
stay within the given limits. In consistent units (for example N and mm):

```json
{ "kind": "beam", "support": "simple", "span": {}, "uniform": {}, "point": {},
  "modulus": {}, "inertia": {}, "fibre": {}, "stress": {}, "deflection": {} }
```

## Main definitions

* `Cert.BeamLit`, `Cert.VerifiedBeam`, `Cert.verifyBeamJson`.

## Main statements

* `Cert.VerifiedBeam.simple`, `Cert.VerifiedBeam.cantilever`: the limits hold along the beam.

## Implementation notes

The file states no result of the solver: the checker computes the bounds itself.

## Tags

certificate, beam, bending, JSON
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) beam certificate. -/
structure BeamLit where
  /-- Must be `"beam"`. -/
  kind : String
  /-- `"simple"` or `"cantilever"`. -/
  support : String
  /-- Span. -/
  span : RatLit
  /-- Uniform load per unit length. -/
  uniform : RatLit
  /-- Point load, at mid span or at the free end. -/
  point : RatLit
  /-- Young's modulus. -/
  modulus : RatLit
  /-- Second moment of area. -/
  inertia : RatLit
  /-- Distance from the axis to the farthest fibre. -/
  fibre : RatLit
  /-- Largest allowed stress. -/
  stress : RatLit
  /-- Largest allowed deflection. -/
  deflection : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified beam certificate. -/
structure VerifiedBeam where
  /-- The beam. -/
  design : Beam.Design
  /-- **Proof** of the check. -/
  ok : design.Check

/-- Beam on two supports: the limits hold on the half span. -/
theorem VerifiedBeam.simple (V : VerifiedBeam) (hs : V.design.support = .simple)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.SimpleHalf (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span / 2)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.simple_ok V.ok hs hb h0 hx hy

/-- Cantilever: the limits hold on the whole span. -/
theorem VerifiedBeam.cantilever (V : VerifiedBeam) (hs : V.design.support = .cantilever)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.Cantilever (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.cantilever_ok V.ok hs hb h0 hx hy

/-- Validate a raw beam certificate. -/
def verifyBeam (c : BeamLit) : Except String VerifiedBeam := do
  unless c.kind = "beam" do throw s!"kind: expected \"beam\", got \"{c.kind}\""
  checkVector "data" #[c.span, c.uniform, c.point, c.modulus, c.inertia, c.fibre, c.stress,
    c.deflection] 8
  let support ← match c.support with
    | "simple" => pure Beam.Support.simple
    | "cantilever" => pure Beam.Support.cantilever
    | s => throw s!"support: expected \"simple\" or \"cantilever\", got \"{s}\""
  let d : Beam.Design :=
    ⟨support, c.span.toRat, c.uniform.toRat, c.point.toRat, c.modulus.toRat, c.inertia.toRat,
      c.fibre.toRat, c.stress.toRat, c.deflection.toRat⟩
  if hs : d.Sound then
    if h1 : d.maxMoment * d.fibre ≤ d.stress * d.inertia then
      if h2 : d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia) then
        pure ⟨d, hs, h1, h2⟩
      else throw (s!"the deflection bound {d.maxDeflection / (d.modulus * d.inertia)} is above " ++
        s!"the limit {d.deflection}")
    else throw s!"the stress bound {d.maxMoment * d.fibre / d.inertia} is above {d.stress}"
  else throw ("data: span, modulus, inertia and fibre must be positive, " ++
    "loads must not be negative")

/-- Parse a JSON string and `verifyBeam` it. -/
def verifyBeamJson (s : String) : Except String VerifiedBeam := do
  let j ← Json.parse s
  let c ← fromJson? (α := BeamLit) j
  verifyBeam c

end Englib.Cert
