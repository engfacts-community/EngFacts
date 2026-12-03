/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Concrete.Section

/-!
# Concrete section certificates (JSON)

A `concrete-section` certificate claims that a reinforced concrete section carries a moment and
that its steel yields first.

```json
{ "kind": "concrete-section", "width": {}, "depth": {}, "steel": {}, "yield": {},
  "modulus": {}, "stress": {}, "ratio": {}, "strain": {}, "moment": {} }
```

## Main definitions

* `Cert.ConcreteSectionLit`, `Cert.VerifiedConcreteSection`, `Cert.verifyConcreteSectionJson`.

## Main statements

* `Cert.VerifiedConcreteSection.moment_le`, `steel_yields`: what is proved.

## Implementation notes

The numbers of the concrete block are parameters. **No standard is checked.**

## Tags

certificate, JSON, reinforced concrete
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ConcreteSectionLit where
  /-- Must be `"concrete-section"`. -/
  kind : String
  /-- Width. -/
  width : RatLit
  /-- Depth of the steel. -/
  depth : RatLit
  /-- Area of steel. -/
  steel : RatLit
  /-- Yield stress of the steel. -/
  yield : RatLit
  /-- Modulus of the steel. -/
  modulus : RatLit
  /-- Stress of the concrete block. -/
  stress : RatLit
  /-- Depth of the block over the compressed zone. -/
  ratio : RatLit
  /-- Strain at which concrete fails. -/
  strain : RatLit
  /-- Moment to carry. -/
  moment : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified concrete section certificate. -/
structure VerifiedConcreteSection where
  /-- The section. -/
  data : Concrete.Section
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The section carries the moment, also with stronger concrete.** -/
theorem VerifiedConcreteSection.moment_le (V : VerifiedConcreteSection) {f : ℚ}
    (hf : V.data.stress ≤ f) :
    V.data.moment ≤ ({ V.data with stress := f } : Concrete.Section).capacity :=
  Concrete.Section.moment_le V.ok hf

/-- **The steel yields before the concrete fails.** -/
theorem VerifiedConcreteSection.steel_yields (V : VerifiedConcreteSection) :
    V.data.axis < V.data.depth ∧ V.data.yield ≤ V.data.modulus * V.data.steelStrain :=
  Concrete.Section.steel_yields V.ok

/-- Validate a raw `concrete-section` certificate. -/
def verifyConcreteSection (c : ConcreteSectionLit) : Except String VerifiedConcreteSection := do
  unless c.kind = "concrete-section" do throw s!"kind: expected \"concrete-section\", got
    \"{c.kind}\""
  checkVector "data" #[c.width, c.depth, c.steel, c.yield, c.modulus, c.stress, c.ratio, c.strain,
    c.moment] 9
  let p : Concrete.Section := ⟨c.width.toRat, c.depth.toRat, c.steel.toRat, c.yield.toRat,
    c.modulus.toRat, c.stress.toRat, c.ratio.toRat, c.strain.toRat, c.moment.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    if p.steelStrain < p.yield / p.modulus then throw "the concrete fails before the steel yields"
    throw s!"the section carries {p.capacity}, less than the moment {p.moment}"

/-- Parse a JSON string and `verifyConcreteSection` it. -/
def verifyConcreteSectionJson (s : String) : Except String VerifiedConcreteSection := do
  let j ← Json.parse s
  let c ← fromJson? (α := ConcreteSectionLit) j
  verifyConcreteSection c

end Englib.Cert
