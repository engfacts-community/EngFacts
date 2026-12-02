/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.CoreCooling

/-!
# Core cooling certificates (JSON)

A `core-cooling` certificate gives calculated accident results and claims that
they respect the numerical criteria of a country:

```json
{ "kind": "core-cooling", "country": "US", "law": "10-cfr-50.46-v1",
  "cladding": {}, "oxidation": {}, "hydrogen": {} }
```

## Main definitions

* `Cert.CoolingLit`, `Cert.VerifiedCooling`, `Cert.verifyCoolingJson`.

## Main statements

* `Cert.VerifiedCooling.compliesGiven`: compliance except for the evidence.

## Tags

certificate, emergency core cooling, regulation, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) core cooling certificate. -/
structure CoolingLit where
  /-- Must be `"core-cooling"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code. -/
  country : String
  /-- Name of a regulation of that country. -/
  law : String
  /-- Peak cladding temperature, °C. -/
  cladding : RatLit
  /-- Largest local oxidation, fraction. -/
  oxidation : RatLit
  /-- Hydrogen, fraction. -/
  hydrogen : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified core cooling certificate. -/
structure VerifiedCooling where
  /-- The regulation. -/
  regulation : CoolingRegulation
  /-- The results, for any facts shown by evidence. -/
  result : Prop → Prop → CoolingResult
  /-- **Proof** of the check. -/
  ok : ∀ p q, (result p q).Check regulation

/-- Compliance, except for the criteria that need evidence. -/
theorem VerifiedCooling.compliesGiven (V : VerifiedCooling) (p q : Prop) :
    V.regulation.rule.CompliesGiven V.regulation.evidence (V.result p q) :=
  CoolingResult.compliesGiven (V.ok p q)

/-- Validate a raw core cooling certificate. -/
def verifyCooling (c : CoolingLit) : Except String VerifiedCooling := do
  unless c.kind = "core-cooling" do
    throw s!"kind: expected \"core-cooling\", got \"{c.kind}\""
  if (Country.parse? c.country).isNone then
    throw s!"country: \"{c.country}\" is not an ISO 3166-1 two-letter code"
  let some R := CoolingRegulation.find? c.country c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.country} (known: \
        {coolingRegulations.map fun R => s!"{R.country.code} {R.name}"})"
  checkVector "results" #[c.cladding, c.oxidation, c.hydrogen] 3
  if c.oxidation.toRat < 0 ∨ c.hydrogen.toRat < 0 then throw "results: negative fraction"
  if h1 : R.Within c.cladding.toRat R.limits.cladding then
    if h2 : R.Within c.oxidation.toRat R.limits.oxidation then
      if h3 : R.Within c.hydrogen.toRat R.limits.hydrogen then
        pure ⟨R, fun p q => ⟨c.cladding.toRat, c.oxidation.toRat, c.hydrogen.toRat, p, q⟩,
          fun _ _ => ⟨h1, h2, h3⟩⟩
      else throw s!"{R.hydrogenRef.clause}: hydrogen is not within the limit {R.limits.hydrogen}"
    else throw s!"{R.oxidationRef.clause}: oxidation is not within the limit {R.limits.oxidation}"
  else throw s!"{R.claddingRef.clause}: cladding is not within the limit {R.limits.cladding} °C"

/-- Parse a JSON string and `verifyCooling` it. -/
def verifyCoolingJson (s : String) : Except String VerifiedCooling := do
  let j ← Json.parse s
  let c ← fromJson? (α := CoolingLit) j
  verifyCooling c

end EngFacts.Cert
