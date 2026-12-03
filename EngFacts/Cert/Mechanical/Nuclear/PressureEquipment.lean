/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.PressureEquipment

/-!
# Nuclear pressure equipment certificates (JSON)

`nuclear-steel`: a ferritic steel respects the rule of a country. `main-circuit`: a main
circuit in service respects the rule of a country, except for the evidence.

```json
{ "kind": "nuclear-steel", "country": "FR", "law": "arrete-2015-12-30-n1-ferritic-v1",
  "elongation": {}, "impact": {}, "strength": {} }
{ "kind": "main-circuit", "country": "FR", "law": "arrete-1999-11-10-v1", "design": {},
  "allowed": {}, "reached2": {}, "reached3": {}, "reached3Degraded": {}, "test": {},
  "years": {}, "flaws": {"tearing2": {}, "tearing3": {}, "unstable2": {},
  "unstable3": {}, "unstable4": {}} }
```

## Main definitions

* `Cert.verifySteelJson`, `Cert.VerifiedSteel`.
* `Cert.verifyCircuitJson`, `Cert.VerifiedCircuit`.

## Main statements

* `Cert.VerifiedSteel.complies`, `Cert.VerifiedCircuit.compliesGiven`.

## Tags

certificate, nuclear pressure equipment, regulation, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) steel certificate. -/
structure SteelLit where
  /-- Must be `"nuclear-steel"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code. -/
  country : String
  /-- Name of a rule of that country. -/
  law : String
  /-- Elongation, fraction. -/
  elongation : RatLit
  /-- Impact energy, J. -/
  impact : RatLit
  /-- Tensile strength, MPa. -/
  strength : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified steel certificate. -/
structure VerifiedSteel where
  /-- The rule. -/
  regulation : MaterialRegulation
  /-- The steel. -/
  steel : FerriticSteel
  /-- **Proof** of the check. -/
  ok : regulation.Holds steel

/-- Compliance. -/
theorem VerifiedSteel.complies (V : VerifiedSteel) : V.regulation.rule.Complies V.steel :=
  FerriticSteel.complies V.ok

/-- Validate a raw steel certificate. -/
def verifySteel (c : SteelLit) : Except String VerifiedSteel := do
  unless c.kind = "nuclear-steel" do
    throw s!"kind: expected \"nuclear-steel\", got \"{c.kind}\""
  if (Country.parse? c.country).isNone then
    throw s!"country: \"{c.country}\" is not an ISO 3166-1 two-letter code"
  let some R := MaterialRegulation.find? c.country c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.country} (known: \
        {materialRegulations.map fun R => s!"{R.country.code} {R.name}"})"
  checkVector "properties" #[c.elongation, c.impact, c.strength] 3
  let s : FerriticSteel := ⟨c.elongation.toRat, c.impact.toRat, c.strength.toRat⟩
  unless 0 < s.strength do throw "strength: must be positive"
  if h1 : R.elongation ≤ s.elongation then
    if h2 : R.impactFor s ≤ s.impact then
      if h3 : s.strength ≤ R.strength then pure ⟨R, s, h1, h2, h3⟩
      else throw s!"{R.ref.clause}: strength exceeds {R.strength} MPa"
    else throw s!"{R.ref.clause}: impact energy is below {R.impactFor s} J"
  else throw s!"{R.ref.clause}: elongation is below {R.elongation}"

/-- Parse a JSON string and `verifySteel` it. -/
def verifySteelJson (s : String) : Except String VerifiedSteel := do
  let j ← Json.parse s
  let c ← fromJson? (α := SteelLit) j
  verifySteel c

/-- Raw factors on flaws. -/
structure FlawLit where
  /-- Tearing, category 2. -/
  tearing2 : RatLit
  /-- Tearing, category 3. -/
  tearing3 : RatLit
  /-- Instability, category 2. -/
  unstable2 : RatLit
  /-- Instability, category 3. -/
  unstable3 : RatLit
  /-- Instability, category 4. -/
  unstable4 : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) main circuit certificate. -/
structure CircuitLit where
  /-- Must be `"main-circuit"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code. -/
  country : String
  /-- Name of a rule of that country. -/
  law : String
  /-- Design pressure. -/
  design : RatLit
  /-- Largest allowed pressure. -/
  allowed : RatLit
  /-- Highest pressure, category 2. -/
  reached2 : RatLit
  /-- Highest pressure, category 3. -/
  reached3 : RatLit
  /-- The same with unavailable valves. -/
  reached3Degraded : RatLit
  /-- Test pressure. -/
  test : RatLit
  /-- Years between requalifications. -/
  years : RatLit
  /-- Load factors with flaws. -/
  flaws : FlawLit
  deriving FromJson, ToJson, Repr

/-- A verified main circuit certificate. -/
structure VerifiedCircuit where
  /-- The rule. -/
  regulation : CircuitRegulation
  /-- The circuit, for any facts shown by evidence. -/
  circuit : Prop → CircuitInService
  /-- **Proof** of the check. -/
  ok : ∀ p, regulation.Check (circuit p)

/-- Compliance, except for what needs evidence. -/
theorem VerifiedCircuit.compliesGiven (V : VerifiedCircuit) (p : Prop) :
    V.regulation.rule.CompliesGiven [V.regulation.remainingRef] (V.circuit p) :=
  CircuitInService.compliesGiven (V.ok p)

/-- Validate a raw main circuit certificate. -/
def verifyCircuit (c : CircuitLit) : Except String VerifiedCircuit := do
  unless c.kind = "main-circuit" do
    throw s!"kind: expected \"main-circuit\", got \"{c.kind}\""
  if (Country.parse? c.country).isNone then
    throw s!"country: \"{c.country}\" is not an ISO 3166-1 two-letter code"
  let some R := CircuitRegulation.find? c.country c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.country} (known: \
        {circuitRegulations.map fun R => s!"{R.country.code} {R.name}"})"
  let f := c.flaws
  checkVector "data" #[c.design, c.allowed, c.reached2, c.reached3, c.reached3Degraded, c.test,
    c.years, f.tearing2, f.tearing3, f.unstable2, f.unstable3, f.unstable4] 12
  unless 0 < c.design.toRat ∧ 0 < c.allowed.toRat do throw "design, allowed: must be positive"
  unless 0 < c.years.toRat do throw "years: must be positive"
  unless 0 ≤ c.reached2.toRat ∧ 0 ≤ c.reached3.toRat ∧ 0 ≤ c.reached3Degraded.toRat do
    throw "reached: negative pressure"
  let circuit : Prop → CircuitInService := fun p =>
    { design := c.design.toRat, allowed := c.allowed.toRat, reached2 := c.reached2.toRat,
      reached3 := c.reached3.toRat, reached3Degraded := c.reached3Degraded.toRat,
      test := c.test.toRat, years := c.years.toRat,
      flaws := ⟨f.tearing2.toRat, f.tearing3.toRat, f.unstable2.toRat, f.unstable3.toRat,
        f.unstable4.toRat⟩
      Remaining := p }
  if h1 : R.PressureOK (circuit True) then
    if h2 : (circuit True).flaws.Covers R.flaws then
      if h3 : c.years.toRat ≤ R.years then
        if h4 : R.testShare * c.design.toRat ≤ c.test.toRat then
          pure ⟨R, circuit, fun _ => ⟨h1, h2, h3, h4⟩⟩
        else throw s!"{R.testRef.clause}: below {R.testShare} times the design pressure"
      else throw s!"{R.intervalRef.clause}: more than {R.years} years"
    else throw s!"{R.flawRef.clause}: a load factor on flaws is too small"
  else throw s!"{R.pressureRef.clause}: a pressure reached is too high"

/-- Parse a JSON string and `verifyCircuit` it. -/
def verifyCircuitJson (s : String) : Except String VerifiedCircuit := do
  let j ← Json.parse s
  let c ← fromJson? (α := CircuitLit) j
  verifyCircuit c

end EngFacts.Cert
