/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.Validation

/-!
# Validated subcriticality certificates (JSON)

A `k-eff-validation` certificate gives a code, its benchmarks with their
parameters, and a calculation made with that code. **Outside the range of the
benchmarks it is refused**, whatever the margin:

```json
{ "kind": "k-eff-validation", "program": "...", "library": "...",
  "benchmarks": [{"measured": {}, "uncertainty": {}, "calculated": {},
                  "parameters": [{"name": "...", "value": {}}]}],
  "application": {"program": "...", "library": "...", "parameters": [],
                  "calculated": {}, "uncertainty": {}, "margin": {}} }
```

## Main definitions

* `Cert.ValidationLit`, `Cert.VerifiedValidation`, `Cert.verifyValidationJson`.

## Main statements

* `Cert.VerifiedValidation.keffTrue_lt_one`: subcritical, given the evidence that the
  code errs no more than on the benchmarks **in range**.

## Tags

certificate, validation, range of applicability, k_eff, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- A named parameter. -/
structure ParameterLit where
  /-- Name. -/
  name : String
  /-- Value. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- A benchmark (raw). -/
structure BenchmarkLit where
  /-- Measured `k_eff`. -/
  measured : RatLit
  /-- Bound of the measurement error. -/
  uncertainty : RatLit
  /-- Calculated `k_eff`. -/
  calculated : RatLit
  /-- Parameters. -/
  parameters : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- An application (raw). -/
structure ApplicationLit where
  /-- Program and version used. -/
  program : String
  /-- Nuclear data used. -/
  library : String
  /-- Parameters. -/
  parameters : Array ParameterLit
  /-- Calculated `k_eff`. -/
  calculated : RatLit
  /-- Uncertainty, at least the worst bias. -/
  uncertainty : RatLit
  /-- Margin below `1`. -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) validation certificate. -/
structure ValidationLit where
  /-- Must be `"k-eff-validation"`. -/
  kind : String
  /-- Validated program and version. -/
  program : String
  /-- Nuclear data of the validation. -/
  library : String
  /-- Benchmarks. -/
  benchmarks : Array BenchmarkLit
  /-- The calculation to accept. -/
  application : ApplicationLit
  deriving FromJson, ToJson, Repr

/-- A verified validation certificate. The real `k_eff` is left free. -/
structure VerifiedValidation where
  /-- The validated code. -/
  code : ValidatedCode
  /-- The application, for any real `k_eff` and evidence on the margin. -/
  app : Prop → ℝ → Application
  /-- **Proof** of the check, range included. -/
  ok : ∀ p k, (app p k).Check code

/-- Subcritical, given the evidence in range. -/
theorem VerifiedValidation.keffTrue_lt_one (V : VerifiedValidation) (p : Prop) (k : ℝ)
    (hrep : (V.app p k).InRange V.code → (V.app p k).config.keffTrue -
      (V.app p k).config.keffCalc ≤ worstBias V.code.benchmarks) :
    (V.app p k).config.keffTrue < 1 :=
  Application.keffTrue_lt_one (V.ok p k) hrep

section Parse

private def parseParameters (name : String) (a : Array ParameterLit) :
    Except String Validity.Point := do
  let names := a.toList.map (·.name)
  unless names.eraseDups.length = names.length do throw s!"{name}: a parameter is given twice"
  if a.any (·.value.den == 0) then throw s!"{name}: zero denominator"
  pure (a.toList.map fun p => (p.name, p.value.toRat))

/-- Validate a raw validation certificate. -/
def verifyValidation (c : ValidationLit) : Except String VerifiedValidation := do
  unless c.kind = "k-eff-validation" do
    throw s!"kind: expected \"k-eff-validation\", got \"{c.kind}\""
  let bs ← (c.benchmarks.toList.zip (List.range c.benchmarks.size)).mapM fun (b, i) => do
    checkVector s!"benchmarks[{i}]" #[b.measured, b.uncertainty, b.calculated] 3
    if b.uncertainty.toRat < 0 then throw s!"benchmarks[{i}]: negative uncertainty"
    let p ← parseParameters s!"benchmarks[{i}]" b.parameters
    pure (⟨b.measured.toRat, b.uncertainty.toRat, b.calculated.toRat, p⟩ : Benchmark)
  let a := c.application
  checkVector "application" #[a.calculated, a.uncertainty, a.margin] 3
  let ps ← parseParameters "application" a.parameters
  let code : ValidatedCode := ⟨⟨c.program, c.library⟩, bs⟩
  let tests := bs.map Benchmark.parameters
  let app : Prop → ℝ → Application := fun p k =>
    ⟨⟨a.program, a.library⟩, ps, ⟨a.calculated.toRat, a.uncertainty.toRat, a.margin.toRat, p, k⟩⟩
  unless a.program = c.program ∧ a.library = c.library do
    throw "out of range: the application uses another program or library"
  if ps.isEmpty then throw "out of range: the application gives no parameter"
  for x in ps do
    unless decide (Validity.Between tests x.1 x.2) do
      throw s!"out of range: parameter {x.1} = {x.2} is not between two benchmarks"
  if hr : Validity.InHull tests ps then
    if hc : (⟨a.program, a.library⟩ : Code) = ⟨c.program, c.library⟩ then
      if hu : worstBias bs ≤ a.uncertainty.toRat then
        if hb : 0 < a.margin.toRat ∧
            a.calculated.toRat + a.uncertainty.toRat ≤ 1 - a.margin.toRat then
          pure ⟨code, app, fun _ _ => ⟨⟨hc, hr⟩, hu, hb⟩⟩
        else throw "k with uncertainty is not below 1 with the (positive) margin"
      else throw s!"uncertainty is less than the worst bias {worstBias bs}"
    else throw "out of range: the application uses another program or library"
  else throw "out of range: the application omits a parameter of the benchmarks"

/-- Parse a JSON string and `verifyValidation` it. -/
def verifyValidationJson (s : String) : Except String VerifiedValidation := do
  let j ← Json.parse s
  let c ← fromJson? (α := ValidationLit) j
  verifyValidation c

end Parse

end EngFacts.Cert
