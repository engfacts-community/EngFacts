/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Acceptance criteria of emergency core cooling, by country

The criteria for a loss of coolant accident. The country is data
(`CoolingRegulation`); the first one transcribed are the United States (a regulation) and
France (a guide).

## Main definitions

* `Nuclear.CoolingLimits`, `Nuclear.CoolingResult`.
* `Nuclear.CoolingRegulation`, `Nuclear.coolingRegulations`.
* `Nuclear.CoolingRegulation.rule`: a regulation as a `Rule`.

## Main statements

* `Nuclear.CoolingResult.compliesGiven`: exact checks of calculated results
  leave only the criteria that need evidence.

## Implementation notes

United States: 10 CFR 50.46(b), read on ecfr.gov as of 30 November 2026, in
our own words. Temperatures are in °C: `2200 °F` is exactly `10840/9 °C`. The
evaluation model and its uncertainty (50.46(a)), reporting duties, scope of
fuel types and the definitions of oxidation are not covered; `CoolingResult`
holds the results of a model the regulator accepts, which is evidence. Not
reviewed by a nuclear safety expert. Other countries need other data, or
other fields if their law has another structure.

France: technical guidelines of 2000, section D.2.2, read in English, in our own words. It is
a **recommendation** for new pressurized water reactors, and these numbers are written
**for one accident**, the surge line break in reactor state A. Its limits are strict.
Its other criteria (reactivity accidents, boiling crisis, overpressure) are not covered.

## Tags

nuclear engineering, emergency core cooling, LOCA, cladding, regulation
-/

namespace EngFacts

namespace Nuclear

/-- Numerical limits. -/
structure CoolingLimits where
  /-- Peak cladding temperature, °C. -/
  cladding : ℚ
  /-- Local oxidation, fraction of the cladding thickness. -/
  oxidation : ℚ
  /-- Hydrogen, fraction of that from all the cladding around the fuel. -/
  hydrogen : ℚ

/-- Fahrenheit to Celsius, exactly. -/
def celsius (f : ℚ) : ℚ := (f - 32) * 5 / 9

/-- Calculated results of an accident, and facts shown by evidence. -/
structure CoolingResult where
  /-- Peak cladding temperature, °C. -/
  cladding : ℚ
  /-- Largest local oxidation, fraction. -/
  oxidation : ℚ
  /-- Hydrogen, fraction. -/
  hydrogen : ℚ
  /-- The core remains amenable to cooling. -/
  Coolable : Prop
  /-- Core temperature stays acceptably low and decay heat is removed as long
  as needed. -/
  LongTerm : Prop

/-- A regulation with these five criteria. -/
structure CoolingRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Numerical limits. -/
  limits : CoolingLimits
  /-- The limits themselves are excluded ("lower than"). -/
  strict : Bool
  /-- Peak cladding temperature. -/
  claddingRef : RuleRef
  /-- Oxidation. -/
  oxidationRef : RuleRef
  /-- Hydrogen. -/
  hydrogenRef : RuleRef
  /-- Coolable geometry. -/
  coolableRef : RuleRef
  /-- Long-term cooling. -/
  longTermRef : RuleRef

/-- A paragraph of 10 CFR 50.46. -/
private def cfrRef (paragraph : String) : RuleRef where
  issuer := "United States Nuclear Regulatory Commission"
  identifier := "10 CFR 50.46"
  edition := "eCFR, 30 November 2026"
  clause := paragraph
  jurisdiction := .country .unitedStates
  force := .binding

/-- A section of the French and German technical guidelines, used in France. -/
private def guidelinesRef (part : String) : RuleRef where
  issuer := "Groupe permanent chargé des réacteurs (GPR) and German experts"
  identifier := "Technical guidelines, next generation of pressurized water reactors"
  edition := "adopted on 19 and 26 October 2000"
  clause := "D.2.2, " ++ part
  jurisdiction := .country .france
  force := .recommendation

/-- Regulations and guides transcribed so far. -/
def coolingRegulations : List CoolingRegulation := [
  { country := .unitedStates
    name := "10-cfr-50.46-v1"
    limits := ⟨celsius 2200, 17 / 100, 1 / 100⟩
    strict := false
    claddingRef := cfrRef "(b)(1)"
    oxidationRef := cfrRef "(b)(2)"
    hydrogenRef := cfrRef "(b)(3)"
    coolableRef := cfrRef "(b)(4)"
    longTermRef := cfrRef "(b)(5)" },
  { country := .france
    name := "technical-guidelines-2000-surge-line-v1"
    limits := ⟨1200, 17 / 100, 1 / 100⟩
    strict := true
    claddingRef := guidelinesRef "peak cladding temperature"
    oxidationRef := guidelinesRef "cladding oxidation"
    hydrogenRef := guidelinesRef "hydrogen"
    coolableRef := guidelinesRef "no long deteriorated cooling"
    longTermRef := guidelinesRef "long-term coolability, criterion justified by the designer" }]

/-- A result against a limit. -/
def CoolingRegulation.Within (R : CoolingRegulation) (x limit : ℚ) : Prop :=
  x ≤ limit ∧ (R.strict = true → x ≠ limit)

instance CoolingRegulation.decidableWithin (R : CoolingRegulation) (x limit : ℚ) :
    Decidable (R.Within x limit) := by
  unfold CoolingRegulation.Within; infer_instance

/-- The regulation of a country with this name. -/
def CoolingRegulation.find? (country name : String) : Option CoolingRegulation :=
  coolingRegulations.find? fun R => R.country.code == country && R.name == name

/-- A regulation as a rule. -/
def CoolingRegulation.rule (R : CoolingRegulation) : Rule CoolingResult where
  requirements := [
    ⟨R.claddingRef, fun _ => True, fun c => R.Within c.cladding R.limits.cladding⟩,
    ⟨R.oxidationRef, fun _ => True, fun c => R.Within c.oxidation R.limits.oxidation⟩,
    ⟨R.hydrogenRef, fun _ => True, fun c => R.Within c.hydrogen R.limits.hydrogen⟩,
    ⟨R.coolableRef, fun _ => True, fun c => c.Coolable⟩,
    ⟨R.longTermRef, fun _ => True, fun c => c.LongTerm⟩]

/-- What is left to evidence. -/
def CoolingRegulation.evidence (R : CoolingRegulation) : List RuleRef :=
  [R.coolableRef, R.longTermRef]

/-- **Exact check** of the three numerical criteria. -/
def CoolingResult.Check (c : CoolingResult) (R : CoolingRegulation) : Prop :=
  R.Within c.cladding R.limits.cladding ∧ R.Within c.oxidation R.limits.oxidation ∧
    R.Within c.hydrogen R.limits.hydrogen

instance CoolingResult.decidableCheck (c : CoolingResult) (R : CoolingRegulation) :
    Decidable (c.Check R) := by
  unfold CoolingResult.Check; infer_instance

/-- **The check leaves only `R.evidence`.** -/
theorem CoolingResult.compliesGiven {c : CoolingResult} {R : CoolingRegulation}
    (h : c.Check R) : R.rule.CompliesGiven R.evidence c := by
  intro r hr he _
  simp only [CoolingRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · simp [CoolingRegulation.evidence] at he
  · simp [CoolingRegulation.evidence] at he

end Nuclear

end EngFacts
