/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Nuclear pressure equipment: rules by country

## Main definitions

* `Nuclear.FerriticSteel`, `Nuclear.MaterialRegulation`: steel of the most important parts.
* `Nuclear.CircuitInService`, `Nuclear.CircuitRegulation`: main circuits in service.
* `materialRegulations`, `circuitRegulations`: the texts transcribed so far.

## Main statements

* `Nuclear.FerriticSteel.complies`: the check proves compliance with the material rule.
* `Nuclear.CircuitInService.compliesGiven`: the checks leave only the evidence.

## Implementation notes

France, from the consolidated texts published by INERIS (AIDA), in our own words, **not
reviewed by an expert**; whether a later amendment exists must be checked on Légifrance:

* order of 30 December 2015, annex I, 4.2, first case: level N1, categories I to IV,
  ferritic steel other than bolts (small pipes excluded). The values hold "unless other
  values are required" for other reasons. Strength above the limit is possible with a
  justification: here it must be within the limit. Elongation is taken as a fraction;
* order of 10 November 1999: main primary and secondary circuits of pressurised water
  reactors in service: article 4 (pressure reached), 13-II (flaws), 15-I (interval) and
  15-III (test). Article 15 also asks for inspections and witnesses, article 13 for crack
  removal, and article 4 for a file that justifies the values: all that is evidence. Article 3
  leaves small pipes out of most of the order: the rule here is not for them.

The factors on flaws are used as given factors of margin, for each situation category.
Article 13 asks that the risk be absent with loads multiplied by the factor: here the
analysis gives, for each category, the factor that the part can stand. The extension of
the interval (article 15-I) and earlier tests (article 16) are not modelled. The order of
2015 does not apply its technical articles to containment buildings (article 1).

## Tags

nuclear pressure equipment, ESPN, hydrostatic test, toughness, flaw, regulation
-/

namespace EngFacts

namespace Nuclear

/-- Measured properties of a ferritic steel, weld included. -/
structure FerriticSteel where
  /-- Elongation at break, room temperature, fraction. -/
  elongation : ℚ
  /-- Impact energy at 0 °C, ISO V specimen, J. -/
  impact : ℚ
  /-- Tensile strength, room temperature, MPa. -/
  strength : ℚ

/-- A rule on ferritic steel. -/
structure MaterialRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Least elongation. -/
  elongation : ℚ
  /-- Least impact energy, J. -/
  impact : ℚ
  /-- Strength from which more impact energy is asked, MPa. -/
  highStrength : ℚ
  /-- Least impact energy from that strength, J. -/
  impactHigh : ℚ
  /-- Largest strength, MPa. -/
  strength : ℚ
  /-- Where it is written. -/
  ref : RuleRef

/-- An article of the French order on nuclear pressure equipment. -/
private def espnRef (article : String) : RuleRef where
  issuer := "Minister in charge of nuclear safety"
  identifier := "Arrêté du 30 décembre 2015, équipements sous pression nucléaires"
  edition := "amended by the order of 3 September 2018"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Rules on steel transcribed so far. -/
def materialRegulations : List MaterialRegulation := [
  { country := .france
    name := "arrete-2015-12-30-n1-ferritic-v1"
    elongation := 20 / 100
    impact := 40
    highStrength := 600
    impactHigh := 60
    strength := 800
    ref := espnRef "annex I, 4.2" }]

/-- The rule of a country with this name. -/
def MaterialRegulation.find? (country name : String) : Option MaterialRegulation :=
  materialRegulations.find? fun R => R.country.code == country && R.name == name

/-- Impact energy asked of a steel. -/
def MaterialRegulation.impactFor (R : MaterialRegulation) (s : FerriticSteel) : ℚ :=
  if R.highStrength ≤ s.strength then R.impactHigh else R.impact

/-- The requirement. -/
def MaterialRegulation.Holds (R : MaterialRegulation) (s : FerriticSteel) : Prop :=
  R.elongation ≤ s.elongation ∧ R.impactFor s ≤ s.impact ∧ s.strength ≤ R.strength

instance MaterialRegulation.decidableHolds (R : MaterialRegulation) (s : FerriticSteel) :
    Decidable (R.Holds s) := by
  unfold MaterialRegulation.Holds; infer_instance

/-- As a rule. -/
def MaterialRegulation.rule (R : MaterialRegulation) : Rule FerriticSteel where
  requirements := [⟨R.ref, fun _ => True, R.Holds⟩]

/-- **The check proves compliance** with this rule. -/
theorem FerriticSteel.complies {s : FerriticSteel} {R : MaterialRegulation} (h : R.Holds s) :
    R.rule.Complies s := by
  intro r hr _
  simp only [MaterialRegulation.rule, List.mem_singleton] at hr
  subst hr
  exact h

/-- A value for each category of situation: normal (2), rare (3), very unlikely (4). -/
structure FlawFactors where
  /-- Start of tearing, category 2. -/
  tearing2 : ℚ
  /-- Start of tearing, category 3. -/
  tearing3 : ℚ
  /-- Instability, category 2. -/
  unstable2 : ℚ
  /-- Instability, category 3. -/
  unstable3 : ℚ
  /-- Instability, category 4. -/
  unstable4 : ℚ

/-- Every factor of `f` is at least that of `g`. -/
def FlawFactors.Covers (f g : FlawFactors) : Prop :=
  g.tearing2 ≤ f.tearing2 ∧ g.tearing3 ≤ f.tearing3 ∧ g.unstable2 ≤ f.unstable2 ∧
    g.unstable3 ≤ f.unstable3 ∧ g.unstable4 ≤ f.unstable4

instance FlawFactors.decidableCovers (f g : FlawFactors) : Decidable (f.Covers g) := by
  unfold FlawFactors.Covers; infer_instance

/-- A main circuit in service. Pressures in the same unit, above atmosphere. -/
structure CircuitInService where
  /-- Design pressure. -/
  design : ℚ
  /-- Largest allowed pressure (PS). -/
  allowed : ℚ
  /-- Highest pressure in category 2 situations. -/
  reached2 : ℚ
  /-- Highest pressure in category 3 situations. -/
  reached3 : ℚ
  /-- The same with the unavailable valves that the rule assumes. -/
  reached3Degraded : ℚ
  /-- Pressure of the last test. -/
  test : ℚ
  /-- Years between complete requalifications. -/
  years : ℚ
  /-- Largest load factors with the flaws left in service. -/
  flaws : FlawFactors
  /-- Inspections, crack removal, test without damage, and the rest of the articles. -/
  Remaining : Prop

/-- A rule on main circuits in service. -/
structure CircuitRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Largest pressure in category 2, share of PS. -/
  share2 : ℚ
  /-- Largest pressure in category 3, share of PS. -/
  share3 : ℚ
  /-- The same with unavailable valves. -/
  share3Degraded : ℚ
  /-- Least test pressure, share of the design pressure. -/
  testShare : ℚ
  /-- Largest interval, years. -/
  years : ℚ
  /-- Least factors. -/
  flaws : FlawFactors
  /-- Pressure reached. -/
  pressureRef : RuleRef
  /-- Flaws. -/
  flawRef : RuleRef
  /-- Interval. -/
  intervalRef : RuleRef
  /-- Test. -/
  testRef : RuleRef
  /-- What is left to evidence. -/
  remainingRef : RuleRef

/-- An article of the French order on main circuits in service. -/
private def circuitRef (article : String) : RuleRef where
  issuer := "Ministers in charge of industry and environment"
  identifier := "Arrêté du 10 novembre 1999, circuits primaire et secondaires principaux"
  edition := "amended by the order of 3 September 2018"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Rules on main circuits transcribed so far. -/
def circuitRegulations : List CircuitRegulation := [
  { country := .france
    name := "arrete-1999-11-10-v1"
    share2 := 1
    share3 := 110 / 100
    share3Degraded := 120 / 100
    testShare := 12 / 10
    years := 10
    flaws := ⟨13 / 10, 11 / 10, 2, 16 / 10, 12 / 10⟩
    pressureRef := circuitRef "4-II-c"
    flawRef := circuitRef "13-II"
    intervalRef := circuitRef "15-I"
    testRef := circuitRef "15-III, test pressure"
    remainingRef := circuitRef "4, 13 and 15, other requirements" }]

/-- The rule of a country with this name. -/
def CircuitRegulation.find? (country name : String) : Option CircuitRegulation :=
  circuitRegulations.find? fun R => R.country.code == country && R.name == name

/-- Limits on the pressure reached. -/
def CircuitRegulation.PressureOK (R : CircuitRegulation) (c : CircuitInService) : Prop :=
  c.reached2 ≤ R.share2 * c.allowed ∧ c.reached3 ≤ R.share3 * c.allowed ∧
    c.reached3Degraded ≤ R.share3Degraded * c.allowed

instance CircuitRegulation.decidablePressureOK (R : CircuitRegulation) (c : CircuitInService) :
    Decidable (R.PressureOK c) := by
  unfold CircuitRegulation.PressureOK; infer_instance

/-- All that can be computed. -/
def CircuitRegulation.Check (R : CircuitRegulation) (c : CircuitInService) : Prop :=
  R.PressureOK c ∧ c.flaws.Covers R.flaws ∧ c.years ≤ R.years ∧ R.testShare * c.design ≤ c.test

instance CircuitRegulation.decidableCheck (R : CircuitRegulation) (c : CircuitInService) :
    Decidable (R.Check c) := by
  unfold CircuitRegulation.Check; infer_instance

/-- As a rule. -/
def CircuitRegulation.rule (R : CircuitRegulation) : Rule CircuitInService where
  requirements := [
    ⟨R.pressureRef, fun _ => True, R.PressureOK⟩,
    ⟨R.flawRef, fun _ => True, fun c => c.flaws.Covers R.flaws⟩,
    ⟨R.intervalRef, fun _ => True, fun c => c.years ≤ R.years⟩,
    ⟨R.testRef, fun _ => True, fun c => R.testShare * c.design ≤ c.test⟩,
    ⟨R.remainingRef, fun _ => True, fun c => c.Remaining⟩]

/-- **The check leaves only the evidence.** -/
theorem CircuitInService.compliesGiven {c : CircuitInService} {R : CircuitRegulation}
    (h : R.Check c) : R.rule.CompliesGiven [R.remainingRef] c := by
  intro r hr he _
  simp only [CircuitRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · simp at he

end Nuclear

end EngFacts
