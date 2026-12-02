/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import EngFacts.Core.Redundancy
import EngFacts.Mechanical.Nuclear.DecayHeat
import EngFacts.Mechanical.Thermal.HeatCycle

/-!
# The plant around the reactor

Fuel pool, emergency supplies, redundancy of safety systems, net power.

## Main definitions

* `Nuclear.poolTemp`, `Nuclear.timeToBoil`: a pool that lost its cooling.
* `Nuclear.Store`: water, fuel oil or battery energy used at a bounded rate.
* `Nuclear.PlantDesign`, `Nuclear.PlantRegulation`, `plantRegulations`: rules by country.

## Main statements

* `Nuclear.poolTemp_le`: the pool stays below boiling until `timeToBoil`.
* `Nuclear.Store.lasts`: the store lasts as long as its autonomy.
* `Nuclear.PlantDesign.compliesGiven`.
* `Nuclear.netPower_eq`: reactor heat becomes grid power, house load and waste heat.

## Implementation notes

France: guide ASN no. 22, version of 18 July 2017 (a **recommendation**):
article 4.2.3.1 (single failure) and 4.1.3.1 (autonomy; the 72 hours are given
as good practice), in our own words. Article 4.2.3 also says when active and
passive failures are assumed and which ones may be excluded; that is evidence.

The pool is mixed, loses no heat and no water, and its power never exceeds that
at the start: pessimistic for time, but levels and structures are not covered.

## Tags

nuclear power plant, spent fuel pool, autonomy, single failure criterion
-/

namespace EngFacts

namespace Nuclear

/-- Pool temperature after `t` without cooling, at constant power `P`. -/
def poolTemp (T₀ P mass heatCapacity t : ℚ) : ℚ := T₀ + P * t / (mass * heatCapacity)

/-- Time until the pool boils. -/
def timeToBoil (T₀ boil P mass heatCapacity : ℚ) : ℚ := mass * heatCapacity * (boil - T₀) / P

/-- **Below boiling until `timeToBoil`**, for any power `p` up to `P`. -/
theorem poolTemp_le {T₀ boil P p m c t : ℚ} (hP : 0 < P) (hp : p ≤ P) (hm : 0 < m) (hc : 0 < c)
    (ht : 0 ≤ t) (h : t ≤ timeToBoil T₀ boil P m c) : poolTemp T₀ p m c t ≤ boil := by
  rw [timeToBoil, le_div_iff₀ hP] at h
  have h1 : p * t ≤ (boil - T₀) * (m * c) := by nlinarith [mul_le_mul_of_nonneg_right hp ht]
  have h2 : p * t / (m * c) ≤ boil - T₀ := by rwa [div_le_iff₀ (mul_pos hm hc)]
  unfold poolTemp
  linarith

/-- A store (water, fuel oil, battery) and the largest rate of use. -/
structure Store where
  /-- Amount available. -/
  amount : ℚ
  /-- Largest use per hour. -/
  rate : ℚ

/-- The store covers `hours`. -/
def Store.Covers (s : Store) (hours : ℚ) : Prop := 0 ≤ s.rate ∧ s.rate * hours ≤ s.amount

instance Store.decidableCovers (s : Store) (hours : ℚ) : Decidable (s.Covers hours) := by
  unfold Store.Covers; infer_instance

/-- It lasts: at any earlier time, whatever the use up to the rate, some is left. -/
theorem Store.lasts {s : Store} {hours t use : ℚ} (h : s.Covers hours) (ht : 0 ≤ t)
    (hth : t ≤ hours) (hu : use ≤ s.rate) : use * t ≤ s.amount :=
  ((mul_le_mul_of_nonneg_right hu ht).trans (mul_le_mul_of_nonneg_left hth h.1)).trans h.2

/-- Net electrical power: gross minus house load. -/
def netPower (c : Thermal.HeatCycle ℚ) (house : ℚ) : ℚ := c.work - house

/-- Reactor heat is grid power, house load and waste heat. -/
theorem netPower_eq (c : Thermal.HeatCycle ℚ) (house : ℚ) :
    c.heat = netPower c house + house + c.rejected := by
  unfold netPower Thermal.HeatCycle.work
  ring

/-- A safety system: `needed` out of `installed` identical trains. -/
structure Trains where
  /-- Trains installed. -/
  installed : ℕ
  /-- Trains needed. -/
  needed : ℕ

/-- The safety systems and stores of a plant. -/
structure PlantDesign where
  /-- Systems needed in reference conditions of categories 2 to 4. -/
  systems : List Trains
  /-- Stores for electrical supply and heat sink. -/
  stores : List Store
  /-- Independence of the trains, and the assumptions on active and passive failures. -/
  FailureAssumptions : Prop

/-- Each system works after any single failure. -/
def PlantDesign.SingleFailureOK (p : PlantDesign) : Prop :=
  ∀ s ∈ p.systems, Redundancy.SingleFailure (C := Fin s.installed) (Redundancy.atLeast s.needed)

/-- The exact test: one train more than needed, at least. -/
def PlantDesign.TrainsOK (p : PlantDesign) : Prop := ∀ s ∈ p.systems, s.needed + 1 ≤ s.installed

instance (p : PlantDesign) : Decidable p.TrainsOK := by
  unfold PlantDesign.TrainsOK; infer_instance

/-- The test proves the criterion. -/
theorem PlantDesign.TrainsOK.singleFailure {p : PlantDesign} (h : p.TrainsOK) :
    p.SingleFailureOK := fun s hs =>
  (Redundancy.tolerates_atLeast_iff (by have := h s hs; simp; omega)).mpr
    (by simpa using h s hs)

/-- A regulation or guide with these requirements. -/
structure PlantRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Autonomy, hours. -/
  hours : ℚ
  /-- Single failure. -/
  singleRef : RuleRef
  /-- Assumptions on failures. -/
  assumptionsRef : RuleRef
  /-- Autonomy. -/
  autonomyRef : RuleRef

/-- An article of the French guide no. 22. -/
private def guideRef (article : String) : RuleRef where
  issuer := "Autorité de sûreté nucléaire (ASN)"
  identifier := "Guide no. 22, conception des réacteurs à eau sous pression"
  edition := "18 July 2017"
  clause := article
  jurisdiction := .country .france
  force := .recommendation

/-- Texts transcribed so far. -/
def plantRegulations : List PlantRegulation := [
  { country := .france
    name := "asn-guide-22-plant-v1"
    hours := 72
    singleRef := guideRef "4.2.3.1"
    assumptionsRef := guideRef "4.2.3.2 to 4.2.3.5"
    autonomyRef := guideRef "4.1.3.1, good practice" }]

/-- A regulation as a rule. -/
def PlantRegulation.rule (R : PlantRegulation) : Rule PlantDesign where
  requirements := [
    ⟨R.singleRef, fun _ => True, PlantDesign.SingleFailureOK⟩,
    ⟨R.assumptionsRef, fun _ => True, fun p => p.FailureAssumptions⟩,
    ⟨R.autonomyRef, fun _ => True, fun p => ∀ s ∈ p.stores, s.Covers R.hours⟩]

/-- **The checks leave only the assumptions on failures.** -/
theorem PlantDesign.compliesGiven {p : PlantDesign} {R : PlantRegulation} (h : p.TrainsOK)
    (hs : ∀ s ∈ p.stores, s.Covers R.hours) : R.rule.CompliesGiven [R.assumptionsRef] p := by
  intro r hr he _
  simp only [PlantRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.singleFailure
  · simp at he
  · exact hs

end Nuclear

end EngFacts
