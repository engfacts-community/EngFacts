/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import EngFacts.Mechanical.Nuclear.Multiplication
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Insert

/-!
# Criticality safety cases and the regulations they follow

The rule is generic: no accident from one anomaly, conditions on two
anomalies, and `k_eff` below `1` with a justified margin. A national text
enters as data (`CriticalityRegulation`).

## Main definitions

* `Nuclear.Configuration`, `Nuclear.CriticalityCase`.
* `Nuclear.CriticalityRegulation`, `Nuclear.criticalityRegulations`: the
  regulations transcribed so far, by country and name.
* `Nuclear.CriticalityRegulation.rule`: a regulation as a `Rule`.

## Main statements

* `Nuclear.criticality_compliesGiven`: exact checks of `k_eff` give compliance
  except for `CriticalityRegulation.evidence`.
* `Nuclear.keff_lt_one`, `Nuclear.generation_le_of_complies`: **from the law to
  the model**: compliance, with correct uncertainties, bounds the neutron
  population of `Nuclear.generation`.

## Implementation notes

France: partial transcription, in our own words, of the annex of decision
2014-DC-0462 of the nuclear safety authority: articles 2-3, 2-4, 3-2.2. Source
read: the French text on AIDA (Ineris), node 34146, on 2 December 2026. Later
amendments were not searched. **It gives no number for the margin**; it asks
for a justified one, so the margin is a parameter, with evidence; only its
sign is checked. "Sufficiently low" probability and independence are evidence.

Not covered: every other article (defence in depth, conservative assumptions,
control modes, organisation, transport), the order of 7 February 2012, and
the reports they ask for. Article 2-4 is applied here to a whole case; the
text speaks of scenarios. The transcription has not been reviewed by a
lawyer or a criticality engineer. A country whose law has another structure
needs more fields.

## Tags

nuclear engineering, criticality, double contingency, regulation, compliance
-/

namespace EngFacts

namespace Nuclear

/-- A normal or abnormal configuration studied for criticality. -/
structure Configuration where
  /-- Calculated `k_eff`. -/
  keffCalc : ℚ
  /-- All calculation uncertainties, added to `keffCalc`. -/
  uncertainty : ℚ
  /-- Margin below `1`. -/
  margin : ℚ
  /-- The margin is sufficient and justified as the regulation asks. -/
  MarginJustified : Prop
  /-- The `k_eff` of the real configuration. -/
  keffTrue : ℝ

/-- `k_eff` with uncertainties is below `1` with the (positive) margin. -/
def Configuration.Below (c : Configuration) : Prop :=
  0 < c.margin ∧ c.keffCalc + c.uncertainty ≤ 1 - c.margin

instance (c : Configuration) : Decidable c.Below := by unfold Configuration.Below; infer_instance

/-- The data of a criticality safety case; `A` is the type of anomalies. -/
structure CriticalityCase (A : Type) where
  /-- The regulation covers the installation. -/
  InScope : Prop
  /-- Configurations studied. -/
  configurations : List Configuration
  /-- A criticality accident can result from these anomalies occurring together. -/
  Accident : Set A → Prop
  /-- The two anomalies are independent. -/
  Independent : A → A → Prop
  /-- The probability of the anomaly is sufficiently low. -/
  LowProbability : A → Prop
  /-- The anomaly is revealed by suitable, reliable means, in time for repair
  or compensatory measures. -/
  Revealed : A → Prop
  /-- The operator justified that `DoubleContingency` cannot be applied. -/
  PrincipleNotApplicable : Prop
  /-- Provisions make the accident scenarios extremely improbable
  with a high degree of confidence. -/
  ExtremelyImprobable : Prop

variable {A : Type}

/-- No accident from one anomaly; two concurrent anomalies that
can cause one are independent, improbable and revealed. -/
def DoubleContingency (c : CriticalityCase A) : Prop :=
  (∀ a, ¬ c.Accident {a}) ∧
  ∀ a b, a ≠ b → c.Accident {a, b} → c.Independent a b ∧
    (c.LowProbability a ∧ c.LowProbability b) ∧ (c.Revealed a ∧ c.Revealed b)

/-- References of a national text that has these four requirements. -/
structure CriticalityRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Principle on one and two anomalies. -/
  contingencyRef : RuleRef
  /-- What replaces it when it cannot be applied. -/
  alternativeRef : RuleRef
  /-- `k_eff` below `1` with a margin. -/
  marginRef : RuleRef
  /-- Justification of the margin. -/
  justificationRef : RuleRef

/-- An article of the annex of the French decision 2014-DC-0462. -/
private def asnRef (article : String) : RuleRef where
  issuer := "Autorité de sûreté nucléaire (ASN)"
  identifier := "Décision 2014-DC-0462, annexe"
  edition := "7 October 2014, approved by the order of 20 November 2014"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Regulations transcribed so far. -/
def criticalityRegulations : List CriticalityRegulation := [
  { country := .france
    name := "asn-2014-dc-0462-v1"
    contingencyRef := asnRef "2-3"
    alternativeRef := asnRef "2-4"
    marginRef := asnRef "3-2.2, first paragraph"
    justificationRef := asnRef "3-2.2, second paragraph" }]

/-- A regulation as a rule. -/
def CriticalityRegulation.rule (R : CriticalityRegulation) (A : Type) :
    Rule (CriticalityCase A) where
  requirements := [
    ⟨R.contingencyRef, fun c => c.InScope ∧ ¬ c.PrincipleNotApplicable, DoubleContingency⟩,
    ⟨R.alternativeRef, fun c => c.InScope ∧ c.PrincipleNotApplicable,
      fun c => c.ExtremelyImprobable⟩,
    ⟨R.marginRef, fun c => c.InScope, fun c => ∀ x ∈ c.configurations, x.Below⟩,
    ⟨R.justificationRef, fun c => c.InScope, fun c => ∀ x ∈ c.configurations, x.MarginJustified⟩]

/-- What is left to evidence. -/
def CriticalityRegulation.evidence (R : CriticalityRegulation) : List RuleRef :=
  [R.contingencyRef, R.alternativeRef, R.justificationRef]

variable {R : CriticalityRegulation}

/-- **Exact checks of `k_eff`** leave only `R.evidence` to establish. -/
theorem criticality_compliesGiven (c : CriticalityCase A)
    (h : ∀ x ∈ c.configurations, x.Below) :
    (R.rule A).CompliesGiven R.evidence c := by
  intro r hr he _
  simp only [CriticalityRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp [CriticalityRegulation.evidence] at he
  · simp [CriticalityRegulation.evidence] at he
  · exact h
  · simp [CriticalityRegulation.evidence] at he

/-- If adding anomalies never prevents an accident (`hmono`), showing that no
pair causes one is enough for `DoubleContingency`. -/
theorem doubleContingency_of_no_pair (c : CriticalityCase A) [Nontrivial A]
    (hmono : ∀ s t, s ⊆ t → c.Accident s → c.Accident t)
    (h : ∀ a b, a ≠ b → ¬ c.Accident {a, b}) : DoubleContingency c := by
  refine ⟨fun a ha => ?_, fun a b hab hacc => absurd hacc (h a b hab)⟩
  obtain ⟨b, hb⟩ := exists_ne a
  exact h a b hb.symm (hmono _ _ (by simp) ha)

/-- Compliance gives the inequality for every configuration. -/
theorem below_of_complies {c : CriticalityCase A} (hc : (R.rule A).Complies c)
    (hs : c.InScope) {x : Configuration} (hx : x ∈ c.configurations) : x.Below :=
  hc ⟨R.marginRef, fun c => c.InScope, fun c => ∀ x ∈ c.configurations, x.Below⟩
    (by simp [CriticalityRegulation.rule]) hs x hx

/-- **From the law to the model**: a compliant configuration whose uncertainty
really covers the calculation error is subcritical, by at least the margin. -/
theorem keff_le {c : CriticalityCase A} (hc : (R.rule A).Complies c)
    (hs : c.InScope) {x : Configuration} (hx : x ∈ c.configurations)
    (hu : x.keffTrue ≤ x.keffCalc + x.uncertainty) : x.keffTrue ≤ 1 - x.margin := by
  have h : ((x.keffCalc + x.uncertainty : ℚ) : ℝ) ≤ ((1 - x.margin : ℚ) : ℝ) := by
    exact_mod_cast (below_of_complies hc hs hx).2
  push_cast at h
  exact hu.trans h

/-- A compliant configuration is subcritical if its uncertainty is correct. -/
theorem keff_lt_one {c : CriticalityCase A} (hc : (R.rule A).Complies c)
    (hs : c.InScope) {x : Configuration} (hx : x ∈ c.configurations)
    (hu : x.keffTrue ≤ x.keffCalc + x.uncertainty) : x.keffTrue < 1 := by
  have hm : (0 : ℝ) < x.margin := by exact_mod_cast (below_of_complies hc hs hx).1
  linarith [keff_le hc hs hx hu]

/-- Its neutron population stays below `n₀ + s / margin` in the generation model. -/
theorem generation_le_of_complies {c : CriticalityCase A} (hc : (R.rule A).Complies c)
    (hs : c.InScope) {x : Configuration} (hx : x ∈ c.configurations)
    (hu : x.keffTrue ≤ x.keffCalc + x.uncertainty) (hk : 0 ≤ x.keffTrue) {s n₀ : ℝ}
    (hs0 : 0 ≤ s) (hn : 0 ≤ n₀) (t : ℕ) :
    generation x.keffTrue s n₀ t ≤ n₀ + s / x.margin :=
  generation_le hk (by exact_mod_cast (below_of_complies hc hs hx).1) (keff_le hc hs hx hu)
    hs0 hn t

end Nuclear

end EngFacts
