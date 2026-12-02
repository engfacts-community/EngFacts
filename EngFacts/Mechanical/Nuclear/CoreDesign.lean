/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.CriticalitySafety
import Mathlib.Order.Monotone.Defs

/-!
# Neutronic design of a reactor core, by country

Feedback coefficients and shutdown. A national text enters as data
(`CoreDesignRegulation`).

## Main definitions

* `Nuclear.CoreDesign`: coefficients and shutdown configurations of a core.
* `Nuclear.CoreDesignRegulation.rule`, `Nuclear.coreDesignRegulations`.
* `Nuclear.Feedback`: reactivity from moderator temperature, void and fuel.

## Main statements

* `Nuclear.Feedback.reactivity_strictAnti`: **from the design rule to the model**:
  negative coefficients make reactivity fall when the power rises.
* `Nuclear.Feedback.equilibrium_unique`, `reactivity_neg_iff`: at most one
  power is in balance; above it the reactivity is negative.
* `Nuclear.CoreDesign.compliesGiven`: checks leave only the evidence.
* `Nuclear.CoreDesign.safe_keff_lt_one`: subcritical in the safe state.

## Implementation notes

France: guide ASN no. 22, version of 18 July 2017, articles 6.1.2 (in part) and
6.1.3, in our own words. It is a **recommendation** (chapter I.4): other means
are accepted if justified, so a failed check is not a breach of law. It says
nothing of the size of the coefficients or of the margin: the signs are
checked and the margin is a parameter, with evidence. Later versions were not
searched. The rare returns to criticality of 6.1.2 are not modelled.

The model is static and linear, with temperatures and void that rise with
power. It proves self-correction, not the dynamic stability the guide asks
for, which stays evidence. Not reviewed by a reactor physicist.

## Tags

nuclear engineering, reactivity coefficient, void coefficient, shutdown, design
-/

namespace EngFacts

namespace Nuclear

/-- A core design. `S` is the type of its states. -/
structure CoreDesign (S : Type) where
  /-- The core is critical in the state. -/
  Critical : S → Prop
  /-- From hot zero power to nominal conditions. -/
  Operating : S → Prop
  /-- Void coefficient of the primary coolant. -/
  void : S → ℝ
  /-- Moderator temperature coefficient, with the rods where they are. -/
  moderator : S → ℝ
  /-- Void effect in incidents and accidents, for each state of those. -/
  accidentVoid : S → ℝ
  /-- The state is one of an incident or accident. -/
  Accident : S → Prop
  /-- Some rods are inserted in the state, temporarily and with justification. -/
  JustifiedInsertion : S → Prop
  /-- The rods are all up. -/
  RodsUp : S → Prop
  /-- Feedback makes the core intrinsically stable at every power. -/
  IntrinsicallyStable : Prop
  /-- Two independent, diverse means of shutdown, one of them fast. -/
  TwoMeans : Prop
  /-- Configurations up to the controlled state. -/
  controlled : List Configuration
  /-- Configurations of the safe state. -/
  safe : List Configuration

variable {S : Type}

/-- The void coefficient is negative wherever the core is critical. -/
def CoreDesign.VoidOK (c : CoreDesign S) : Prop := ∀ s, c.Critical s → c.void s < 0

/-- The moderator coefficient is negative in operation; in any state where
rods are not all up, their insertion is justified. -/
def CoreDesign.ModeratorOK (c : CoreDesign S) : Prop :=
  ∀ s, c.Operating s → c.moderator s < 0 ∧ (c.RodsUp s ∨ c.JustifiedInsertion s)

/-- The void effect is negative in incidents and accidents. -/
def CoreDesign.AccidentOK (c : CoreDesign S) : Prop := ∀ s, c.Accident s → c.accidentVoid s < 0

/-- Subcritical up to the controlled state, uncertainties included; with a margin in the safe
state. -/
def CoreDesign.ShutdownOK (c : CoreDesign S) : Prop :=
  (∀ x ∈ c.controlled, x.keffCalc + x.uncertainty < 1) ∧ ∀ x ∈ c.safe, x.Below

/-- The margin of the safe state is adequate. -/
def CoreDesign.MarginOK (c : CoreDesign S) : Prop := ∀ x ∈ c.safe, x.MarginJustified

/-- References of a national text that has these requirements. -/
structure CoreDesignRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Intrinsic stability. -/
  stableRef : RuleRef
  /-- Void coefficient. -/
  voidRef : RuleRef
  /-- Moderator coefficient. -/
  moderatorRef : RuleRef
  /-- Void effect in accidents. -/
  accidentRef : RuleRef
  /-- Two means of shutdown. -/
  meansRef : RuleRef
  /-- Subcriticality. -/
  shutdownRef : RuleRef
  /-- Adequate margin. -/
  marginRef : RuleRef

/-- An article of the French guide no. 22. -/
private def guideRef (article : String) : RuleRef where
  issuer := "Autorité de sûreté nucléaire (ASN)"
  identifier := "Guide no. 22, conception des réacteurs à eau sous pression"
  edition := "18 July 2017"
  clause := article
  jurisdiction := .country .france
  force := .recommendation

/-- Regulations and guides transcribed so far. -/
def coreDesignRegulations : List CoreDesignRegulation := [
  { country := .france
    name := "asn-guide-22-v1"
    stableRef := guideRef "6.1.3, stability"
    voidRef := guideRef "6.1.3, void coefficient"
    moderatorRef := guideRef "6.1.3, moderator coefficient"
    accidentRef := guideRef "6.1.3, void effect in accidents"
    meansRef := guideRef "6.1.2, two means"
    shutdownRef := guideRef "6.1.2, subcriticality"
    marginRef := guideRef "6.1.2, margin" }]

/-- A regulation as a rule. -/
def CoreDesignRegulation.rule (R : CoreDesignRegulation) (S : Type) : Rule (CoreDesign S) where
  requirements := [
    ⟨R.stableRef, fun _ => True, fun c => c.IntrinsicallyStable⟩,
    ⟨R.voidRef, fun _ => True, CoreDesign.VoidOK⟩,
    ⟨R.moderatorRef, fun _ => True, CoreDesign.ModeratorOK⟩,
    ⟨R.accidentRef, fun _ => True, CoreDesign.AccidentOK⟩,
    ⟨R.meansRef, fun _ => True, fun c => c.TwoMeans⟩,
    ⟨R.shutdownRef, fun _ => True, CoreDesign.ShutdownOK⟩,
    ⟨R.marginRef, fun _ => True, CoreDesign.MarginOK⟩]

/-- What is left to evidence. -/
def CoreDesignRegulation.evidence (R : CoreDesignRegulation) : List RuleRef :=
  [R.stableRef, R.meansRef, R.marginRef]

/-- **The checks leave only `R.evidence`.** -/
theorem CoreDesign.compliesGiven {c : CoreDesign S} {R : CoreDesignRegulation} (hv : c.VoidOK)
    (hm : c.ModeratorOK) (ha : c.AccidentOK) (hs : c.ShutdownOK) :
    (R.rule S).CompliesGiven R.evidence c := by
  intro r hr he _
  simp only [CoreDesignRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [CoreDesignRegulation.evidence] at he
  · exact hv
  · exact hm
  · exact ha
  · simp [CoreDesignRegulation.evidence] at he
  · exact hs
  · simp [CoreDesignRegulation.evidence] at he

/-- In the safe state the core is subcritical if the uncertainty is correct. -/
theorem CoreDesign.safe_keff_lt_one {c : CoreDesign S} (h : c.ShutdownOK) {x : Configuration}
    (hx : x ∈ c.safe) (hu : x.keffTrue ≤ x.keffCalc + x.uncertainty) : x.keffTrue < 1 := by
  have h1 : ((x.keffCalc + x.uncertainty : ℚ) : ℝ) ≤ ((1 - x.margin : ℚ) : ℝ) := by
    exact_mod_cast (h.2 x hx).2
  have h2 : (0 : ℝ) < x.margin := by exact_mod_cast (h.2 x hx).1
  push_cast at h1
  linarith

/-- Reactivity as a function of power, through the moderator, the void and the fuel. -/
structure Feedback where
  /-- Reactivity without feedback. -/
  external : ℝ
  /-- Moderator temperature coefficient. -/
  moderator : ℝ
  /-- Void coefficient. -/
  void : ℝ
  /-- Fuel temperature (Doppler) coefficient. -/
  fuel : ℝ
  /-- Moderator temperature at a power. -/
  moderatorTemp : ℝ → ℝ
  /-- Void fraction at a power. -/
  voidFraction : ℝ → ℝ
  /-- Fuel temperature at a power. -/
  fuelTemp : ℝ → ℝ

namespace Feedback

variable (f : Feedback)

/-- Reactivity at power `P`. -/
def reactivity (P : ℝ) : ℝ :=
  f.external + f.moderator * f.moderatorTemp P + f.void * f.voidFraction P + f.fuel * f.fuelTemp P

/-- **Negative coefficients make reactivity fall when power rises.** -/
theorem reactivity_strictAnti (hm : f.moderator < 0) (hv : f.void < 0) (hf : f.fuel ≤ 0)
    (tm : StrictMono f.moderatorTemp) (tv : Monotone f.voidFraction) (tf : Monotone f.fuelTemp) :
    StrictAnti f.reactivity := by
  intro P Q h
  have h1 := mul_lt_mul_of_neg_left (tm h) hm
  have h2 := mul_le_mul_of_nonpos_left (tv h.le) hv.le
  have h3 := mul_le_mul_of_nonpos_left (tf h.le) hf
  unfold reactivity
  linarith

/-- At most one power is in balance. -/
theorem equilibrium_unique (h : StrictAnti f.reactivity) {P Q : ℝ} (hP : f.reactivity P = 0)
    (hQ : f.reactivity Q = 0) : P = Q := h.injective (hP.trans hQ.symm)

/-- Above the balance the reactivity is negative: **the power is pushed back**. -/
theorem reactivity_neg_iff (h : StrictAnti f.reactivity) {P₀ P : ℝ} (h₀ : f.reactivity P₀ = 0) :
    f.reactivity P < 0 ↔ P₀ < P := by
  rw [← h₀]
  exact h.lt_iff_gt

end Feedback

end Nuclear

end EngFacts
