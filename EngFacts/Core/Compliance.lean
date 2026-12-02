/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Country

/-!
# Compliance with laws, regulations and standards

Engineering builds on mathematics and physics, but in many domains what
establishes that something is acceptable is that it **respects a rule**: a
national law, an international regulation, a technical standard. This module
makes compliance a kind of claim of its own, separate from claims about a
physical model.

A rule is written by people, and says where it applies. Some of its
requirements can be computed; others are established by evidence (a test, an
inspection, the signature of a qualified person). Both appear here, and the
second kind always stays visible as a hypothesis.

## Main definitions

* `RuleRef`: the exact text meant (issuer, identifier, edition, clause,
  jurisdiction).
* `Requirement Case`, `Rule Case`: requirements on a type of cases, each with
  its scope of application.
* `Rule.Complies`: every applicable requirement is met.
* `Rule.CompliesGiven`: the same, except for requirements left to evidence.
* `Rule.Guarantees`, `Rule.AtLeastAsStrictAs`: how a rule relates to a property
  of a model and to another rule.

## Main statements

* `Rule.CompliesGiven.complies`: checks plus evidence give compliance.
* `Rule.Guarantees.of_stricter`, `Rule.AtLeastAsStrictAs.trans`.

## Implementation notes

A proof of `Complies` is about the **Lean transcription** of a rule. It does
not show that the transcription is faithful, that the case data are true,
that the rule is in force at the place and date, or that an authority agrees.
Compliance does not imply physical safety, and a safe design need not comply:
either direction needs its own theorem (`Guarantees`). Rules are data of type
`Rule`; none is built in. Only `Core.Country` and Lean core are imported.

## Tags

regulation, standard, law, compliance, design code
-/

namespace EngFacts

/-- The legal force of a text. -/
inductive LegalForce where
  /-- Law, regulation or decision that must be followed. -/
  | binding
  /-- Guide: other means are accepted if justified. -/
  | recommendation
  /-- Standard: followed when a law or contract refers to it. -/
  | standard
  deriving DecidableEq, Repr

/-- The exact text a requirement comes from. Two editions are two texts. -/
structure RuleRef where
  /-- Who issued it (parliament, agency, standards body). -/
  issuer : String
  /-- Identifier of the law or standard. -/
  identifier : String
  /-- Edition, version or consolidation date. -/
  edition : String
  /-- Article or clause. -/
  clause : String
  /-- Where it has legal force; a standard may have none by itself. -/
  jurisdiction : Jurisdiction
  /-- Its legal force. -/
  force : LegalForce
  deriving DecidableEq, Repr

/-- One requirement of a rule, on cases of type `Case`. -/
structure Requirement (Case : Type) where
  /-- Where the requirement is written. -/
  ref : RuleRef
  /-- The cases it covers. -/
  Applies : Case → Prop
  /-- What it demands of the cases it covers. -/
  Holds : Case → Prop

/-- A rule: a list of requirements. -/
structure Rule (Case : Type) where
  /-- The requirements, possibly from several texts. -/
  requirements : List (Requirement Case)

namespace Rule

variable {Case : Type}

/-- **Compliance**: every requirement that applies to the case is met. A case
outside the scope of every requirement complies vacuously: check `Applies`. -/
def Complies (R : Rule Case) (c : Case) : Prop :=
  ∀ r ∈ R.requirements, r.Applies c → r.Holds c

/-- Compliance except for the requirements whose reference is in `evidence`,
which are established outside Lean. -/
def CompliesGiven (R : Rule Case) (evidence : List RuleRef) (c : Case) : Prop :=
  ∀ r ∈ R.requirements, r.ref ∉ evidence → r.Applies c → r.Holds c

/-- **Checks plus evidence give compliance.** The hypothesis `he` is exactly
what the evidence has to establish. -/
theorem CompliesGiven.complies {R : Rule Case} {evidence : List RuleRef} {c : Case}
    (h : R.CompliesGiven evidence c)
    (he : ∀ r ∈ R.requirements, r.ref ∈ evidence → r.Applies c → r.Holds c) :
    R.Complies c := fun r hr ha =>
  if hm : r.ref ∈ evidence then he r hr hm ha else h r hr hm ha

/-- Compliance without evidence is compliance. -/
theorem compliesGiven_nil {R : Rule Case} {c : Case} :
    R.CompliesGiven [] c ↔ R.Complies c :=
  ⟨fun h r hr => h r hr (by simp), fun h r hr _ => h r hr⟩

/-- Complying with `R` is enough for the property `P`, for example a statement
about a physical model. Never automatic: it has to be proved. -/
def Guarantees (R : Rule Case) (P : Case → Prop) : Prop := ∀ c, R.Complies c → P c

/-- Complying with `R` implies complying with `S`. -/
def AtLeastAsStrictAs (R S : Rule Case) : Prop := R.Guarantees S.Complies

/-- Every rule is at least as strict as itself. -/
theorem AtLeastAsStrictAs.refl (R : Rule Case) : R.AtLeastAsStrictAs R := fun _ h => h

/-- Strictness is transitive. -/
theorem AtLeastAsStrictAs.trans {R S T : Rule Case} (h₁ : R.AtLeastAsStrictAs S)
    (h₂ : S.AtLeastAsStrictAs T) : R.AtLeastAsStrictAs T := fun c h => h₂ c (h₁ c h)

/-- A stricter rule guarantees whatever the weaker one guarantees. -/
theorem Guarantees.of_stricter {R S : Rule Case} {P : Case → Prop}
    (h : S.Guarantees P) (hRS : R.AtLeastAsStrictAs S) : R.Guarantees P :=
  fun c hc => h c (hRS c hc)

end Rule

end EngFacts
