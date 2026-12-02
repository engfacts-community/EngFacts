/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Range of validity

A model validated by tests may only be used inside the range of the tests.

## Main definitions

* `Validity.Point`: named parameters of a test or of an application.
* `Validity.InHull`: the application lies between the tests, for every
  parameter. Decidable.
* `ValidatedModel`: a model whose prediction **needs a proof** that the input
  is in its range.

## Main statements

* `Validity.not_inHull_of_lt`, `not_inHull_of_gt`: outside the tests, refused.
* `Validity.not_inHull_of_no_parameters`: tests without parameters are refused.
* `ValidatedModel.le_of_le`: use of the error bound, inside the range only.

## Implementation notes

The range is computed from the tests, so nobody can declare a wider one. It is
checked one parameter at a time (a box): an unusual **combination** of usual
values, or a gap between tests, is not detected. Parameters that were not
recorded cannot be checked: choosing them is an engineering judgement.

## Tags

verification and validation, range of applicability, extrapolation
-/

namespace EngFacts

namespace Validity

/-- Named parameters. -/
abbrev Point := List (String × ℚ)

/-- Parameter `n` with value `v` lies between two tests. -/
def Between (tests : List Point) (n : String) (v : ℚ) : Prop :=
  (∃ t ∈ tests, ∃ x ∈ t, x.1 = n ∧ x.2 ≤ v) ∧ ∃ t ∈ tests, ∃ x ∈ t, x.1 = n ∧ v ≤ x.2

instance (tests : List Point) (n : String) (v : ℚ) : Decidable (Between tests n v) := by
  unfold Between; infer_instance

/-- **In range**: the application has parameters, each between two tests, and
gives every parameter that any test records. -/
def InHull (tests : List Point) (a : Point) : Prop :=
  a ≠ [] ∧ (∀ x ∈ a, Between tests x.1 x.2) ∧ ∀ t ∈ tests, ∀ x ∈ t, ∃ y ∈ a, y.1 = x.1

instance (tests : List Point) (a : Point) : Decidable (InHull tests a) := by
  unfold InHull; infer_instance

/-- Below every test: refused. -/
theorem not_inHull_of_lt {tests : List Point} {a : Point} {x : String × ℚ} (hx : x ∈ a)
    (h : ∀ t ∈ tests, ∀ y ∈ t, y.1 = x.1 → x.2 < y.2) : ¬ InHull tests a := by
  intro ha
  obtain ⟨⟨t, ht, y, hy, e, hle⟩, -⟩ := ha.2.1 x hx
  exact absurd hle (not_le.mpr (h t ht y hy e))

/-- Above every test: refused. -/
theorem not_inHull_of_gt {tests : List Point} {a : Point} {x : String × ℚ} (hx : x ∈ a)
    (h : ∀ t ∈ tests, ∀ y ∈ t, y.1 = x.1 → y.2 < x.2) : ¬ InHull tests a := by
  intro ha
  obtain ⟨-, t, ht, y, hy, e, hle⟩ := ha.2.1 x hx
  exact absurd hle (not_le.mpr (h t ht y hy e))

/-- Tests without parameters define no range: refused. -/
theorem not_inHull_of_no_parameters {tests : List Point} (h : ∀ t ∈ tests, t = []) (a : Point) :
    ¬ InHull tests a := by
  intro ha
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a ha.1
  obtain ⟨⟨t, ht, y, hy, -⟩, -⟩ := ha.2.1 x hx
  rw [h t ht] at hy
  simp at hy

end Validity

/-- A model with a range of validity. -/
structure ValidatedModel (X : Type) where
  /-- The formula. Use `predict`, which asks for the range. -/
  formula : X → ℚ
  /-- The range of validity. -/
  Valid : X → Prop
  /-- Largest relative overprediction inside the range: the real value is at
  least `formula x * (1 - error)`. -/
  error : ℚ

namespace ValidatedModel

variable {X : Type} (m : ValidatedModel X)

/-- **Prediction, only with a proof that `x` is in range.** -/
def predict (x : X) (_ : m.Valid x) : ℚ := m.formula x

/-- The model is right, within its error, inside its range. Evidence. -/
def Correct (real : X → ℚ) : Prop := ∀ x, m.Valid x → m.formula x * (1 - m.error) ≤ real x

/-- A prediction in range, reduced by the error, bounds the real value. -/
theorem le_of_le {real : X → ℚ} (h : m.Correct real) {x : X} (hx : m.Valid x) {q : ℚ}
    (hq : q ≤ m.predict x hx * (1 - m.error)) : q ≤ real x := hq.trans (h x hx)

end ValidatedModel

end EngFacts
