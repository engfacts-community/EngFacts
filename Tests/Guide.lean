/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# A rod that holds a weight

The example of `docs/beginners-guide.md`.
-/

namespace Englib

/-- A straight rod that holds a weight, in consistent units (for example N and mm). -/
structure Rod where
  /-- Largest weight. -/
  load : ℚ
  /-- Area of the cut across the rod. -/
  area : ℚ
  /-- Largest allowed stress (force per area). -/
  allowed : ℚ

/-- The rule: the numbers make sense, and the stress is allowed. -/
def Rod.Check (r : Rod) : Prop :=
  0 < r.area ∧ r.load ≤ r.allowed * r.area

/-- Lean can decide the rule for any given rod. -/
instance Rod.decidableCheck (r : Rod) : Decidable r.Check := by
  unfold Rod.Check
  infer_instance

/-- **Every weight up to the largest one gives an allowed stress.** Simple pull only: bending,
holes, rust and repeated loads are not covered. -/
theorem Rod.stress_le {r : Rod} (h : r.Check) {weight : ℝ} (hw : weight ≤ r.load) :
    weight / r.area ≤ r.allowed := by
  have area_pos : (0 : ℝ) < r.area := by exact_mod_cast h.1
  have strong : (r.load : ℝ) ≤ r.allowed * r.area := by exact_mod_cast h.2
  rw [div_le_iff₀ area_pos]
  exact hw.trans strong

/-- A good rod is accepted, and one that is too thin is refused. -/
example : (⟨1000, 20, 60⟩ : Rod).Check ∧ ¬ (⟨1000, 10, 60⟩ : Rod).Check := by
  decide +kernel

end Englib
