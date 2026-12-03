/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reinforced concrete beams

## Main definitions

* `Concrete.Section`, `Concrete.Section.Check`: rectangular section with steel on one side.

## Main statements

* `Concrete.Section.force_balance`: concrete and steel forces are equal.
* `Concrete.Section.steel_yields`: **the steel yields before the concrete fails** (a warning).
* `Concrete.Section.moment_le`: the section carries the moment, **also with stronger concrete**.

## Implementation notes

Plane sections, a uniform block of stress in the concrete, no tension in the concrete, ideal steel.
The numbers of the block (`stress`, `ratio`, `strain`) are parameters: a law or standard gives them.
Shear, cracks, deflection and fire are not covered. **This is not a check against any standard.**

## Tags

reinforced concrete, bending, ductility
-/

namespace Englib

namespace Concrete

/-- A rectangular section with steel on the tension side, in consistent units. -/
structure Section where
  /-- Width. -/
  width : ℚ
  /-- Depth of the steel. -/
  depth : ℚ
  /-- Area of steel. -/
  steel : ℚ
  /-- Yield stress of the steel. -/
  yield : ℚ
  /-- Modulus of the steel. -/
  modulus : ℚ
  /-- Uniform stress of the concrete block. -/
  stress : ℚ
  /-- Depth of the block over the depth of the compressed zone. -/
  ratio : ℚ
  /-- Strain at which concrete fails. -/
  strain : ℚ
  /-- Moment to carry. -/
  moment : ℚ

namespace Section

variable (c : Section)

/-- Depth of the compressed zone. -/
def axis : ℚ := c.steel * c.yield / (c.ratio * c.width * c.stress)

/-- Moment that the section can carry. -/
def capacity : ℚ := c.steel * c.yield * (c.depth - c.ratio * c.axis / 2)

/-- Strain of the steel when the concrete fails (plane section). -/
def steelStrain : ℚ := c.strain * (c.depth - c.axis) / c.axis

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < c.width ∧ 0 < c.depth ∧ 0 < c.steel ∧ 0 < c.yield ∧ 0 < c.modulus ∧ 0 < c.stress ∧
    0 < c.ratio ∧ c.ratio ≤ 1 ∧ 0 < c.strain

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ c.yield / c.modulus ≤ c.steelStrain ∧ c.moment ≤ c.capacity

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

theorem axis_pos (h : c.Sound) : 0 < c.axis := by
  obtain ⟨h1, -, h3, h4, -, h6, h7, -, -⟩ := h
  unfold axis
  positivity

/-- **Concrete and steel forces are equal.** -/
theorem force_balance (h : c.Sound) :
    c.ratio * c.axis * c.width * c.stress = c.steel * c.yield := by
  obtain ⟨h1, -, -, -, -, h6, h7, -, -⟩ := h
  unfold axis
  field_simp

/-- The steel is in tension and **yields before the concrete fails**. -/
theorem steel_yields (h : c.Check) : c.axis < c.depth ∧ c.yield ≤ c.modulus * c.steelStrain := by
  obtain ⟨hs, hy, -⟩ := h
  have hx := axis_pos hs
  obtain ⟨-, -, -, h4, h5, -, -, -, h9⟩ := hs
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hp : 0 < c.yield / c.modulus := div_pos h4 h5
    have : c.steelStrain ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h9.le (by linarith [not_lt.mp hn])) hx.le
    linarith
  · rwa [div_le_iff₀' h5] at hy

/-- Stronger concrete gives a smaller compressed zone. -/
theorem axis_anti (h : c.Sound) {f : ℚ} (hf : c.stress ≤ f) :
    ({ c with stress := f } : Section).axis ≤ c.axis := by
  obtain ⟨h1, -, h3, h4, -, h6, h7, -, -⟩ := h
  unfold axis
  simp only
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hf (by positivity))

/-- **The section carries the moment, also with stronger concrete.** -/
theorem moment_le (h : c.Check) {f : ℚ} (hf : c.stress ≤ f) :
    c.moment ≤ ({ c with stress := f } : Section).capacity := by
  obtain ⟨hs, -, hm⟩ := h
  have ha := axis_anti hs hf
  obtain ⟨-, -, h3, h4, -, -, h7, -, -⟩ := hs
  refine hm.trans ?_
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha h7.le)
    (mul_pos h3 h4).le
  unfold capacity
  simp only
  linarith

end Section

end Concrete

end Englib
