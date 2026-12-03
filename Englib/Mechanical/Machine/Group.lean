/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Groups of bolts and welds

## Main definitions

* `Group.Joint`: bolts, or short pieces of weld, under a force and a moment in their plane.
* `Group.Joint.Check`: exact check.

## Main statements

* `Group.Joint.force_x`, `force_y`, `moment`: **the stresses balance the load**.
* `Group.Joint.ok`: what the check proves.

## Implementation notes

Elastic: the plate is rigid, and all pieces are equally stiff per area. A weld is cut in short
pieces. **No standard is checked.**

## Tags

bolt group, weld, joint
-/

open Finset

namespace Englib

namespace Group

/-- Joint of `n` pieces under a force `(fx, fy)` at the centre and a moment `m`. -/
structure Joint (n : ℕ) (K : Type) where
  /-- Area of each piece. -/
  area : Fin n → K
  /-- Position of each piece, from the centre. -/
  x : Fin n → K
  /-- Position of each piece, from the centre. -/
  y : Fin n → K
  /-- Force. -/
  fx : K
  /-- Force. -/
  fy : K
  /-- Moment. -/
  m : K

namespace Joint

variable {n : ℕ} {K : Type} [Field K] (c : Joint n K)

/-- Total area. -/
def total : K := ∑ i, c.area i

/-- Polar moment of the areas. -/
def polar : K := ∑ i, c.area i * (c.x i ^ 2 + c.y i ^ 2)

/-- The positions are measured from the centre of the areas. -/
def Centred : Prop := ∑ i, c.area i * c.x i = 0 ∧ ∑ i, c.area i * c.y i = 0

/-- Stress of a piece. -/
def sx (i : Fin n) : K := c.fx / c.total - c.m / c.polar * c.y i

/-- Stress of a piece. -/
def sy (i : Fin n) : K := c.fy / c.total + c.m / c.polar * c.x i

variable {c}

/-- **The stresses balance the force.** -/
theorem force_x (h : c.Centred) (ht : c.total ≠ 0) : ∑ i, c.area i * c.sx i = c.fx := by
  have e (i : Fin n) : c.area i * c.sx i =
      c.fx / c.total * c.area i - c.m / c.polar * (c.area i * c.y i) := by
    unfold sx
    ring
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum, ← mul_sum, h.2, mul_zero, sub_zero]
  exact div_mul_cancel₀ _ ht

/-- **The stresses balance the force.** -/
theorem force_y (h : c.Centred) (ht : c.total ≠ 0) : ∑ i, c.area i * c.sy i = c.fy := by
  have e (i : Fin n) : c.area i * c.sy i =
      c.fy / c.total * c.area i + c.m / c.polar * (c.area i * c.x i) := by
    unfold sy
    ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum, ← mul_sum, h.1, mul_zero, add_zero]
  exact div_mul_cancel₀ _ ht

/-- **The stresses balance the moment.** -/
theorem moment (h : c.Centred) (hp : c.polar ≠ 0) :
    ∑ i, c.area i * (c.x i * c.sy i - c.y i * c.sx i) = c.m := by
  have e (i : Fin n) : c.area i * (c.x i * c.sy i - c.y i * c.sx i) =
      c.fy / c.total * (c.area i * c.x i) - c.fx / c.total * (c.area i * c.y i) +
        c.m / c.polar * (c.area i * (c.x i ^ 2 + c.y i ^ 2)) := by
    unfold sx sy
    ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, h.1, h.2, mul_zero, mul_zero, sub_zero, zero_add]
  exact div_mul_cancel₀ _ hp

/-- **Exact check**: the stress of every piece is at most `allowed`. -/
def Check (c : Joint n ℚ) (allowed : ℚ) : Prop :=
  (∀ i, 0 < c.area i) ∧ 0 < c.polar ∧ 0 < c.total ∧ c.Centred ∧ 0 ≤ allowed ∧
    ∀ i, c.sx i ^ 2 + c.sy i ^ 2 ≤ allowed ^ 2

instance decidableCentred (c : Joint n ℚ) : Decidable c.Centred := by
  unfold Centred; infer_instance

instance decidableCheck (c : Joint n ℚ) (allowed : ℚ) : Decidable (c.Check allowed) := by
  unfold Check; infer_instance

/-- **The stresses balance the load and are allowed.** -/
theorem ok {c : Joint n ℚ} {allowed : ℚ} (h : c.Check allowed) :
    ∑ i, c.area i * c.sx i = c.fx ∧ ∑ i, c.area i * c.sy i = c.fy ∧
      ∑ i, c.area i * (c.x i * c.sy i - c.y i * c.sx i) = c.m ∧
      ∀ i, c.sx i ^ 2 + c.sy i ^ 2 ≤ allowed ^ 2 :=
  ⟨force_x h.2.2.2.1 h.2.2.1.ne', force_y h.2.2.2.1 h.2.2.1.ne', moment h.2.2.2.1 h.2.1.ne',
    h.2.2.2.2.2⟩

end Joint

end Group

end Englib
