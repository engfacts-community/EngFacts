/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating boxes (barges)

## Main definitions

* `Floating.Barge`, `Floating.Barge.Check`: exact check of stability.

## Main statements

* `Floating.area`, `side`, `height`: water displaced by a tilted box.
* `Floating.arm_eq`: lever of the righting moment.
* `Floating.Barge.arm_pos`: **pushed to any tilt up to the limit, the barge comes back**.

## Implementation notes

Box shape, calm water, fixed cargo (no free liquid), tilt sideways. `t` is the tangent of the
tilt. The formulas hold while the deck stays dry and the bottom stays wet, which the check asks.

## Tags

ship stability, metacentre, barge
-/

namespace Englib

namespace Floating

open intervalIntegral

/-- The displaced area does not change with the tilt. -/
theorem area (B T t : ℝ) : ∫ y in (-(B / 2))..(B / 2), (T + t * y) = B * T := by
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_id,
    integral_const, smul_eq_mul]
  ring

/-- First moment of the displaced area, sideways. -/
theorem side (B T t : ℝ) (hT : T ≠ 0) :
    ∫ y in (-(B / 2))..(B / 2), y * (T + t * y) = B * T * (B ^ 2 / (12 * T) * t) := by
  have e : ∀ y : ℝ, y * (T + t * y) = T * y ^ 1 + t * y ^ 2 := fun y => by ring
  simp_rw [e]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul,
    integral_pow, integral_pow]
  push_cast
  field_simp
  ring

/-- First moment of the displaced area, upwards. -/
theorem height (B T t : ℝ) (hT : T ≠ 0) :
    ∫ y in (-(B / 2))..(B / 2), (T + t * y) ^ 2 / 2 =
      B * T * (T / 2 + B ^ 2 / (12 * T) * t ^ 2 / 2) := by
  have e : ∀ y : ℝ, (T + t * y) ^ 2 / 2 = T ^ 2 / 2 + (T * t * y ^ 1 + t ^ 2 / 2 * y ^ 2) :=
    fun y => by ring
  simp_rw [e]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul,
    integral_pow, integral_pow, integral_const, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Lever** between weight (height `g`) and buoyancy (position `(yb, zb)`), for the tilt with
cosine `c` and tangent `t`. -/
theorem arm_eq {B T t c g yb zb : ℝ} (hy : yb = B ^ 2 / (12 * T) * t)
    (hz : zb = T / 2 + B ^ 2 / (12 * T) * t ^ 2 / 2) :
    c * yb + c * t * (zb - g) =
      c * t * (T / 2 + B ^ 2 / (12 * T) - g + B ^ 2 / (12 * T) * t ^ 2 / 2) := by
  rw [hy, hz]
  ring

/-- A barge, in consistent units. -/
structure Barge where
  /-- Length. -/
  length : ℚ
  /-- Breadth. -/
  breadth : ℚ
  /-- Height of the deck above the bottom. -/
  deck : ℚ
  /-- Mass. -/
  mass : ℚ
  /-- Height of the centre of mass above the bottom. -/
  centre : ℚ
  /-- Density of the water. -/
  water : ℚ
  /-- Largest tilt (tangent). -/
  tilt : ℚ
  /-- Smallest allowed metacentric height. -/
  margin : ℚ

namespace Barge

variable (b : Barge)

/-- Draft: the water displaced weighs as much as the barge. -/
def draft : ℚ := b.mass / (b.water * b.length * b.breadth)

/-- Metacentric height. -/
def metacentric : ℚ := b.draft / 2 + b.breadth ^ 2 / (12 * b.draft) - b.centre

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < b.length ∧ 0 < b.breadth ∧ 0 < b.mass ∧ 0 < b.water ∧ 0 ≤ b.tilt ∧ 0 < b.margin

instance decidableSound : Decidable b.Sound := by unfold Sound; infer_instance

/-- **Exact check**: dry deck, wet bottom, stability. -/
def Check : Prop :=
  b.Sound ∧ b.draft + b.breadth / 2 * b.tilt ≤ b.deck ∧ b.breadth / 2 * b.tilt ≤ b.draft ∧
    b.margin ≤ b.metacentric

instance decidableCheck : Decidable b.Check := by unfold Check; infer_instance

variable {b}

theorem draft_pos (h : b.Sound) : 0 < b.draft := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  unfold draft
  positivity

/-- **The barge comes back** from any tilt `t` up to the limit: the lever is positive. -/
theorem arm_pos (h : b.Check) {t c yb zb : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hy : yb = (b.breadth : ℝ) ^ 2 / (12 * b.draft) * t)
    (hz : zb = (b.draft : ℝ) / 2 + (b.breadth : ℝ) ^ 2 / (12 * b.draft) * t ^ 2 / 2) :
    0 < c * yb + c * t * (zb - b.centre) := by
  have hd : (0 : ℝ) < b.draft := by exact_mod_cast draft_pos h.1
  have hm : (0 : ℝ) < b.metacentric := by exact_mod_cast h.1.2.2.2.2.2.trans_le h.2.2.2
  have e : (b.metacentric : ℝ) =
      (b.draft : ℝ) / 2 + (b.breadth : ℝ) ^ 2 / (12 * b.draft) - b.centre := by
    unfold metacentric
    push_cast
    rfl
  rw [arm_eq hy hz, ← e]
  have : 0 ≤ (b.breadth : ℝ) ^ 2 / (12 * b.draft) * t ^ 2 / 2 := by positivity
  have hct := mul_pos hc ht
  positivity

/-- The deck stays dry and the bottom wet, at every point `y` of the breadth. -/
theorem dry_wet (h : b.Check) {t y : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ b.tilt)
    (hy : |y| ≤ b.breadth / 2) : 0 ≤ b.draft + t * y ∧ b.draft + t * y ≤ b.deck := by
  obtain ⟨⟨-, hB, -, -, -, -⟩, h1, h2, -⟩ := h
  have hB' : (0 : ℝ) < b.breadth := by exact_mod_cast hB
  have h1' : (b.draft : ℝ) + b.breadth / 2 * b.tilt ≤ b.deck := by exact_mod_cast h1
  have h2' : (b.breadth : ℝ) / 2 * b.tilt ≤ b.draft := by exact_mod_cast h2
  have hm : |t * y| ≤ b.tilt * (b.breadth / 2) := by
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul ht hy (abs_nonneg _) (ht0.trans ht)
  obtain ⟨a, c⟩ := abs_le.mp hm
  constructor <;> linarith

end Barge

end Floating

end Englib
