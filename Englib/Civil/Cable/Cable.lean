/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Calculus
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cables and arches

## Main definitions

* `Cable.IsCable`: cable under a uniform load, supports at the same height.
* `Cable.Design`, `Cable.Design.Check`: exact check.

## Main statements

* `Cable.IsCable.eq`: **the shape is a parabola**; `sag`, `tension_sq`.
* `Cable.arch`: **a parabolic arch under a uniform load does not bend**.
* `Cable.Design.ok`: what the check proves.

## Implementation notes

Load uniform along the span (a bridge deck), not along the cable. No wind and no temperature.

## Tags

cable, suspension bridge, arch
-/

namespace Englib

namespace Cable

/-- Height `y` and slope `s` of a cable with horizontal pull `H` and load `w` per unit of span `L`,
both ends at height 0. -/
structure IsCable (H w L : ℝ) (y s : ℝ → ℝ) : Prop where
  /-- Slope. -/
  slope : ∀ x, HasDerivAt y (s x) x
  /-- Vertical balance of a slice. -/
  balance : ∀ x, HasDerivAt s (w / H) x
  /-- First end. -/
  left : y 0 = 0
  /-- Other end. -/
  right : y L = 0

namespace IsCable

variable {H w L : ℝ} {y s : ℝ → ℝ}

/-- The slope grows evenly from its value at the middle. -/
theorem slope_eq (h : IsCable H w L y s) (hL : L ≠ 0) (x : ℝ) : s x = w / H * (x - L / 2) := by
  have hs (x : ℝ) : s x = s 0 + w / H * x :=
    eq_of_hasDerivAt (g := fun x => s 0 + w / H * x) h.balance
      (fun x => by simpa using ((hasDerivAt_id' x).const_mul (w / H)).const_add (s 0)) (by simp) x
  have hy (x : ℝ) : y x = s 0 * x + w / H * (x ^ 2 / 2) := by
    refine eq_of_hasDerivAt (g := fun x => s 0 * x + w / H * (x ^ 2 / 2)) h.slope
      (fun x => ?_) (by simp [h.left]) x
    rw [hs x]
    have e := ((hasDerivAt_id' x).const_mul (s 0)).fun_add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul (w / H))
    convert e using 1
    simp
  have hr := (hy L).symm.trans h.right
  have : s 0 = -(w / H * (L / 2)) := by
    have : L * (s 0 + w / H * (L / 2)) = 0 := by linear_combination hr
    linarith [(mul_eq_zero.mp this).resolve_left hL]
  rw [hs x, this]
  ring

/-- **The shape is a parabola.** -/
theorem eq (h : IsCable H w L y s) (hL : L ≠ 0) (x : ℝ) :
    y x = -(w / (2 * H) * (x * (L - x))) := by
  refine eq_of_hasDerivAt (g := fun x => -(w / (2 * H) * (x * (L - x)))) h.slope (fun x => ?_)
    (by simp [h.left]) x
  rw [h.slope_eq hL]
  have e := ((((hasDerivAt_id' x).const_mul L).fun_sub (hasDerivAt_pow 2 x)).const_mul
    (w / (2 * H))).fun_neg
  have hf : (fun x : ℝ => -(w / (2 * H) * (L * x - x ^ 2))) =
      fun x => -(w / (2 * H) * (x * (L - x))) := by
    funext z
    ring
  rw [hf] at e
  convert e using 1
  simp
  ring

/-- Sag in the middle. -/
theorem sag (h : IsCable H w L y s) (hL : L ≠ 0) : -y (L / 2) = w * L ^ 2 / (8 * H) := by
  rw [h.eq hL]
  ring

/-- **The pull is largest at the supports** (squares; `H² (1 + s²)` is the squared pull). -/
theorem tension_sq (h : IsCable H w L y s) (hL : 0 < L) (hH : H ≠ 0) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ L) : H ^ 2 * (1 + s x ^ 2) ≤ H ^ 2 + (w * L / 2) ^ 2 := by
  rw [h.slope_eq hL.ne']
  have e : H ^ 2 * (1 + (w / H * (x - L / 2)) ^ 2) = H ^ 2 + w ^ 2 * (x - L / 2) ^ 2 := by
    field_simp
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg w) (mul_nonneg h0 (sub_nonneg.mpr h1))]

end IsCable

/-- **A parabolic arch does not bend**: its push `w L² / (8 f)` for the rise `f` cancels the moment
of a beam at every point. -/
theorem arch {w L f : ℝ} (hL : L ≠ 0) (hf : f ≠ 0) (x : ℝ) :
    w * x * (L - x) / 2 - w * L ^ 2 / (8 * f) * (4 * f * x * (L - x) / L ^ 2) = 0 := by
  field_simp
  ring

/-- Cable to check. -/
structure Design where
  /-- Span. -/
  span : ℚ
  /-- Load per unit of span. -/
  load : ℚ
  /-- Horizontal pull. -/
  pull : ℚ
  /-- Largest pull the cable can carry, safety factor included. -/
  strength : ℚ
  /-- Largest allowed sag. -/
  sag : ℚ

namespace Design

variable (c : Design)

/-- **Exact check.** -/
def Check : Prop :=
  0 < c.span ∧ 0 ≤ c.load ∧ 0 < c.pull ∧ 0 ≤ c.strength ∧
    c.pull ^ 2 + (c.load * c.span / 2) ^ 2 ≤ c.strength ^ 2 ∧
    c.load * c.span ^ 2 / (8 * c.pull) ≤ c.sag

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The cable carries the load and does not sag too much.** -/
theorem ok (h : c.Check) {y s : ℝ → ℝ} (hc : IsCable c.pull c.load c.span y s) :
    (∀ x : ℝ, 0 ≤ x → x ≤ c.span → (c.pull : ℝ) ^ 2 * (1 + s x ^ 2) ≤ (c.strength : ℝ) ^ 2) ∧
      -y (c.span / 2) ≤ c.sag := by
  obtain ⟨hL, -, hH, -, ht, hs⟩ := h
  have hL' : (0 : ℝ) < c.span := by exact_mod_cast hL
  have hH' : (0 : ℝ) < c.pull := by exact_mod_cast hH
  constructor
  · intro x h0 h1
    exact (hc.tension_sq hL' hH'.ne' h0 h1).trans (by exact_mod_cast ht)
  · rw [hc.sag hL'.ne']
    exact_mod_cast hs

end Design

end Cable

end Englib
