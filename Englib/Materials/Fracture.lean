/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cracks: linear elastic fracture

## Main definitions

* `Fracture.Crack`; `Fracture.Crack.Check`: exact check that a crack does not grow at once.

## Main statements

* `Fracture.Crack.intensity_le`: **the check bounds the stress intensity** `Y σ √(π a)`, for every
  smaller stress and crack.

## Implementation notes

Small plastic zone, one load, one crack of known largest size. Slow growth (fatigue, corrosion) is
not covered. `π` is replaced by a proved upper bound.

## Tags

fracture, crack, stress intensity, toughness
-/

namespace Englib

namespace Fracture

/-- A crack in a part. -/
structure Crack where
  /-- Shape factor. -/
  shape : ℚ
  /-- Largest stress. -/
  stress : ℚ
  /-- Largest size of the crack. -/
  size : ℚ
  /-- Toughness of the material. -/
  toughness : ℚ

/-- Rational upper bound of `π` (Mathlib's `Real.pi_lt_d4`). -/
def piUpper : ℚ := 31416 / 10000

theorem pi_le_piUpper : Real.pi ≤ (piUpper : ℝ) := by
  have := Real.pi_lt_d4
  unfold piUpper
  push_cast
  norm_num at this ⊢
  linarith

namespace Crack

variable (c : Crack)

/-- **Exact check**, without square root. -/
def Check : Prop :=
  0 ≤ c.shape ∧ 0 ≤ c.stress ∧ 0 ≤ c.size ∧ 0 ≤ c.toughness ∧
    c.shape ^ 2 * c.stress ^ 2 * (piUpper * c.size) ≤ c.toughness ^ 2

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The stress intensity is within the toughness**, for smaller stresses and cracks too. -/
theorem intensity_le (h : c.Check) {s a : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ c.stress) (ha0 : 0 ≤ a)
    (ha : a ≤ c.size) : c.shape * s * √(Real.pi * a) ≤ c.toughness := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1' : (0 : ℝ) ≤ c.shape := by exact_mod_cast h1
  have h4' : (0 : ℝ) ≤ c.toughness := by exact_mod_cast h4
  have h5' : (c.shape : ℝ) ^ 2 * (c.stress : ℝ) ^ 2 * (piUpper * c.size) ≤
      (c.toughness : ℝ) ^ 2 := by exact_mod_cast h5
  have hpa : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha0
  have hpi : Real.pi * a ≤ piUpper * c.size :=
    mul_le_mul pi_le_piUpper ha ha0 (Real.pi_pos.le.trans pi_le_piUpper)
  refine abs_le_of_sq_le_sq' ?_ h4' |>.2
  rw [mul_pow, Real.sq_sqrt hpa, mul_pow]
  refine le_trans ?_ h5'
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _)) hpi hpa ?_
  positivity

end Crack

end Fracture

end Englib
