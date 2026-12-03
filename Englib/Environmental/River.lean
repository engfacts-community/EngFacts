/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oxygen in rivers, and noise

## Main definitions

* `River.deficit`: lack of oxygen downstream of a discharge (Streeter-Phelps).
* `Noise.level`: level in decibels.

## Main statements

* `River.hasDerivAt_deficit`: the formula solves the balance of oxygen.
* `Noise.level_mul`: **`n` equal sources add `10 log₁₀ n` decibels**.
* `Noise.level_mono`: more power, higher level.

## Implementation notes

Constant rates and flow along the river; sources of noise without fixed phase, whose powers add.

## Tags

water quality, oxygen, noise, decibel
-/

namespace Englib

namespace River

/-- Lack of oxygen after the time `t`: pollution `L`, its decay rate `k`, rate `r` of new air,
lack at the start `D`. -/
noncomputable def deficit (k r L D t : ℝ) : ℝ :=
  k * L / (r - k) * (Real.exp (-(k * t)) - Real.exp (-(r * t))) + D * Real.exp (-(r * t))

/-- **Balance of oxygen**: the decay takes it, the air brings it back. -/
theorem hasDerivAt_deficit {k r : ℝ} (h : r - k ≠ 0) (L D t : ℝ) :
    HasDerivAt (deficit k r L D) (k * (L * Real.exp (-(k * t))) - r * deficit k r L D t) t := by
  have hl : ∀ c : ℝ, HasDerivAt (fun t => Real.exp (-(c * t))) (Real.exp (-(c * t)) * -c) t :=
    fun c => by
      have : HasDerivAt (fun t => -(c * t)) (-c) t := by
        exact (((hasDerivAt_id' t).const_mul c).fun_neg).congr_deriv (by ring)
      exact this.exp
  have hd := (((hl k).sub (hl r)).const_mul (k * L / (r - k))).add ((hl r).const_mul D)
  refine hd.congr_deriv ?_
  unfold deficit
  field_simp
  ring

end River

namespace Noise

/-- Level in decibels of the power `p`, with the reference `p₀`. -/
noncomputable def level (p₀ p : ℝ) : ℝ := 10 * Real.logb 10 (p / p₀)

/-- **`n` equal sources.** -/
theorem level_mul {p₀ p n : ℝ} (h0 : 0 < p₀) (hp : 0 < p) (hn : 0 < n) :
    level p₀ (n * p) = level p₀ p + 10 * Real.logb 10 n := by
  unfold level
  rw [mul_div_assoc, Real.logb_mul hn.ne' (div_pos hp h0).ne']
  ring

/-- **More power, higher level.** -/
theorem level_mono {p₀ p q : ℝ} (h0 : 0 < p₀) (hp : 0 < p) (h : p ≤ q) :
    level p₀ p ≤ level p₀ q :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (div_pos hp h0)
    (div_le_div_of_nonneg_right h h0.le)) (by norm_num)

end Noise

end Englib
