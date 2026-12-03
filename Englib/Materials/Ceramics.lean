/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brittle materials

## Main definitions

* `Ceramics.survive`: chance that a brittle part holds (Weibull).

## Main statements

* `Ceramics.survive_add`: **a part holds when all its pieces hold**.
* `Ceramics.survive_anti`: **more stress or more volume, less chance**.
* `Ceramics.survive_mem`: it is a chance.

## Implementation notes

The same stress everywhere; `k` and `m` from tests on many samples.

## Tags

ceramics, glass, Weibull, brittle
-/

namespace Englib

namespace Ceramics

/-- Chance that the volume `V` holds the stress `s` (in units of the reference stress). -/
noncomputable def survive (k : ℝ) (m : ℕ) (V s : ℝ) : ℝ := Real.exp (-(k * V * s ^ m))

/-- **A part holds when all its pieces hold.** -/
theorem survive_add (k : ℝ) (m : ℕ) (V W s : ℝ) :
    survive k m (V + W) s = survive k m V s * survive k m W s := by
  unfold survive
  rw [← Real.exp_add]
  congr 1
  ring

/-- **More stress or more volume, less chance.** -/
theorem survive_anti {k V W s t : ℝ} (m : ℕ) (hk : 0 ≤ k) (hV : 0 ≤ V) (hVW : V ≤ W) (hs : 0 ≤ s)
    (hst : s ≤ t) : survive k m W t ≤ survive k m V s := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hVW hk) (pow_le_pow_left₀ hs hst m)
    (pow_nonneg hs m) (mul_nonneg hk (hV.trans hVW))

/-- The chance is between zero and one. -/
theorem survive_mem {k V s : ℝ} (m : ℕ) (hk : 0 ≤ k) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    0 < survive k m V s ∧ survive k m V s ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  positivity

end Ceramics

end Englib
