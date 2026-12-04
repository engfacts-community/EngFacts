/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light under water

Light falls with depth as `I₀ e^(-k z)` (Beer–Lambert), with the attenuation `k` of the water.
Algae grow where the light is at least `Ic`, down to the depth `log (I₀ / Ic) / k`.

## Main definitions

* `LightDepth.light`, `LightDepth.depth`.

## Main statements

* `LightDepth.enough_iff`: **the light is at least `Ic` exactly down to `depth`**.

## Implementation notes

Uniform water; `k` changes with plankton and silt.

## Tags

marine biotechnology, algae, light, Beer–Lambert, euphotic depth
-/

namespace Englib

namespace LightDepth



/-- Light at the depth `z`. -/
noncomputable def light (I₀ k z : ℝ) : ℝ := I₀ * Real.exp (-(k * z))

/-- Compensation depth. -/
noncomputable def depth (I₀ Ic k : ℝ) : ℝ := Real.log (I₀ / Ic) / k

/-- **The light is at least `Ic` exactly down to `depth`.** -/
theorem enough_iff {I₀ Ic k z : ℝ} (hI : 0 < I₀) (hc : 0 < Ic) (hk : 0 < k) :
    Ic ≤ light I₀ k z ↔ z ≤ depth I₀ Ic k := by
  unfold light depth
  rw [le_div_iff₀ hk, ← div_le_iff₀' hI, ← Real.log_le_iff_le_exp (div_pos hc hI),
    Real.log_div hc.ne' hI.ne', Real.log_div hI.ne' hc.ne']
  constructor <;> intro h <;> linarith

end LightDepth

end Englib
