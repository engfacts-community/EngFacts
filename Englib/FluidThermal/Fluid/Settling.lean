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
# Particles that sink

## Main definitions

* `Settling.IsSteady`: small ball sinking at constant speed.

## Main statements

* `Settling.IsSteady.speed`: **sinking speed** (Stokes).
* `Settling.caught`: which particles a settling tank catches.

## Implementation notes

Very slow flow around one small ball.

## Tags

settling, Stokes, sedimentation
-/

namespace Englib

namespace Settling

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Balance of a ball of diameter `d`: extra density `ρ`, gravity `g`, viscosity `m`, speed `v`
(both sides divided by `π`). -/
structure IsSteady (ρ g m d v : K) : Prop where
  /-- Weight less buoyancy is the drag. -/
  balance : ρ * g * d ^ 3 / 6 = 3 * m * d * v

/-- **Sinking speed.** -/
theorem IsSteady.speed {ρ g m d v : K} (h : IsSteady ρ g m d v) (hm : 0 < m) (hd : 0 < d) :
    v = ρ * g * d ^ 2 / (18 * m) := by
  rw [eq_div_iff (by positivity)]
  refine mul_left_cancel₀ hd.ne' ?_
  linear_combination -6 * h.balance

/-- **A tank catches** the particles that sink through its depth `H` while the water crosses its
length `L` at the speed `u`: exactly those faster than `u H / L`. -/
theorem caught {H L u v : K} (hL : 0 < L) (hu : 0 < u) (hv : 0 < v) :
    H / v ≤ L / u ↔ u * H / L ≤ v := by
  rw [div_le_div_iff₀ hv hu, div_le_iff₀ hL, mul_comm H u, mul_comm L v]

end Settling

end Englib
