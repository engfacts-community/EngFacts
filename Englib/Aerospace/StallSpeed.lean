/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lift and stall speed

A wing of area `S` (m²) at speed `V` (m/s) in air of density `ρ` makes the lift `½ ρ V² S C_L`.
It carries the weight `W` (N) exactly when `V²` is at least `2 W / (ρ S C_L)`; with the largest
lift coefficient this is the square of the stall speed.

## Main definitions

* `StallSpeed.lift`: `½ ρ V² S C_L` (N).
* `StallSpeed.stallSq`: `2 W / (ρ S C_L)`.

## Main statements

* `StallSpeed.carries_iff`: **lift at least `W` exactly when `stallSq ≤ V²`**.
* `StallSpeed.stallSq_anti`: a higher lift coefficient (flaps) lowers the stall speed.

## Implementation notes

Level flight, load factor 1. `C_L` comes from tests of the wing.

## Tags

lift, stall speed, aircraft performance
-/

namespace Englib

namespace StallSpeed

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Lift `½ ρ V² S C_L` (N). -/
def lift (ρ V S CL : K) : K := ρ * V ^ 2 * S * CL / 2

/-- Square of the stall speed `2 W / (ρ S C_L)` (m²/s²). -/
def stallSq (W ρ S CL : K) : K := 2 * W / (ρ * S * CL)

/-- **The lift carries the weight exactly when `stallSq ≤ V²`.** -/
theorem carries_iff {W ρ V S CL : K} (hρ : 0 < ρ) (hS : 0 < S) (hC : 0 < CL) :
    W ≤ lift ρ V S CL ↔ stallSq W ρ S CL ≤ V ^ 2 := by
  unfold lift stallSq
  rw [le_div_iff₀ two_pos, div_le_iff₀ (mul_pos (mul_pos hρ hS) hC)]
  constructor <;> intro h <;> linarith

/-- A higher lift coefficient (flaps down) lowers the stall speed. -/
theorem stallSq_anti {W ρ S CL CL' : K} (hW : 0 ≤ W) (hρ : 0 < ρ) (hS : 0 < S) (hC : 0 < CL)
    (h : CL ≤ CL') : stallSq W ρ S CL' ≤ stallSq W ρ S CL := by
  unfold stallSq
  have hρS := mul_pos hρ hS
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos hρS hC)
    (mul_le_mul_of_nonneg_left h hρS.le)

end StallSpeed

end Englib
