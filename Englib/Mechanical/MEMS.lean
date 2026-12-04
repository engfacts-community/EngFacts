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
# Electrostatic micro-actuators (pull-in)

A plate on a spring `k` is pulled across a gap `g` by a voltage `V`. Above the pull-in voltage the
spring cannot hold it and the plate snaps shut.

## Main definitions

* `MEMS.force`: electrostatic force `ε A V² / (2 (g - x)²)` at a displacement `x`.
* `MEMS.Equilibrium`: spring force equals electrostatic force.
* `MEMS.pullInSq`: square of the pull-in voltage, `8 k g³ / (27 ε A)`.

## Main statements

* `MEMS.sq_le_pullIn`: **any balance needs `V² ≤ 8 k g³ / (27 ε A)`**.
* `MEMS.equilibrium_third`: at that voltage the plate balances at a third of the gap.

## Implementation notes

Parallel plates, linear spring, no fringe field.

## Tags

MEMS, pull-in, electrostatic actuator
-/

namespace Englib

namespace MEMS

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Electrostatic force (N): permittivity `ε`, area `A`, voltage `V`, gap `g`, displacement `x`. -/
def force (ε A V g x : K) : K := ε * A * V ^ 2 / (2 * (g - x) ^ 2)

/-- The spring `k` balances the electrostatic force at the displacement `x`. -/
def Equilibrium (k ε A V g x : K) : Prop := k * x = force ε A V g x

/-- Square of the pull-in voltage. -/
def pullInSq (k ε A g : K) : K := 8 * k * g ^ 3 / (27 * ε * A)

/-- **Any balance needs `V² ≤ 8 k g³ / (27 ε A)`.** -/
theorem sq_le_pullIn {k ε A V g x : K} (hk : 0 ≤ k) (hε : 0 < ε) (hA : 0 < A) (hx : 0 ≤ x)
    (hxg : x < g) (h : Equilibrium k ε A V g x) : V ^ 2 ≤ pullInSq k ε A g := by
  have hgx : 0 < g - x := by linarith
  unfold Equilibrium force at h
  rw [eq_div_iff (by positivity)] at h
  unfold pullInSq
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ k * (g - 3 * x) ^ 2 * (4 * g - 3 * x) :=
    mul_nonneg (mul_nonneg hk (sq_nonneg _)) (by linarith)
  nlinarith

/-- At the pull-in voltage the plate balances at a third of the gap. -/
theorem equilibrium_third {k ε A V g : K} (hε : ε ≠ 0) (hA : A ≠ 0) (hg : g ≠ 0)
    (hV : V ^ 2 = pullInSq k ε A g) : Equilibrium k ε A V g (g / 3) := by
  unfold Equilibrium force
  rw [hV, show g - g / 3 = 2 * g / 3 by ring]
  unfold pullInSq
  field_simp
  ring

end MEMS

end Englib
