/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semiconductors

## Main definitions

* `Semiconductor.IsDoped`: carriers of a doped semiconductor.

## Main statements

* `Semiconductor.IsDoped.eq`: **number of carriers**.
* `Semiconductor.IsDoped.gt`: **doping helps one kind and removes the other**.

## Implementation notes

Equilibrium, all impurities active, low densities.

## Tags

semiconductor, doping, carriers
-/

namespace Englib

namespace Semiconductor

/-- Electrons `n` and holes `p`, with extra impurities `N` and pure density `i`. -/
structure IsDoped (N i n p : ℝ) : Prop where
  /-- Electrons are positive in number. -/
  electrons : 0 < n
  /-- Mass action. -/
  action : n * p = i ^ 2
  /-- No net charge. -/
  neutral : n = p + N

namespace IsDoped

variable {N i n p : ℝ}

/-- **Number of electrons.** -/
theorem eq (h : IsDoped N i n p) : n = (N + √(N ^ 2 + 4 * i ^ 2)) / 2 := by
  have e : N ^ 2 + 4 * i ^ 2 = (n + p) ^ 2 := by
    rw [← h.action, h.neutral]
    ring
  have hp : 0 ≤ p := by
    by_contra hn
    nlinarith [mul_pos h.electrons (neg_pos.mpr (not_le.mp hn)), h.action, sq_nonneg i]
  rw [e, Real.sqrt_sq (by linarith [h.electrons])]
  linarith [h.neutral]

/-- **Doping helps electrons and removes holes.** -/
theorem gt (h : IsDoped N i n p) (hi : 0 < i) (hN : 0 < N) : i < n ∧ p < i := by
  have hp : 0 < p := by
    by_contra hn
    nlinarith [mul_nonneg h.electrons.le (neg_nonneg.mpr (not_lt.mp hn)), h.action]
  have := h.neutral
  constructor
  · by_contra hn
    have hn := not_lt.mp hn
    nlinarith [mul_le_mul hn (show p ≤ i by linarith) hp.le hi.le, h.action, h.electrons,
      mul_lt_mul_of_pos_left (show p < n by linarith) h.electrons, mul_self_le_mul_self
      h.electrons.le hn]
  · by_contra hn
    have hn := not_lt.mp hn
    nlinarith [mul_self_le_mul_self hi.le hn, h.action,
      mul_lt_mul_of_pos_right (show p < n by linarith) hp]

end IsDoped

end Semiconductor

end Englib
