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
# Myoelectric control

A prosthetic hand reads the muscle signal `e`. Below a threshold `θ` it does nothing (so that
noise does not move it); above, the command grows with the gain `G`.

## Main definitions

* `Myoelectric.command`: `0` up to `θ`, then `G (e - θ)`.

## Main statements

* `Myoelectric.command_rest`: below the threshold, no command.
* `Myoelectric.command_mono`: **a stronger signal never gives a weaker command**.

## Implementation notes

Proportional control of one motion; pattern recognition is not covered.

## Tags

biomechatronics, myoelectric, prosthesis, deadband
-/

namespace Englib

namespace Myoelectric

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Command for the signal `e`. -/
def command (G θ e : K) : K := if e ≤ θ then 0 else G * (e - θ)

omit [IsStrictOrderedRing K] in
/-- Below the threshold, no command. -/
theorem command_rest {G θ e : K} (h : e ≤ θ) : command G θ e = 0 := by
  simp [command, h]

/-- **A stronger signal never gives a weaker command.** -/
theorem command_mono {G θ e e' : K} (hG : 0 ≤ G) (h : e ≤ e') :
    command G θ e ≤ command G θ e' := by
  unfold command
  by_cases h1 : e ≤ θ <;> by_cases h2 : e' ≤ θ
  · simp only [h1, h2, ↓reduceIte, le_refl]
  · simp only [h1, h2, ↓reduceIte]
    exact mul_nonneg hG (by linarith [not_le.mp h2])
  · exact absurd (h.trans h2) h1
  · simp only [h1, h2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (by linarith) hG

end Myoelectric

end Englib
