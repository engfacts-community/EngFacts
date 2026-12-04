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
# Affinity biosensors

A biosensor surface carries receptors. At the concentration `c` of the target, the share of bound
receptors is `c / (K_D + c)` (Langmuir), with the dissociation constant `K_D`.

## Main definitions

* `Biosensor.bound`.

## Main statements

* `Biosensor.bound_half`: **half bound at `c = K_D`**.
* `Biosensor.bound_lt_one`: never fully bound.
* `Biosensor.bound_mono`: more target, more signal.

## Implementation notes

Equilibrium, one site per receptor, no transport limit.

## Tags

biosensor, Langmuir, binding, dissociation constant
-/

namespace Englib

namespace Biosensor

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Share of bound receptors. -/
def bound (KD c : K) : K := c / (KD + c)

/-- **Half bound at `c = K_D`.** -/
theorem bound_half {KD : K} (h : 0 < KD) : bound KD KD = 1 / 2 := by
  unfold bound
  field_simp
  ring

/-- Never fully bound. -/
theorem bound_lt_one {KD c : K} (hK : 0 < KD) (hc : 0 ≤ c) : bound KD c < 1 := by
  unfold bound
  rw [div_lt_one (by linarith)]
  linarith

/-- More target, more signal. -/
theorem bound_mono {KD c c' : K} (hK : 0 < KD) (hc : 0 ≤ c) (h : c ≤ c') :
    bound KD c ≤ bound KD c' := by
  unfold bound
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Biosensor

end Englib
