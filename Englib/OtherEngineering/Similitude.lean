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
# Scale models (Froude similarity)

A model at the scale `λ` (model length over real length) of a ship, a spillway or a wave flume
behaves alike when its Froude number `v² / (g L)` is the same. Then speeds scale with `√λ`, so
their squares with `λ`.

## Main definitions

* `Similitude.froudeSq`: `v² / (g L)`, given the square of the speed.

## Main statements

* `Similitude.froude_same`: **with `vm² = λ vp²` and `Lm = λ Lp`, the Froude numbers are equal**.
* `Similitude.time_scale`: times then scale with `√λ` too (their squares with `λ`).

## Implementation notes

Viscous effects (Reynolds number) do not scale alike; that is the scale effect of models.

## Tags

similitude, Froude number, scale model, dimensional analysis
-/

namespace Englib

namespace Similitude

variable {K : Type} [Field K]

/-- Square of the Froude number, from the square of the speed `vSq`. -/
def froudeSq (vSq g L : K) : K := vSq / (g * L)

/-- **The model has the same Froude number.** -/
theorem froude_same {vp Lp g s : K} (hs : s ≠ 0) :
    froudeSq (s * vp ^ 2) g (s * Lp) = froudeSq (vp ^ 2) g Lp := by
  unfold froudeSq
  rw [mul_left_comm g s Lp, mul_div_mul_left _ _ hs]

/-- Times scale alike: `(Lm / vm)² = λ (Lp / vp)²` when `vm² = λ vp²` and `Lm = λ Lp`. -/
theorem time_scale {Lp vp vm s : K} (hv : vm ^ 2 = s * vp ^ 2) (hs : s ≠ 0) (hp : vp ≠ 0) :
    (s * Lp) ^ 2 / vm ^ 2 = s * (Lp ^ 2 / vp ^ 2) := by
  rw [hv]
  field_simp

end Similitude

end Englib
