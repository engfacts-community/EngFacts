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
# Tiny vibrating beams

## Main definitions

* `Cantilever.freqSq`: square of the frequency of a beam fixed at one end.

## Main statements

* `Cantilever.freqSq_eq`: **the width does not matter**.
* `Cantilever.scale`: **ten times smaller, ten times faster**.

## Implementation notes

Simple beam model; `a` is the share of the mass that moves with the tip. Air, surface forces and
quantum effects are not included.

## Tags

cantilever, MEMS, NEMS, resonator
-/

namespace Englib

namespace Cantilever

variable {K : Type} [Field K]

/-- Square of the frequency: stiffness `E w t³ / (4 L³)` of the tip over the moving mass
`a ρ w t L` (stiffness `E`, density `ρ`, width `w`, thickness `t`, length `L`). -/
def freqSq (E ρ a w t L : K) : K := E * w * t ^ 3 / (4 * L ^ 3) / (a * ρ * w * t * L)

/-- **The width does not matter.** -/
theorem freqSq_eq [NeZero (4 : K)] {E ρ a w t L : K} (hw : w ≠ 0) (ht : t ≠ 0) :
    freqSq E ρ a w t L = E * t ^ 2 / (4 * a * ρ * L ^ 4) := by
  have : (4 : K) ≠ 0 := NeZero.ne 4
  unfold freqSq
  field_simp

/-- **`s` times smaller in every direction, `s` times faster.** -/
theorem scale {E ρ a w t L s : K} (hs : s ≠ 0) :
    freqSq E ρ a (w / s) (t / s) (L / s) = s ^ 2 * freqSq E ρ a w t L := by
  unfold freqSq
  field_simp

end Cantilever

end Englib
