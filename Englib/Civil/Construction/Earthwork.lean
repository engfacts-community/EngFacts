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
# Volumes of cut and fill

Between two cross-sections a distance `L` apart, with areas `A₁`, `A₂` and `Aₘ` halfway.

## Main definitions

* `Earthwork.prismoidal`: `L (A₁ + 4 Aₘ + A₂) / 6`.
* `Earthwork.endArea`: `L (A₁ + A₂) / 2`.
* `Earthwork.exact`: the volume when the area is `a + b s + c s²` (its integral from 0 to `L`).

## Main statements

* `Earthwork.prismoidal_exact`: **the prismoidal formula gives the exact volume**.
* `Earthwork.endArea_sub`: average end areas are off by `c L³ / 6` (too much when `c ≥ 0`, as for a
  pyramid).

## Tags

earthwork, prismoidal formula, average end area, cut and fill
-/

namespace Englib

namespace Earthwork

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Prismoidal formula (m³): length `L`, end areas `A₁`, `A₂`, middle area `Aₘ` (m²). -/
def prismoidal (L A₁ Aₘ A₂ : K) : K := L * (A₁ + 4 * Aₘ + A₂) / 6

/-- Average end area formula (m³). -/
def endArea (L A₁ A₂ : K) : K := L * (A₁ + A₂) / 2

/-- Exact volume when the area at a distance `s` is `a + b s + c s²`. -/
def exact (L a b c : K) : K := a * L + b * L ^ 2 / 2 + c * L ^ 3 / 3

/-- Area at a distance `s`. -/
def area (a b c s : K) : K := a + b * s + c * s ^ 2

/-- **The prismoidal formula gives the exact volume.** -/
theorem prismoidal_exact (L a b c : K) :
    prismoidal L (area a b c 0) (area a b c (L / 2)) (area a b c L) = exact L a b c := by
  unfold prismoidal area exact
  ring

/-- Average end areas are off by `c L³ / 6`. -/
theorem endArea_sub (L a b c : K) :
    endArea L (area a b c 0) (area a b c L) - exact L a b c = c * L ^ 3 / 6 := by
  unfold endArea area exact
  ring

end Earthwork

end Englib
