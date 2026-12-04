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
# Bragg mirrors

A Bragg mirror stacks layers of refractive indices `n₁`, `n₂`, each a quarter of the wavelength `w`
thick in optical terms: `d = w / (4 n)`. The reflections then add in phase.

## Main definitions

* `Bragg.thickness`: `w / (4 n)`.

## Main statements

* `Bragg.optical`: each layer is `w / 4` thick optically.
* `Bragg.pair`: **a pair of layers is half a wavelength**, so reflections add in phase.

## Implementation notes

Normal incidence.

## Tags

nanophotonics, Bragg mirror, quarter-wave stack, thin films
-/

namespace Englib

namespace Bragg

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Thickness of a quarter-wave layer. -/
def thickness (w n : K) : K := w / (4 * n)

/-- Each layer is `w / 4` thick optically. -/
theorem optical (w : K) {n : K} (hn : n ≠ 0) : n * thickness w n = w / 4 := by
  unfold thickness
  field_simp

/-- **A pair of layers is half a wavelength.** -/
theorem pair (w : K) {n₁ n₂ : K} (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) :
    n₁ * thickness w n₁ + n₂ * thickness w n₂ = w / 2 := by
  rw [optical w h₁, optical w h₂]
  ring

end Bragg

end Englib
