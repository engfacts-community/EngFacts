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
# Molecules as messengers

In molecular communication (between cells, in microfluidic chips), a messenger molecule diffuses: it
takes about `x² / (2 D)` to travel `x` in one direction.

## Main definitions

* `Diffusion.time`.

## Main statements

* `Diffusion.time_double`: **twice the distance, four times the time**: diffusion is fast over
  micrometres and very slow over centimetres.

## Implementation notes

One-dimensional mean square displacement; a typical time, not a guaranteed one.

## Tags

molecular communication, diffusion, mean square displacement
-/

namespace Englib

namespace Diffusion

variable {K : Type} [Field K]

/-- Typical time (s) to travel `x` (m) with a diffusivity `D` (m²/s). -/
def time (x D : K) : K := x ^ 2 / (2 * D)

/-- **Twice the distance, four times the time.** -/
theorem time_double (x D : K) : time (2 * x) D = 4 * time x D := by
  unfold time
  ring

end Diffusion

end Englib
