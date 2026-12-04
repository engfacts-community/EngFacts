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
# Gliding

Without engine power an aircraft glides `E` metres forward for each metre of height lost, where
`E` is its lift-to-drag ratio.

## Main definitions

* `Glide.distance`: still-air distance `h E`.

## Main statements

* `Glide.reaches_iff`: **reaches `d` exactly when `d / E ≤ h`**.
* `Glide.distance_mono`: more height, more distance.

## Implementation notes

Still air, best glide speed, constant `E`. Wind and turns change the distance.

## Tags

glide ratio, flight dynamics, engine failure
-/

namespace Englib

namespace Glide

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Still-air glide distance `h E` (m): height `h` (m), lift-to-drag ratio `E`. -/
def distance (h E : K) : K := h * E

/-- **The aircraft reaches `d` exactly when `d / E ≤ h`.** -/
theorem reaches_iff {h E d : K} (hE : 0 < E) : d ≤ distance h E ↔ d / E ≤ h := by
  unfold distance
  rw [div_le_iff₀ hE]

/-- More height, more distance. -/
theorem distance_mono {h h' E : K} (hE : 0 ≤ E) (hh : h ≤ h') : distance h E ≤ distance h' E :=
  mul_le_mul_of_nonneg_right hh hE

end Glide

end Englib
