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
# Aerial photos and drones

One pixel of size `p` on the sensor, behind a lens of focal length `f`, covers `H p / f` on the
ground from a height `H` (the ground sample distance).

## Main definitions

* `Photogrammetry.gsd`: ground sample distance.
* `Photogrammetry.height`: flying height for a target ground sample distance.

## Main statements

* `Photogrammetry.gsd_height`: **flying at `height g` gives the ground sample distance `g`**.
* `Photogrammetry.gsd_double`: twice as high, pixels twice as large.

## Implementation notes

Vertical photos over flat ground; lens distortion is not included.

## Tags

photogrammetry, ground sample distance, drone survey, remote sensing
-/

namespace Englib

namespace Photogrammetry

variable {K : Type} [Field K]

/-- Ground sample distance (m): height `H` (m), pixel `p` (m), focal length `f` (m). -/
def gsd (H p f : K) : K := H * p / f

/-- Flying height (m) for a ground sample distance `g`. -/
def height (g p f : K) : K := g * f / p

/-- **Flying at that height gives the pixel size asked.** -/
theorem gsd_height {g p f : K} (hp : p ≠ 0) (hf : f ≠ 0) : gsd (height g p f) p f = g := by
  unfold gsd height
  field_simp

/-- Twice as high, pixels twice as large. -/
theorem gsd_double (H p f : K) : gsd (2 * H) p f = 2 * gsd H p f := by
  unfold gsd
  ring

end Photogrammetry

end Englib
