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
# Wheelchair ramps

A ramp climbs the rise `h` over the run `L`. Accessibility rules set a largest slope `s`
(rise over run); its value depends on the country and the rule, and is an input here.

## Main definitions

* `Ramp.minRun`: `h / s`.

## Main statements

* `Ramp.slope_ok_iff`: **the slope is within `s` exactly when the run is at least `minRun`**.
* `Ramp.minRun_anti`: a gentler slope needs a longer ramp.

## Implementation notes

Landings, width and handrails are other parts of the rules and are not covered.

## Tags

rehabilitation engineering, accessibility, ramp, wheelchair
-/

namespace Englib

namespace Ramp

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Shortest run (m) for the rise `h` (m) and the largest slope `s`. -/
def minRun (h s : K) : K := h / s

/-- **The slope is within `s` exactly when the run is at least `minRun h s`.** -/
theorem slope_ok_iff {h s L : K} (hs : 0 < s) (hL : 0 < L) : h / L ≤ s ↔ minRun h s ≤ L := by
  unfold minRun
  rw [div_le_iff₀ hL, div_le_iff₀ hs, mul_comm]

/-- A gentler slope needs a longer ramp. -/
theorem minRun_anti {h s s' : K} (hh : 0 ≤ h) (hs : 0 < s) (h' : s ≤ s') :
    minRun h s' ≤ minRun h s :=
  div_le_div_of_nonneg_left hh hs h'

end Ramp

end Englib
