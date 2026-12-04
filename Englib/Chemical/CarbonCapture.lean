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
# Carbon capture at a power plant

A plant emits `e` tonnes of CO₂ per gross MWh. Capture removes a share `c` but uses a share `p` of
the
output (the energy penalty), so each useful MWh carries `e (1 - c) / (1 - p)`.

## Main definitions

* `CarbonCapture.intensity`: tonnes per useful MWh.

## Main statements

* `CarbonCapture.intensity_le_iff`: **capture lowers the emissions per useful MWh exactly when
  `p ≤ c`**.
* `CarbonCapture.intensity_anti`: capturing more lowers them.

## Implementation notes

Emissions of the extra fuel are inside `e`; transport and storage of the CO₂ are not included.

## Tags

carbon capture, CCS, energy penalty, emission intensity
-/

namespace Englib

namespace CarbonCapture

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Emissions per useful MWh: `e` per gross MWh, captured share `c`, energy penalty `p`. -/
def intensity (e c p : K) : K := e * (1 - c) / (1 - p)

/-- **Capture helps exactly when it captures a larger share than it costs.** -/
theorem intensity_le_iff {e c p : K} (he : 0 < e) (hp : p < 1) : intensity e c p ≤ e ↔ p ≤ c := by
  unfold intensity
  rw [div_le_iff₀ (by linarith)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Capturing more lowers the emissions. -/
theorem intensity_anti {e c c' p : K} (he : 0 ≤ e) (hp : p < 1) (h : c ≤ c') :
    intensity e c' p ≤ intensity e c p :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) he) (by linarith)

end CarbonCapture

end Englib
