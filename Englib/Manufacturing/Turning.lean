/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Speeds and times on a lathe

A part of diameter `D` turning at `N` rev/min passes the tool at `π D N`. Handbooks give the cutting
speed `V` for a tool and a material; the machinist needs `N`.

## Main definitions

* `Turning.spindle`: `N = 1000 V / (π D)` (V in m/min, D in mm).
* `Turning.surfaceSpeed`: `π D N / 1000`.
* `Turning.time`: cutting time `L / (f N)`.
* `Turning.removalRate`: `V f a` (cm³/min).

## Main statements

* `Turning.surfaceSpeed_spindle`: **the spindle speed found gives the cutting speed asked**.
* `Turning.time_half`: twice the feed, half the time.

## Tags

turning, lathe, cutting speed, spindle speed, machining time
-/

namespace Englib

namespace Turning



/-- Spindle speed (rev/min): cutting speed `V` (m/min), diameter `D` (mm). -/
noncomputable def spindle (V D : ℝ) : ℝ := 1000 * V / (Real.pi * D)

/-- Cutting speed (m/min) at the surface. -/
noncomputable def surfaceSpeed (N D : ℝ) : ℝ := Real.pi * D * N / 1000

/-- Cutting time (min): length `L` (mm), feed `f` (mm/rev), speed `N` (rev/min). -/
noncomputable def time (L f N : ℝ) : ℝ := L / (f * N)

/-- Material removal rate (cm³/min): `V` (m/min), feed `f` (mm), depth `a` (mm). -/
noncomputable def removalRate (V f a : ℝ) : ℝ := V * f * a

/-- **The spindle speed found gives the cutting speed asked.** -/
theorem surfaceSpeed_spindle {V D : ℝ} (hD : D ≠ 0) : surfaceSpeed (spindle V D) D = V := by
  have := Real.pi_ne_zero
  unfold surfaceSpeed spindle
  field_simp

/-- Twice the feed, half the time. -/
theorem time_half (L f N : ℝ) : time L (2 * f) N = time L f N / 2 := by
  unfold time
  rw [div_div]
  ring_nf

end Turning

end Englib
