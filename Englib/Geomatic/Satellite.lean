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
# Satellite positioning

## Main definitions

* `Satellite.IsPseudorange`: distance read from a signal, with the error of the receiver clock.

## Main statements

* `Satellite.IsPseudorange.sub`: **differences do not depend on the clock error**.
* `Satellite.IsPseudorange.bias`: a known point gives the clock error.

## Implementation notes

Signals at the speed `c` in a straight line; no air delay; the satellite clocks are exact.

## Tags

GNSS, GPS, pseudorange
-/

namespace Englib

namespace Satellite

variable {K : Type} [Field K]

/-- Range `ρ` read from a signal: true distance `d` plus the clock error `b` of the receiver times
the speed `c`. -/
structure IsPseudorange (c b d ρ : K) : Prop where
  /-- The reading. -/
  read : ρ = d + c * b

/-- **Differences do not depend on the clock error.** -/
theorem IsPseudorange.sub {c b d e ρ σ : K} (h : IsPseudorange c b d ρ)
    (h' : IsPseudorange c b e σ) : ρ - σ = d - e := by
  rw [h.read, h'.read]
  ring

/-- A known distance gives the clock error. -/
theorem IsPseudorange.bias {c b d ρ : K} (h : IsPseudorange c b d ρ) (hc : c ≠ 0) :
    b = (ρ - d) / c := by
  rw [eq_div_iff hc, h.read]
  ring

end Satellite

end Englib
