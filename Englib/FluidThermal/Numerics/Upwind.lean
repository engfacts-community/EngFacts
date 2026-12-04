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
# A stable step for flow simulations (upwind scheme)

To move a quantity `u` with a speed `c ≥ 0` (`uₜ + c uₓ = 0`), the upwind scheme updates a cell from
its upstream neighbour: `u - ν (u - uL)`, with the Courant number `ν = c Δt / Δx`.

## Main definitions

* `Upwind.step`.

## Main statements

* `Upwind.step_mem`: **for `0 ≤ ν ≤ 1` the new value lies between the old ones** (no new highs
  or lows: the scheme is stable, the CFL condition).
* `Upwind.unstable`: with `ν = 2` it undershoots (a new low appears).

## Tags

upwind, CFL condition, Courant number, finite volume, CFD
-/

namespace Englib

namespace Upwind

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One update: Courant number `ν`, upstream value `uL`, cell value `u`. -/
def step (ν uL u : K) : K := u - ν * (u - uL)

/-- **No new highs or lows for `0 ≤ ν ≤ 1`.** -/
theorem step_mem {ν uL u : K} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    min uL u ≤ step ν uL u ∧ step ν uL u ≤ max uL u := by
  unfold step
  rcases le_total uL u with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- With `ν = 2` a new low appears. -/
theorem unstable : step 2 0 1 < (0 : K) := by
  norm_num [step]

end Upwind

end Englib
