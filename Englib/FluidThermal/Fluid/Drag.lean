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
# Air resistance

## Main definitions

* `Drag.force`: `ρ Cd A v² / 2`.
* `Drag.power`: force times speed.
* `Drag.terminalSq`: square of the falling speed at which drag equals weight.

## Main statements

* `Drag.force_double`, `Drag.power_double`: **twice the speed, four times the drag and eight times
  the power**.
* `Drag.force_terminal`: at the terminal speed the drag equals the weight.

## Implementation notes

The drag coefficient `Cd` is taken constant (it changes with the Reynolds number).

## Tags

drag, aerodynamics, terminal velocity
-/

namespace Englib

namespace Drag

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Drag (N): air density `ρ` (kg/m³), coefficient `Cd`, frontal area `A` (m²), speed `v` (m/s). -/
def force (ρ Cd A v : K) : K := ρ * Cd * A * v ^ 2 / 2

/-- Power (W) to push through the air. -/
def power (ρ Cd A v : K) : K := force ρ Cd A v * v

/-- Square of the terminal speed of a mass `m` under gravity `g`. -/
def terminalSq (m g ρ Cd A : K) : K := 2 * m * g / (ρ * Cd * A)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the speed, four times the drag. -/
theorem force_double (ρ Cd A v : K) : force ρ Cd A (2 * v) = 4 * force ρ Cd A v := by
  unfold force
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Twice the speed, eight times the power.** -/
theorem power_double (ρ Cd A v : K) : power ρ Cd A (2 * v) = 8 * power ρ Cd A v := by
  unfold power force
  ring

/-- At the terminal speed the drag equals the weight. -/
theorem force_terminal {m g ρ Cd A v : K} (hρ : ρ ≠ 0) (hC : Cd ≠ 0) (hA : A ≠ 0)
    (hv : v ^ 2 = terminalSq m g ρ Cd A) :
    force ρ Cd A v = m * g := by
  unfold force
  rw [hv]
  unfold terminalSq
  field_simp

end Drag

end Englib
