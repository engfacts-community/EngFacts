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
# Space-charge-limited current (Mott–Gurney)

In a trap-free organic semiconductor layer of thickness `L`, the current density is
`9/8 ε μ V² / L³` (the `9/8` comes from solving the law, it is not fitted). Measuring the current
gives the mobility `μ`.

## Main definitions

* `SpaceCharge.current`, `SpaceCharge.mobility`.

## Main statements

* `SpaceCharge.current_double`: **twice as thick, eight times less current**.
* `SpaceCharge.mobility_current`: the mobility read from the current is the true one.

## Implementation notes

Trap-free, single carrier, ohmic contacts.

## Tags

organic semiconductors, Mott–Gurney, mobility, space charge
-/

namespace Englib

namespace SpaceCharge

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Current density (A/m²): permittivity `ε`, mobility `μ`, voltage `V`, thickness `L`. -/
def current (ε μ V L : K) : K := 9 / 8 * ε * μ * V ^ 2 / L ^ 3

/-- Mobility from the measured current density `J`. -/
def mobility (J ε V L : K) : K := 8 * J * L ^ 3 / (9 * ε * V ^ 2)

/-- **Twice as thick, eight times less current.** -/
theorem current_double (ε μ V : K) {L : K} (hL : L ≠ 0) :
    current ε μ V (2 * L) = current ε μ V L / 8 := by
  unfold current
  field_simp
  ring

/-- The mobility read from the current is the true one. -/
theorem mobility_current {ε V L : K} (hε : ε ≠ 0) (hV : V ≠ 0) (hL : L ≠ 0) (μ : K) :
    mobility (current ε μ V L) ε V L = μ := by
  unfold mobility current
  field_simp

end SpaceCharge

end Englib
