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
# Exit width

A rule allows a width `w` (mm) of exit for each person. Exits of total width `W` (mm) then serve
`W / w` people. The width per person comes from the rule that applies.

## Main definitions

* `Egress.capacity`: `W / w` people.

## Main statements

* `Egress.enough_iff`: **enough for `P` people exactly when `P w ≤ W`**.
* `Egress.capacity_add`: the capacities of two exits add up.

## Implementation notes

Width only: travel distance, number of exits and their position are separate rules.

## Tags

egress, exits, fire safety
-/

namespace Englib

namespace Egress

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- People served by a total exit width `W` at `w` per person: `W / w`. -/
def capacity (W w : K) : K := W / w

/-- **Enough for `P` people exactly when `P w ≤ W`.** -/
theorem enough_iff {W w P : K} (hw : 0 < w) : P ≤ capacity W w ↔ P * w ≤ W :=
  le_div_iff₀ hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The capacities of two exits add up. -/
theorem capacity_add (W₁ W₂ w : K) : capacity (W₁ + W₂) w = capacity W₁ w + capacity W₂ w :=
  add_div _ _ _

end Egress

end Englib
