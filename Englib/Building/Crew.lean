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
# Crew size and duration

A quantity of work `Q` done by `n` workers who each do `p` per day takes `Q / (n p)` days.

## Main definitions

* `Crew.duration`.

## Main statements

* `Crew.duration_double`: **twice the crew, half the time**.
* `Crew.duration_anti`: a larger crew never takes longer.

## Implementation notes

Only when the work can really be shared: space, learning and coordination limit this in practice.

## Tags

building organisation, crew, productivity, duration
-/

namespace Englib

namespace Crew

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Duration (days). -/
def duration (Q n p : K) : K := Q / (n * p)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Twice the crew, half the time.** -/
theorem duration_double (Q n p : K) : duration Q (2 * n) p = duration Q n p / 2 := by
  unfold duration
  rw [mul_assoc, div_mul_eq_div_div_swap]

/-- A larger crew never takes longer. -/
theorem duration_anti {Q n n' p : K} (hQ : 0 ≤ Q) (hn : 0 < n) (hp : 0 < p) (h : n ≤ n') :
    duration Q n' p ≤ duration Q n p :=
  div_le_div_of_nonneg_left hQ (mul_pos hn hp) (mul_le_mul_of_nonneg_right h hp.le)

end Crew

end Englib
