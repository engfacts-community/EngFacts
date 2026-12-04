/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stairs

A stair climbs the height `H` with equal risers no higher than `r`. The building rule that applies
gives `r` and a range for `2 R + G` (riser `R`, going `G`, Blondel's rule); both are inputs here.

## Main definitions

* `Stair.risers`: `⌈H / r⌉`.
* `Stair.riser`: the height of each riser.
* `Stair.Blondel`: `a ≤ 2 R + G ≤ b`.

## Main statements

* `Stair.riser_le`: **each riser is at most `r`**.
* `Stair.risers_least`: **no stair with fewer risers keeps them at most `r`**.

## Implementation notes

Headroom, landings and handrails are not covered.

## Tags

architectural engineering, stairs, risers, Blondel
-/

namespace Englib

namespace Stair



/-- Number of risers. -/
def risers (H r : ℚ) : ℕ := ⌈H / r⌉₊

/-- Height of each riser. -/
def riser (H r : ℚ) : ℚ := H / risers H r

/-- Blondel's rule, with the range `[a, b]` from the rule that applies. -/
def Blondel (a b R G : ℚ) : Prop := a ≤ 2 * R + G ∧ 2 * R + G ≤ b

/-- **Each riser is at most `r`.** -/
theorem riser_le {H r : ℚ} (hH : 0 < H) (hr : 0 < r) : riser H r ≤ r := by
  unfold riser risers
  have h1 : H / r ≤ ⌈H / r⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℚ) < ⌈H / r⌉₊ := lt_of_lt_of_le (div_pos hH hr) h1
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hr] at h1
  linarith

/-- **No stair with fewer risers keeps them at most `r`.** -/
theorem risers_least {H r : ℚ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (h : H / n ≤ r) :
    risers H r ≤ n := by
  unfold risers
  rw [Nat.ceil_le, div_le_iff₀ hr]
  rw [div_le_iff₀ (by exact_mod_cast hn)] at h
  linarith

end Stair

end Englib
