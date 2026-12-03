/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rolling bearings

## Main definitions

* `Bearing.life`: turns before damage, as a function of the load.
* `Bearing.damage`: share of the life used by several loads.

## Main statements

* `Bearing.life_mul`: **twice the load, an eighth of the life** (balls).
* `Bearing.damage_eq`: several loads damage as much as one mean load.
* `Bearing.life_anti`: more load, less life.

## Implementation notes

The exponent `p` is an input (3 is usual for balls). The life is a statistical one: some bearings
fail earlier. Speed, oil and dirt are not modelled.

## Tags

bearing, life, mean load
-/

open Finset

namespace Englib

namespace Bearing

variable {K : Type} [Field K]

/-- Life, in the unit of turns that the rating `C` is for. -/
def life (C : K) (p : ℕ) (P : K) : K := (C / P) ^ p

/-- A load `k` times larger divides the life by `k ^ p`. -/
theorem life_mul (C k P : K) (p : ℕ) : life C p (k * P) = life C p P / k ^ p := by
  rw [life, life, mul_comm, ← div_div, div_pow (C / P)]

/-- Share of the life used by `N i` turns at the load `P i`. -/
def damage {ι : Type} [Fintype ι] (C : K) (p : ℕ) (N P : ι → K) : K :=
  ∑ i, N i / life C p (P i)

/-- **Several loads damage as much as one mean load** `Q`, with `Q ^ p` the mean of the `P i ^ p`
weighted by the turns. -/
theorem damage_eq {ι : Type} [Fintype ι] {C Q : K} {p : ℕ} {N P : ι → K}
    (hQ : (∑ i, N i) * Q ^ p = ∑ i, N i * P i ^ p) :
    damage C p N P = (∑ i, N i) / life C p Q := by
  have e (n x : K) : n / life C p x = n * x ^ p / C ^ p := by
    rw [life, div_pow, div_div_eq_mul_div]
  rw [damage, sum_congr rfl fun i _ => e (N i) (P i), ← sum_div, ← hQ, e]

/-- **More load, less life.** -/
theorem life_anti [LinearOrder K] [IsStrictOrderedRing K] {C P Q : K} (p : ℕ) (hC : 0 ≤ C)
    (hP : 0 < P) (h : P ≤ Q) : life C p Q ≤ life C p P :=
  pow_le_pow_left₀ (div_nonneg hC (hP.le.trans h)) (div_le_div_of_nonneg_left hC hP h) p

end Bearing

end Englib
