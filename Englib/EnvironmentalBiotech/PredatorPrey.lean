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
# Biological pest control (Lotka–Volterra)

A pest `x` grows at the rate `a` and is eaten by a natural enemy `y` (rate `b x y`); the enemy grows
by `c b x y` and dies at the rate `d`. The balance point is `x = d / (c b)`, `y = a / b`.

## Main definitions

* `PredatorPrey.dx`, `PredatorPrey.dy`: the rates of change.
* `PredatorPrey.pestStar`, `PredatorPrey.enemyStar`.

## Main statements

* `PredatorPrey.balance`: **at the balance point neither population changes**.
* `PredatorPrey.pestStar_anti`: a more efficient enemy keeps the pest lower.

## Implementation notes

The classical model; real populations have limits and delays.

## Tags

biological control, Lotka–Volterra, predator, pest
-/

namespace Englib

namespace PredatorPrey

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Rate of change of the pest. -/
def dx (a b x y : K) : K := a * x - b * x * y

/-- Rate of change of the enemy. -/
def dy (b c d x y : K) : K := c * b * x * y - d * y

/-- Pest at the balance point. -/
def pestStar (b c d : K) : K := d / (c * b)

/-- Enemy at the balance point. -/
def enemyStar (a b : K) : K := a / b

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **At the balance point neither population changes.** -/
theorem balance (a d : K) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    dx a b (pestStar b c d) (enemyStar a b) = 0 ∧
      dy b c d (pestStar b c d) (enemyStar a b) = 0 := by
  unfold dx dy pestStar enemyStar
  constructor <;> field_simp <;> ring

/-- A more efficient enemy keeps the pest lower. -/
theorem pestStar_anti {b c c' d : K} (hd : 0 ≤ d) (hb : 0 < b) (hc : 0 < c) (h : c ≤ c') :
    pestStar b c' d ≤ pestStar b c d :=
  div_le_div_of_nonneg_left hd (mul_pos hc hb) (mul_le_mul_of_nonneg_right h hb.le)

end PredatorPrey

end Englib
