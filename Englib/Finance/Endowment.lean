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
# Endowment spending

A not-for-profit endowment of value `V` grows by `g` each year and spends a share `s`. After a year
it is worth `V (1 + g)(1 - s)`.

## Main definitions

* `Endowment.next`.

## Main statements

* `Endowment.keeps_iff`: **the value does not fall exactly when `(1 + g)(1 - s) ≥ 1`**.
* `Endowment.after`: after `n` years, `V ((1 + g)(1 - s))ⁿ`.

## Implementation notes

Constant growth; real returns vary (see `Returns`).

## Tags

not-for-profit finance, endowment, spending rule
-/

namespace Englib

namespace Endowment

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Value after one year. -/
def next (V g s : K) : K := V * ((1 + g) * (1 - s))

/-- **The value does not fall exactly when `(1 + g)(1 - s) ≥ 1`.** -/
theorem keeps_iff {V g s : K} (hV : 0 < V) : V ≤ next V g s ↔ 1 ≤ (1 + g) * (1 - s) := by
  unfold next
  constructor
  · intro h
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) hV
    linarith
  · intro h
    nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- After `n` years. -/
theorem after (V g s : K) (n : ℕ) :
    (Nat.iterate (fun x => next x g s) n V) = V * ((1 + g) * (1 - s)) ^ n := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold next
    ring

end Endowment

end Englib
