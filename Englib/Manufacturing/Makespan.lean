/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Makespan of a production plan

Jobs of length `p j` are given to `m` machines (`a j` is the machine of job `j`). Each machine works
through its jobs; the plan ends when the busiest machine ends.

## Main definitions

* `Makespan.load`: work given to one machine.

## Main statements

* `Makespan.total_le`: **if every machine ends by `T`, the total work is at most `m T`**.
* `Makespan.job_le`: every job fits within the load of its machine.

## Implementation notes

Lower bounds only, to judge how good a plan is; finding the best plan is hard in general.

## Tags

flexible manufacturing, scheduling, makespan, lower bound
-/

namespace Englib

namespace Makespan

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Work given to the machine `k`. -/
def load {n m : ℕ} (p : Fin n → K) (a : Fin n → Fin m) (k : Fin m) : K :=
  ∑ j ∈ univ with a j = k, p j

/-- **If every machine ends by `T`, the total work is at most `m T`.** -/
theorem total_le {n m : ℕ} {p : Fin n → K} {a : Fin n → Fin m} {T : K}
    (h : ∀ k, load p a k ≤ T) : ∑ j, p j ≤ m * T := by
  rw [← sum_fiberwise univ a p]
  calc ∑ k, load p a k ≤ ∑ _k : Fin m, T := sum_le_sum fun k _ => h k
    _ = m * T := by simp

/-- Every job fits within the load of its machine. -/
theorem job_le {n m : ℕ} {p : Fin n → K} (hp : ∀ j, 0 ≤ p j) (a : Fin n → Fin m) (j : Fin n) :
    p j ≤ load p a (a j) :=
  single_le_sum (f := p) (fun i _ => hp i) (by simp)

end Makespan

end Englib
