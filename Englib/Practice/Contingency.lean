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
# Risk contingency

A project lists risks `i`, each with a probability `p i` and a cost `c i`. The expected cost
`∑ pᵢ cᵢ` is a common basis for a contingency.

## Main definitions

* `Contingency.expected`: `∑ pᵢ cᵢ`.
* `Contingency.worst`: `∑ cᵢ`.

## Main statements

* `Contingency.expected_le_worst`: **expected cost at most the worst case**.
* `Contingency.expected_nonneg`: never negative.

## Implementation notes

Risks treated one by one; the expected cost is not a bound on what can happen.

## Tags

risk, contingency, expected value
-/

namespace Englib

namespace Contingency

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Expected cost `∑ pᵢ cᵢ`. -/
def expected {n : ℕ} (p c : Fin n → K) : K := ∑ i, p i * c i

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Cost if every risk happens, `∑ cᵢ`. -/
def worst {n : ℕ} (c : Fin n → K) : K := ∑ i, c i

/-- **The expected cost is at most the worst case.** -/
theorem expected_le_worst {n : ℕ} {p c : Fin n → K} (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, p i ≤ 1) :
    expected p c ≤ worst c :=
  sum_le_sum fun i _ => mul_le_of_le_one_left (h0 i) (h1 i)

/-- The expected cost is never negative. -/
theorem expected_nonneg {n : ℕ} {p c : Fin n → K} (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ expected p c :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (hc i)

end Contingency

end Englib
