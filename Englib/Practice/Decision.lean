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
# Decision matrix

Options are compared on criteria `i` with weights `w i` and scores `s i`. The weighted score is
`∑ wᵢ sᵢ`.

## Main definitions

* `Decision.score`: `∑ wᵢ sᵢ`.

## Main statements

* `Decision.score_mono`: **better on every criterion, higher score** (weights `≥ 0`).
* `Decision.scale_iff`: scaling all weights by `c > 0` keeps the ranking.

## Implementation notes

The weights and scores are the judgement of the people deciding; the matrix only adds them up.

## Tags

decision making, weighted sum, systems engineering
-/

namespace Englib

namespace Decision

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Weighted score `∑ wᵢ sᵢ`. -/
def score {n : ℕ} (w s : Fin n → K) : K := ∑ i, w i * s i

/-- **An option at least as good on every criterion scores at least as high.** -/
theorem score_mono {n : ℕ} {w s s' : Fin n → K} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, s i ≤ s' i) :
    score w s ≤ score w s' :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-- Scaling all weights by `c > 0` keeps the ranking. -/
theorem scale_iff {n : ℕ} {w s s' : Fin n → K} {c : K} (hc : 0 < c) :
    score (fun i => c * w i) s ≤ score (fun i => c * w i) s' ↔ score w s ≤ score w s' := by
  have e : ∀ t : Fin n → K, score (fun i => c * w i) t = c * score w t := fun t => by
    unfold score
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e, e]
  exact ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩

end Decision

end Englib
