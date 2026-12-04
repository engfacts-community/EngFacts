/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing a traverse

A closed traverse should come back to its start, but measured legs `d i` (eastings or northings)
leave a misclosure `e = ∑ dᵢ`. The Bowditch (compass) rule gives each leg the share `e lᵢ / L` of
the error, where `l i` is its length and `L = ∑ lᵢ`.

## Main definitions

* `Traverse.corrected`: legs after the correction, `dᵢ − e lᵢ / L`.

## Main statements

* `Traverse.closes`: **the corrected legs sum to zero**.
* `Traverse.corrected_of_closed`: a closed traverse is left unchanged.

## Implementation notes

Apply to the eastings and to the northings separately. The rule spreads the error; it does not
find a blunder.

## Tags

surveying, traverse, Bowditch rule, compass rule
-/

namespace Englib

namespace Traverse

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Legs after the Bowditch correction: `dᵢ − (∑ d) lᵢ / ∑ l`. -/
def corrected {n : ℕ} (d l : Fin n → K) : Fin n → K :=
  fun i => d i - (∑ j, d j) * l i / ∑ j, l j

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The corrected legs sum to zero.** -/
theorem closes {n : ℕ} {d l : Fin n → K} (hL : ∑ j, l j ≠ 0) : ∑ i, corrected d l i = 0 := by
  unfold corrected
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ hL, sub_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A traverse that already closes is left unchanged. -/
theorem corrected_of_closed {n : ℕ} {d l : Fin n → K} (h : ∑ j, d j = 0) :
    corrected d l = d := by
  funext i
  simp [corrected, h]

end Traverse

end Englib
