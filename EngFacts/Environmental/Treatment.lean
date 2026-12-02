/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Treatment trains: removal in series

A water or wastewater treatment train passes the flow through stages in
series; stage `i` removes the fraction `ηᵢ ∈ [0, 1]` of what reaches it. The
effluent concentration is `C_in Πᵢ (1 − ηᵢ)` and the overall removal is
`η = 1 − Πᵢ (1 − ηᵢ)`.

## Main definitions

* `Treatment.passing η`: the fraction `Πᵢ (1 − ηᵢ)` that passes the train.
* `Treatment.removal η`: overall removal `1 − Πᵢ (1 − ηᵢ)`.

## Main statements

* `Treatment.le_removal`: the train removes at least as much as any stage.
* `Treatment.removal_le_sum`: and at most the sum of the stage removals
  (Weierstrass product inequality).
* `Treatment.logRemoval_prod`: log removal values (pathogen "log credits")
  add up along the train.

## Implementation notes

Stages are independent and act on concentration only (no recycle, no
dilution). Removal fractions are given; deriving them from process models is
outside this module.

## References

* [MWH (J. C. Crittenden et al.), *Water Treatment: Principles and Design*][crittenden2012]

## Tags

water treatment, removal efficiency, log removal, treatment train
-/

open Finset

namespace EngFacts

namespace Treatment

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι : Type} [Fintype ι]

/-- Fraction of the influent that passes the whole train. -/
def passing (η : ι → F) : F := ∏ i, (1 - η i)

/-- Overall removal of the train. -/
def removal (η : ι → F) : F := 1 - passing η

variable {η : ι → F}

/-- The train removes at least as much as any of its stages. -/
theorem le_removal (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) (j : ι) : η j ≤ removal η := by
  classical
  have hpass : passing η ≤ 1 - η j := by
    unfold passing
    rw [← mul_prod_erase univ (fun i => 1 - η i) (mem_univ j)]
    have hle : ∏ i ∈ univ.erase j, (1 - η i) ≤ 1 :=
      prod_le_one₀ (fun i _ => by linarith [h1 i]) (fun i _ => by linarith [h0 i])
    nlinarith [h1 j]
  unfold removal
  linarith

omit [Fintype ι] in
/-- Weierstrass product inequality: `Π (1 − aᵢ) ≥ 1 − Σ aᵢ` for `aᵢ ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod (s : Finset ι) (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) :
    1 - ∑ i ∈ s, η i ≤ ∏ i ∈ s, (1 - η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, η i := sum_nonneg fun i _ => h0 i
    have ha1 : 0 ≤ 1 - η a := by linarith [h1 a]
    nlinarith [mul_le_mul_of_nonneg_left ih ha1, h0 a]

/-- The train removes at most the sum of the stage removals. -/
theorem removal_le_sum (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) : removal η ≤ ∑ i, η i := by
  have := one_sub_sum_le_prod univ h0 h1
  unfold removal passing
  linarith

/-- **Log removal values add**: `−log_b Πᵢ pᵢ = Σᵢ (−log_b pᵢ)` for the
fractions `pᵢ > 0` passing each stage, in any base `b` (`b = 10` for the usual
log removal values). -/
theorem logRemoval_prod (b : ℝ) (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    -Real.logb b (∏ i, p i) = ∑ i, -Real.logb b (p i) := by
  rw [Real.logb_prod _ _ fun i _ => (hp i).ne', ← sum_neg_distrib]

end Treatment

end EngFacts
