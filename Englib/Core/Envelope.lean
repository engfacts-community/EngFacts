/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Envelopes of load combinations

A design must hold for every combination of actions: dead load, live load, wind, snow, traffic.
Each action `i` enters with a factor `γᵢ` between a lowest and a highest value (for example
between 1 and 1.35 for a permanent load, between 0 and 1.5 for a variable one; the values come
from the standard followed and are inputs here). In a linear model each action `i` alone causes
the result `aᵢ` (a force, a moment, a displacement), and a combination causes `∑ γᵢ aᵢ`.

The worst combination is found without trying them all: take the highest factor where `aᵢ ≥ 0`
and the lowest where `aᵢ < 0`. This file proves that this bound holds for every combination and
that it is reached, so it is not conservative.

## Main definitions

* `Envelope.worst lo hi a`: `∑ max (loᵢ aᵢ) (hiᵢ aᵢ)`.
* `Envelope.best lo hi a`: `∑ min (loᵢ aᵢ) (hiᵢ aᵢ)`.

## Main statements

* `Envelope.le_worst`: **every combination gives at most `worst`**.
* `Envelope.worst_attained`: some combination gives exactly `worst`.
* `Envelope.best_le`: every combination gives at least `best`.
* `Envelope.abs_le`: `|∑ γᵢ aᵢ| ≤ max worst (−best)`.
* `Envelope.superposition`: in a linear model `K u = f`, combined loads give combined results.

## Implementation notes

Each factor varies on its own. Rules that tie factors together (accompanying values, exclusive
actions) define smaller sets of combinations: the bound still holds for them, but may no longer
be reached.

## Tags

load combination, envelope, partial factors, superposition
-/

namespace Englib

namespace Envelope

open Finset Matrix

variable {ι : Type*} [Fintype ι]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Worst (largest) result over all combinations: `∑ max (loᵢ aᵢ) (hiᵢ aᵢ)`. -/
def worst (lo hi a : ι → F) : F := ∑ i, max (lo i * a i) (hi i * a i)

/-- Best (smallest) result over all combinations: `∑ min (loᵢ aᵢ) (hiᵢ aᵢ)`. -/
def best (lo hi a : ι → F) : F := ∑ i, min (lo i * a i) (hi i * a i)

/-- `γ` is a combination: every factor lies in its range. -/
def InBox (lo hi γ : ι → F) : Prop := ∀ i, lo i ≤ γ i ∧ γ i ≤ hi i

omit [Fintype ι] in
/-- One term: `γ a` lies between `min (lo a) (hi a)` and `max (lo a) (hi a)`. -/
lemma term_mem {lo hi γ a : F} (h : lo ≤ γ ∧ γ ≤ hi) :
    min (lo * a) (hi * a) ≤ γ * a ∧ γ * a ≤ max (lo * a) (hi * a) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 ha),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 ha)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 ha),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 ha)⟩

/-- **Every combination gives at most `worst`.** -/
theorem le_worst {lo hi γ a : ι → F} (h : InBox lo hi γ) : ∑ i, γ i * a i ≤ worst lo hi a :=
  sum_le_sum fun i _ => (term_mem (h i)).2

/-- Every combination gives at least `best`. -/
theorem best_le {lo hi γ a : ι → F} (h : InBox lo hi γ) : best lo hi a ≤ ∑ i, γ i * a i :=
  sum_le_sum fun i _ => (term_mem (h i)).1

omit [IsStrictOrderedRing F] in
/-- **The worst case is reached** by a combination (if every range is not empty). -/
theorem worst_attained {lo hi a : ι → F} (hlh : ∀ i, lo i ≤ hi i) :
    ∃ γ, InBox lo hi γ ∧ ∑ i, γ i * a i = worst lo hi a := by
  classical
  refine ⟨fun i => if lo i * a i ≤ hi i * a i then hi i else lo i, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hlh i, le_rfl⟩
    · exact ⟨le_rfl, hlh i⟩
  · refine sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm

/-- The size of every combination is at most `max worst (−best)`. -/
theorem abs_le {lo hi γ a : ι → F} (h : InBox lo hi γ) :
    |∑ i, γ i * a i| ≤ max (worst lo hi a) (-best lo hi a) := by
  rw [_root_.abs_le]
  have h1 := le_worst (a := a) h
  have h2 := best_le (a := a) h
  constructor
  · have := le_max_right (worst lo hi a) (-best lo hi a)
    linarith
  · exact h1.trans (le_max_left _ _)

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **Superposition**: if `K uᵢ = fᵢ` for each action, `K (∑ γᵢ uᵢ) = ∑ γᵢ fᵢ`. -/
theorem superposition {n : Type*} [Fintype n] {K : Matrix n n F} {u f : ι → n → F}
    (h : ∀ i, K *ᵥ u i = f i) (γ : ι → F) : K *ᵥ (∑ i, γ i • u i) = ∑ i, γ i • f i := by
  rw [mulVec_sum]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, h i]

end Envelope

end Englib
