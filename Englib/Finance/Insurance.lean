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
# Premiums and pooling

## Main definitions

* `Insurance.premium`: expected loss `p L` with a loading `θ`.
* `Insurance.pooledVariance`: variance of the average loss of `n` independent, identical policies,
  `σ² / n`.

## Main statements

* `Insurance.le_premium`: the premium covers the expected loss.
* `Insurance.pooledVariance_anti`: **more policies, less spread of the average loss**.

## Implementation notes

`σ² / n` is the standard result for independent losses; Englib takes it as the definition here.

## Tags

insurance, premium, expected loss, risk pooling
-/

namespace Englib

namespace Insurance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Premium: loading `θ`, probability `p`, loss `L`. -/
def premium (θ p L : K) : K := (1 + θ) * (p * L)

/-- Variance of the average loss of `n` policies of variance `v`. -/
def pooledVariance (v : K) (n : ℕ) : K := v / n

/-- The premium covers the expected loss. -/
theorem le_premium {θ p L : K} (hθ : 0 ≤ θ) (hpL : 0 ≤ p * L) : p * L ≤ premium θ p L := by
  unfold premium
  nlinarith

/-- **More policies, less spread of the average loss.** -/
theorem pooledVariance_anti {v : K} (hv : 0 ≤ v) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    pooledVariance v m ≤ pooledVariance v n :=
  div_le_div_of_nonneg_left hv (by exact_mod_cast hn) (by exact_mod_cast h)

end Insurance

end Englib
