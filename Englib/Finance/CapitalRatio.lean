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
# Bank capital ratio

A bank holds the capital `C`. Each asset `a i` counts with a risk weight `w i` (a safe bond less
than a business loan). The ratio `C / ∑ wᵢ aᵢ` must be at least a minimum `k`. The weights and the
minimum come from the rules of the bank's supervisor and are inputs here.

## Main definitions

* `CapitalRatio.rwa`: risk-weighted assets `∑ wᵢ aᵢ`.
* `CapitalRatio.ratio`: `C / rwa`.

## Main statements

* `CapitalRatio.ok_iff`: **the minimum is met exactly while `rwa ≤ C / k`**.
* `CapitalRatio.rwa_mono`: riskier weights never lower the risk-weighted assets.

## Implementation notes

One ratio only; real rules add buffers, leverage and liquidity ratios.

## Tags

banking, capital adequacy, risk-weighted assets
-/

namespace Englib

namespace CapitalRatio

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Risk-weighted assets. -/
def rwa {n : ℕ} (w a : Fin n → K) : K := ∑ i, w i * a i

/-- Capital ratio. -/
def ratio {n : ℕ} (C : K) (w a : Fin n → K) : K := C / rwa w a

/-- **The minimum `k` is met exactly while `rwa ≤ C / k`.** -/
theorem ok_iff {n : ℕ} {C k : K} {w a : Fin n → K} (hk : 0 < k) (hR : 0 < rwa w a) :
    k ≤ ratio C w a ↔ rwa w a ≤ C / k := by
  unfold ratio
  rw [le_div_iff₀ hR, le_div_iff₀ hk, mul_comm]

/-- Riskier weights never lower the risk-weighted assets. -/
theorem rwa_mono {n : ℕ} {w w' a : Fin n → K} (ha : ∀ i, 0 ≤ a i) (h : ∀ i, w i ≤ w' i) :
    rwa w a ≤ rwa w' a :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (ha i)

end CapitalRatio

end Englib
