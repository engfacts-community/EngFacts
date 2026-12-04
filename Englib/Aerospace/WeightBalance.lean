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
# Weight and balance

Before each flight, the pilot adds the masses `m i` of the aircraft, crew, fuel and baggage and
their arms `x i` from a datum. The centre of gravity is the total moment over the total mass.

## Main definitions

* `WeightBalance.mass`, `WeightBalance.moment`, `WeightBalance.cg`.

## Main statements

* `WeightBalance.cg_mem`: **if every item sits between `a` and `b`, so does the centre of
  gravity**.
* `WeightBalance.cg_mono`: moving items aft moves the centre of gravity aft.

## Implementation notes

Only along one axis. The limits of the envelope come from the flight manual of the aircraft.

## Tags

weight and balance, centre of gravity, loading
-/

namespace Englib

namespace WeightBalance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Total mass (kg) of the items `m i`. -/
def mass {n : ℕ} (m : Fin n → K) : K := ∑ i, m i

/-- Total moment (kg m): each mass times its arm `x i` (m from the datum). -/
def moment {n : ℕ} (m x : Fin n → K) : K := ∑ i, m i * x i

/-- Centre of gravity (m from the datum). -/
def cg {n : ℕ} (m x : Fin n → K) : K := moment m x / mass m

/-- **If every item sits between `a` and `b`, so does the centre of gravity.** -/
theorem cg_mem {n : ℕ} {m x : Fin n → K} {a b : K} (hm : ∀ i, 0 ≤ m i) (hM : 0 < mass m)
    (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) : a ≤ cg m x ∧ cg m x ≤ b := by
  unfold cg moment
  constructor
  · rw [le_div_iff₀ hM, mass, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hm i)
  · rw [div_le_iff₀ hM, mass, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm i)

/-- Moving items aft (larger arms) moves the centre of gravity aft. -/
theorem cg_mono {n : ℕ} {m x y : Fin n → K} (hm : ∀ i, 0 ≤ m i) (hM : 0 < mass m)
    (h : ∀ i, x i ≤ y i) : cg m x ≤ cg m y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i)) hM.le

end WeightBalance

end Englib
