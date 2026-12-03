/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loans and the cost of energy

## Main definitions

* `Loan.balance`: what is still owed after `k` payments.
* `Loan.payment`: the equal payment that repays a loan.
* `Loan.levelCost`: cost of one unit of product over the life of a plant.

## Main statements

* `Loan.balance_eq`: closed form.
* `Loan.balance_payment`: **the payment repays exactly the loan**.
* `Loan.levelCost_spec`: selling at this price pays exactly the costs.

## Implementation notes

Constant interest rate per period, payments at the end of each period. Taxes, inflation and risk are
not covered.

## Tags

loan, annuity, levelised cost
-/

open Finset

namespace Englib

namespace Loan

variable {K : Type} [Field K]

/-- What is still owed after `k` payments of `a`, for the loan `L` at the rate `r`. -/
def balance (L r a : K) : ℕ → K
  | 0 => L
  | k + 1 => balance L r a k * (1 + r) - a

/-- Closed form. -/
theorem balance_eq (L a : K) {r : K} (hr : r ≠ 0) (k : ℕ) :
    balance L r a k = L * (1 + r) ^ k - a * ((1 + r) ^ k - 1) / r := by
  induction k with
  | zero => simp [balance]
  | succ k ih =>
    rw [balance, ih]
    field_simp
    ring

/-- Equal payment that repays the loan in `n` periods. -/
def payment (L r : K) (n : ℕ) : K := L * r * (1 + r) ^ n / ((1 + r) ^ n - 1)

/-- **The payment repays exactly the loan.** -/
theorem balance_payment (L : K) {r : K} (hr : r ≠ 0) {n : ℕ} (hn : (1 + r) ^ n - 1 ≠ 0) :
    balance L r (payment L r n) n = 0 := by
  rw [balance_eq L _ hr, payment]
  field_simp
  ring

/-- Discounted costs over discounted production. -/
def levelCost {n : ℕ} (r : K) (cost output : Fin n → K) : K :=
  (∑ t, cost t / (1 + r) ^ (t : ℕ)) / ∑ t, output t / (1 + r) ^ (t : ℕ)

/-- **Selling at this price pays exactly the costs.** -/
theorem levelCost_spec {n : ℕ} {r : K} {cost output : Fin n → K}
    (h : ∑ t, output t / (1 + r) ^ (t : ℕ) ≠ 0) :
    ∑ t, (levelCost r cost output * output t - cost t) / (1 + r) ^ (t : ℕ) = 0 := by
  simp only [sub_div, mul_div_assoc, sum_sub_distrib, ← mul_sum]
  rw [levelCost, div_mul_cancel₀ _ h, sub_self]

end Loan

end Englib
