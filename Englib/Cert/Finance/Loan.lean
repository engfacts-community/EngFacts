/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Finance.Loan

/-!
# Loan certificates (JSON)

A `loan` certificate claims that equal payments repay a loan within a number of periods.

```json
{ "kind": "loan", "amount": {}, "rate": {}, "periods": 240, "payment": {} }
```

Units: money, rate per period (for example 1/300 per month), periods, money. Fixed rate, payments at
the end of each period, no fees.

## Main definitions

* `Cert.LoanLit`, `Cert.VerifiedLoan`, `Cert.verifyLoanJson`.

## Main statements

* `Cert.VerifiedLoan.repaid`: **after the last payment nothing is owed**.

## Tags

certificate, JSON, loan, mortgage, annuity
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LoanLit where
  /-- Must be `"loan"`. -/
  kind : String
  /-- Amount borrowed. -/
  amount : RatLit
  /-- Interest rate per period. -/
  rate : RatLit
  /-- Number of payments. -/
  periods : Nat
  /-- Payment per period. -/
  payment : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified loan certificate. -/
structure VerifiedLoan where
  /-- Amount. -/
  L : ℚ
  /-- Rate. -/
  r : ℚ
  /-- Periods. -/
  n : ℕ
  /-- Payment. -/
  a : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < r ∧ 0 < n ∧ Loan.payment L r n ≤ a

/-- **After the last payment nothing is owed.** -/
theorem VerifiedLoan.repaid (V : VerifiedLoan) : Loan.balance V.L V.r V.a V.n ≤ 0 := by
  obtain ⟨hr, hn, ha⟩ := V.ok
  have hq : 1 < (1 + V.r) ^ V.n := one_lt_pow₀ (by linarith) hn.ne'
  have h0 := Loan.balance_payment V.L hr.ne' (sub_ne_zero.mpr hq.ne')
  rw [Loan.balance_eq _ _ hr.ne'] at h0 ⊢
  have hf : 0 ≤ ((1 + V.r) ^ V.n - 1) / V.r := div_nonneg (by linarith) hr.le
  rw [mul_div_assoc] at h0 ⊢
  nlinarith [mul_le_mul_of_nonneg_right ha hf]

/-- Validate a raw `loan` certificate. -/
def verifyLoan (c : LoanLit) : Except String VerifiedLoan := do
  unless c.kind = "loan" do throw s!"kind: expected \"loan\", got \"{c.kind}\""
  checkVector "data" #[c.amount, c.rate, c.payment] 3
  let L := c.amount.toRat
  let r := c.rate.toRat
  let n := c.periods
  let a := c.payment.toRat
  if h : 0 < r ∧ 0 < n ∧ Loan.payment L r n ≤ a then pure ⟨L, r, n, a, h⟩
  else
    unless decide (0 < r) do throw "rate: must be positive"
    unless 0 < n do throw "periods: must be at least 1"
    throw s!"a payment of {showDec a 2} does not repay the loan in {n} periods; at least \
      {showDecUp (Loan.payment L r n) 2} is needed"

/-- Parse a JSON string and `verifyLoan` it. -/
def verifyLoanJson (s : String) : Except String VerifiedLoan := do
  let j ← Json.parse s
  let c ← fromJson? (α := LoanLit) j
  verifyLoan c

end Englib.Cert
