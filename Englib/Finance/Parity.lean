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
# Forward exchange rates (covered interest parity)

With a spot rate `S` (home currency per unit of foreign currency), home rate `i` and foreign rate
`j`, the forward rate without arbitrage is `F = S (1 + i) / (1 + j)`.

## Main definitions

* `Parity.forward`.
* `Parity.abroad`: one unit of home currency converted, invested abroad, converted back at `F`.

## Main statements

* `Parity.abroad_forward`: **at the parity forward rate, investing abroad gives the same as at
  home**.

## Implementation notes

No fees, no default, same term for both rates.

## Tags

interest rate parity, forward rate, exchange rate, international finance
-/

namespace Englib

namespace Parity

variable {K : Type} [Field K]

/-- Forward rate. -/
def forward (S i j : K) : K := S * (1 + i) / (1 + j)

/-- Home currency after investing one unit abroad at `j` and converting back at `F`. -/
def abroad (S j F : K) : K := 1 / S * (1 + j) * F

/-- **At the parity forward rate, abroad = home.** -/
theorem abroad_forward {S i j : K} (hS : S ≠ 0) (hj : 1 + j ≠ 0) :
    abroad S j (forward S i j) = 1 + i := by
  unfold abroad forward
  field_simp

end Parity

end Englib
