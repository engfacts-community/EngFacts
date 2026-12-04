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
# Water turbines

Power of a hydro plant, and the flow that gives the most power when the pipe loses head.

## Main definitions

* `Hydro.power`: `η ρ g Q H`.
* `Hydro.netHead`: head left after a pipe loss `k Q²`.

## Main statements

* `Hydro.best_flow`: **no flow gives more power than `q` with `3 k q² = H`**.
* `Hydro.loss_third`: at that flow the pipe loses a third of the head.

## Implementation notes

The efficiency `η` is taken constant; real turbines vary with the flow. The loss `k Q²` is that of a
fully turbulent pipe.

## Tags

hydropower, head loss, optimal flow
-/

namespace Englib

namespace Hydro

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Power (W): efficiency `η`, water density `ρ` (kg/m³), gravity `g` (m/s²), flow `Q` (m³/s),
net head `H` (m). -/
def power (η ρ g Q H : K) : K := η * ρ * g * Q * H

/-- Net head (m) with a pipe loss `k Q²` from the gross head `H`. -/
def netHead (H k Q : K) : K := H - k * Q ^ 2

/-- **Best flow**: if `3 k q² = H`, no other flow gives more power. -/
theorem best_flow {η ρ g H k q Q : K} (hc : 0 ≤ η * ρ * g) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hQ : 0 ≤ Q) (hH : 3 * k * q ^ 2 = H) :
    power η ρ g Q (netHead H k Q) ≤ power η ρ g q (netHead H k q) := by
  unfold power netHead
  have key : Q * (H - k * Q ^ 2) ≤ q * (H - k * q ^ 2) := by
    have : 0 ≤ k * (Q - q) ^ 2 * (Q + 2 * q) :=
      mul_nonneg (mul_nonneg hk (sq_nonneg _)) (by linarith)
    rw [← hH]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hc]

/-- At the best flow the pipe loses a third of the head. -/
theorem loss_third {H k q : K} (hH : 3 * k * q ^ 2 = H) : k * q ^ 2 = H / 3 := by
  linarith

end Hydro

end Englib
