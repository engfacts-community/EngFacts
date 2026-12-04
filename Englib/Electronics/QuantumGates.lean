/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error budget of a quantum circuit

Each gate of a circuit fails with a probability `p`, independently. All `n` gates succeed with the
probability `(1 - p)ⁿ`.

## Main definitions

* `QuantumGates.success`: `(1 - p)ⁿ`.

## Main statements

* `QuantumGates.success_ge`: **at least `1 - n p`** (a union bound).
* `QuantumGates.budget`: if `n p ≤ 1 - s`, the circuit succeeds with probability at least `s`.
* `QuantumGates.success_anti`: more gates, less success.

## Implementation notes

Independent errors; correlated noise and error correction are not included.

## Tags

quantum computing, gate error, fidelity, error budget
-/

namespace Englib

namespace QuantumGates

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Probability that `n` gates of error `p` all succeed. -/
def success (p : K) (n : ℕ) : K := (1 - p) ^ n

/-- **At least `1 - n p`.** -/
theorem success_ge {p : K} (hp1 : p ≤ 1) (n : ℕ) : 1 - n * p ≤ success p n := by
  unfold success
  have := one_add_mul_le_pow (a := -p) (by linarith) n
  rw [← sub_eq_add_neg] at this
  linarith

/-- If `n p ≤ 1 - s`, the circuit succeeds with probability at least `s`. -/
theorem budget {p s : K} {n : ℕ} (hp1 : p ≤ 1) (h : n * p ≤ 1 - s) : s ≤ success p n := by
  have := success_ge hp1 n
  linarith

/-- More gates, less success. -/
theorem success_anti {p : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n m : ℕ} (h : n ≤ m) :
    success p m ≤ success p n :=
  pow_le_pow_of_le_one (by linarith) (by linarith) h

end QuantumGates

end Englib
