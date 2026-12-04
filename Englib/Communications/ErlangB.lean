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
# Blocked calls (Erlang B)

Calls arrive with a traffic `E` (erlangs) on `n` lines; a call that finds all lines busy is lost.
The
share lost follows the recurrence `B(0) = 1`, `B(n+1) = E B(n) / (n + 1 + E B(n))`.

## Main definitions

* `ErlangB.blocking`.

## Main statements

* `ErlangB.blocking_nonneg`, `ErlangB.blocking_le_one`: it is a probability.
* `ErlangB.blocking_succ_le`, `ErlangB.blocking_anti`: **more lines, fewer blocked calls**.
* `ErlangB.load_le`: `E (1 - B(n)) ≤ n`: the carried traffic never exceeds the number of lines.

## Implementation notes

Poisson arrivals, blocked calls cleared (the Erlang B assumptions).

## Tags

Erlang B, blocking probability, teletraffic, call centre
-/

namespace Englib

namespace ErlangB

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Blocking probability with `n` lines and a traffic `E`. -/
def blocking (E : K) : ℕ → K
  | 0 => 1
  | n + 1 => E * blocking E n / ((n : K) + 1 + E * blocking E n)

/-- It is not negative. -/
theorem blocking_nonneg {E : K} (hE : 0 ≤ E) : ∀ n, 0 ≤ blocking E n
  | 0 => by simp [blocking]
  | n + 1 => by
    have hB := blocking_nonneg hE n
    have h1 : 0 ≤ E * blocking E n := mul_nonneg hE hB
    have h2 : (0 : K) ≤ n := Nat.cast_nonneg n
    exact div_nonneg h1 (by linarith)

/-- It is at most 1. -/
theorem blocking_le_one {E : K} (hE : 0 ≤ E) : ∀ n, blocking E n ≤ 1
  | 0 => by simp [blocking]
  | n + 1 => by
    have h1 : 0 ≤ E * blocking E n := mul_nonneg hE (blocking_nonneg hE n)
    have h2 : (0 : K) ≤ n := Nat.cast_nonneg n
    exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- The carried traffic never exceeds the number of lines. -/
theorem load_le {E : K} (hE : 0 ≤ E) : ∀ n : ℕ, E * (1 - blocking E n) ≤ n
  | 0 => by simp [blocking]
  | n + 1 => by
    have ih := load_le hE n
    have h1 : 0 ≤ E * blocking E n := mul_nonneg hE (blocking_nonneg hE n)
    have h2 : (0 : K) ≤ n := Nat.cast_nonneg n
    have hd : 0 < (n : K) + 1 + E * blocking E n := by linarith
    have e : 1 - blocking E (n + 1) = ((n : K) + 1) / ((n : K) + 1 + E * blocking E n) := by
      simp only [blocking]
      rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [e, mul_div_assoc', div_le_iff₀ hd]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show E ≤ (n : K) + 1 + E * blocking E n by linarith)
      (show (0 : K) ≤ n + 1 by linarith)]

/-- **More lines, fewer blocked calls.** -/
theorem blocking_succ_le {E : K} (hE : 0 ≤ E) (n : ℕ) : blocking E (n + 1) ≤ blocking E n := by
  have hB := blocking_nonneg hE n
  have a := load_le hE n
  have h1 : 0 ≤ E * blocking E n := mul_nonneg hE hB
  have h2 : (0 : K) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (n : K) + 1 + E * blocking E n := by linarith
  change E * blocking E n / ((n : K) + 1 + E * blocking E n) ≤ blocking E n
  rw [div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left a hB]

/-- More lines never block more calls, for any number of extra lines. -/
theorem blocking_anti {E : K} (hE : 0 ≤ E) {n m : ℕ} (h : n ≤ m) : blocking E m ≤ blocking E n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (blocking_succ_le hE _).trans ih

end ErlangB

end Englib
