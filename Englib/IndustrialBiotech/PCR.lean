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
# Polymerase chain reaction

Each PCR cycle copies a share `e` (the efficiency, from 0 to 1) of the DNA strands: after `n`
cycles there are `N₀ (1 + e)ⁿ` copies.

## Main definitions

* `PCR.copies`.

## Main statements

* `PCR.copies_full`: **at full efficiency each cycle doubles the DNA**.
* `PCR.copies_mono`: more cycles, more copies.
* `PCR.copies_eff`: higher efficiency, more copies.

## Implementation notes

Exponential phase only; the reaction saturates later.

## Tags

PCR, nucleic acids, amplification, efficiency
-/

namespace Englib

namespace PCR

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Copies after `n` cycles. -/
def copies (N₀ e : K) (n : ℕ) : K := N₀ * (1 + e) ^ n

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **At full efficiency each cycle doubles the DNA.** -/
theorem copies_full (N₀ : K) (n : ℕ) : copies N₀ 1 (n + 1) = 2 * copies N₀ 1 n := by
  unfold copies
  ring

/-- More cycles, more copies. -/
theorem copies_mono {N₀ e : K} (hN : 0 ≤ N₀) (he : 0 ≤ e) {n m : ℕ} (h : n ≤ m) :
    copies N₀ e n ≤ copies N₀ e m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) hN

/-- Higher efficiency, more copies. -/
theorem copies_eff {N₀ e e' : K} (hN : 0 ≤ N₀) (he : 0 ≤ e) (h : e ≤ e') (n : ℕ) :
    copies N₀ e n ≤ copies N₀ e' n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) hN

end PCR

end Englib
