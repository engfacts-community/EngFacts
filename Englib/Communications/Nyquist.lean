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
# Nyquist rate

Over a noiseless channel of bandwidth `B` (Hz) at most `2 B` symbols pass each second (Nyquist,
1928). With `2ᵏ` signal levels each symbol carries `k` bits.

## Main definitions

* `Nyquist.rate`: `2 B k` (bit/s).

## Main statements

* `Nyquist.enough_iff`: **a bit rate `R` fits exactly when `B ≥ R / (2 k)`**.
* `Nyquist.rate_mono`: more levels, more bits.

## Implementation notes

Noiseless channel: noise limits the number of levels (Shannon).

## Tags

data communications, Nyquist, bit rate
-/

namespace Englib

namespace Nyquist

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Highest bit rate `2 B k` (bit/s). -/
def rate (B : K) (k : ℕ) : K := 2 * B * k

/-- **The bit rate `R` fits exactly when `R / (2 k) ≤ B`.** -/
theorem enough_iff {B R : K} {k : ℕ} (hk : 0 < k) : R ≤ rate B k ↔ R / (2 * k) ≤ B := by
  unfold rate
  have : (0 : K) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- More levels, more bits. -/
theorem rate_mono {B : K} (hB : 0 ≤ B) {k m : ℕ} (h : k ≤ m) : rate B k ≤ rate B m := by
  unfold rate
  have : (k : K) ≤ m := by exact_mod_cast h
  nlinarith

end Nyquist

end Englib
