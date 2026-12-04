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
# Speed-up on many processors (Amdahl's law)

A share `p` of a program runs in parallel on `n` processors; the rest runs on one.

## Main definitions

* `Parallel.speedup`: `1 / ((1 - p) + p / n)`.

## Main statements

* `Parallel.speedup_le_inv`: **the speed-up never exceeds `1 / (1 - p)`**, however many processors.
* `Parallel.speedup_le_n`: nor the number of processors.
* `Parallel.speedup_one`: one processor, no speed-up.

## Implementation notes

The cost of communication between processors is ignored, so real speed-ups are lower.

## Tags

Amdahl's law, parallel computing, speed-up
-/

namespace Englib

namespace Parallel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Speed-up with `n` processors when a share `p` of the work runs in parallel. -/
def speedup (p n : K) : K := 1 / ((1 - p) + p / n)

/-- **The serial part caps the speed-up.** -/
theorem speedup_le_inv {p n : K} (hp0 : 0 ≤ p) (hp : p < 1) (hn : 0 < n) :
    speedup p n ≤ 1 / (1 - p) := by
  unfold speedup
  apply one_div_le_one_div_of_le (by linarith)
  have := div_nonneg hp0 hn.le
  linarith

/-- The speed-up never exceeds the number of processors. -/
theorem speedup_le_n {p n : K} (hp1 : p ≤ 1) (hn : 1 ≤ n) : speedup p n ≤ n := by
  have hn0 : n ≠ 0 := (by linarith : (0 : K) < n).ne'
  have e : n * ((1 - p) + p / n) = n * (1 - p) + p := by
    field_simp
  have h1 : 1 ≤ n * ((1 - p) + p / n) := by
    rw [e]
    nlinarith
  have hd : 0 < (1 - p) + p / n := by
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith
  unfold speedup
  rw [div_le_iff₀ hd]
  linarith

/-- One processor, no speed-up. -/
theorem speedup_one (p : K) : speedup p 1 = 1 := by
  simp [speedup]

end Parallel

end Englib
