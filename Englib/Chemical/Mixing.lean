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
# Mixing streams

Streams of mass `m i` with concentrations (or temperatures) `c i` mix to `∑ m c / ∑ m`.

## Main definitions

* `Mixing.mix`.

## Main statements

* `Mixing.mix_le`, `Mixing.le_mix`: **the mix lies between the poorest and the richest stream**.
* `Mixing.mix_const`: streams that are all alike give the same value.

## Implementation notes

Ideal mixing (no reaction, no volume change; for temperatures, equal heat capacities).

## Tags

mixing, weighted average, mass balance
-/

namespace Englib

namespace Mixing

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

variable {ι : Type} [Fintype ι]

/-- Mixed concentration. -/
def mix (m c : ι → K) : K := (∑ i, m i * c i) / ∑ i, m i

/-- **Never richer than the richest stream.** -/
theorem mix_le {m c : ι → K} {M : K} (hm : ∀ i, 0 ≤ m i) (hpos : 0 < ∑ i, m i)
    (hc : ∀ i, c i ≤ M) : mix m c ≤ M := by
  unfold mix
  rw [div_le_iff₀ hpos, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hc i) (hm i)]

/-- **Never poorer than the poorest stream.** -/
theorem le_mix {m c : ι → K} {L : K} (hm : ∀ i, 0 ≤ m i) (hpos : 0 < ∑ i, m i)
    (hc : ∀ i, L ≤ c i) : L ≤ mix m c := by
  unfold mix
  rw [le_div_iff₀ hpos, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hc i) (hm i)]

omit [IsStrictOrderedRing K] in
/-- Streams that are all alike give the same value. -/
theorem mix_const {m : ι → K} (hpos : 0 < ∑ i, m i) (a : K) : mix m (fun _ => a) = a := by
  unfold mix
  rw [← sum_mul]
  field_simp

end Mixing

end Englib
