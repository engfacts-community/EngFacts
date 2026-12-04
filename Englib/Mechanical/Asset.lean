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
# Overall equipment effectiveness (OEE)

OEE multiplies three shares: time running (availability), speed (performance) and good parts
(quality).

## Main definitions

* `Asset.oee`: `a p q`.

## Main statements

* `Asset.oee_le_availability`, `Asset.oee_le_performance`, `Asset.oee_le_quality`: **OEE is never
  above any of its three shares**.
* `Asset.oee_counts`: **OEE is good parts times ideal cycle time over planned time**.

## Tags

OEE, availability, performance, quality, asset management
-/

namespace Englib

namespace Asset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Overall equipment effectiveness: availability `a`, performance `p`, quality `q`. -/
def oee (a p q : K) : K := a * p * q

/-- OEE is never above the availability. -/
theorem oee_le_availability {a p q : K} (ha : 0 ≤ a) (hp : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1) :
    oee a p q ≤ a := by
  have h : p * q ≤ 1 := by nlinarith
  unfold oee
  nlinarith [mul_le_mul_of_nonneg_left h ha]

/-- OEE is never above the performance. -/
theorem oee_le_performance {a p q : K} (ha : a ≤ 1) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq : q ≤ 1) :
    oee a p q ≤ p := by
  have h : a * q ≤ 1 := by nlinarith
  unfold oee
  nlinarith [mul_le_mul_of_nonneg_left h hp]

/-- OEE is never above the quality. -/
theorem oee_le_quality {a p q : K} (ha : a ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ 1) (hq : 0 ≤ q) :
    oee a p q ≤ q := by
  have h : a * p ≤ 1 := by nlinarith
  unfold oee
  nlinarith [mul_le_mul_of_nonneg_left h hq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **OEE from counts**: planned time `T`, run time `R`, ideal cycle time `c`, parts made `n`, good
parts `m`. -/
theorem oee_counts {T R c n m : K} (hT : T ≠ 0) (hR : R ≠ 0) (hn : n ≠ 0) :
    oee (R / T) (c * n / R) (m / n) = c * m / T := by
  unfold oee
  field_simp

end Asset

end Englib
