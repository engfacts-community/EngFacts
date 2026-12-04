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
# Limit of detection

A test with a straight calibration `signal = blank + m c` (slope `m`) and noise `σ` on the blank
detects concentrations above `k σ / m`. The factor `k` (often 3) is chosen by the method the user
follows.

## Main definitions

* `Detection.signal`, `Detection.limit`.

## Main statements

* `Detection.detected_iff`: **the signal is above `blank + k σ` exactly when the concentration is
  at least the limit**.

## Implementation notes

Linear calibration near zero.

## Tags

environmental diagnostics, biosensor, limit of detection, calibration
-/

namespace Englib

namespace Detection

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Signal at the concentration `c`. -/
def signal (blank m c : K) : K := blank + m * c

/-- Limit of detection. -/
def limit (k σ m : K) : K := k * σ / m

/-- **Above `blank + k σ` exactly at concentrations from the limit on.** -/
theorem detected_iff {blank m k σ c : K} (hm : 0 < m) :
    blank + k * σ ≤ signal blank m c ↔ limit k σ m ≤ c := by
  unfold signal limit
  rw [div_le_iff₀ hm]
  constructor <;> intro h <;> linarith

end Detection

end Englib
