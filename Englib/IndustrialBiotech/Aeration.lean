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
# Oxygen for cells in a fermenter

Air bubbles transfer oxygen at `kLa (C* - C)`; the cells use it at a rate `OUR`. In steady state
both are equal.

## Main definitions

* `Aeration.transfer`: `kLa (C* - C)`.
* `Aeration.steady`: steady oxygen level `C* - OUR / kLa`.

## Main statements

* `Aeration.transfer_steady`: in steady state, supply equals demand.
* `Aeration.steady_nonneg_iff`: **oxygen remains exactly when the demand is at most `kLa C*`**.

## Tags

oxygen transfer, kLa, bioreactor, bioprocessing
-/

namespace Englib

namespace Aeration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Oxygen transfer rate (mg/(L h)): `kLa` (1/h), saturation `Cs` and level `C` (mg/L). -/
def transfer (kLa Cs C : K) : K := kLa * (Cs - C)

/-- Steady oxygen level for an uptake rate `our`. -/
def steady (kLa Cs our : K) : K := Cs - our / kLa

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In steady state, supply equals demand. -/
theorem transfer_steady {kLa Cs our : K} (h : kLa ≠ 0) : transfer kLa Cs
    (steady kLa Cs our) = our := by
  unfold transfer steady
  field_simp
  ring

/-- **Oxygen remains exactly when the demand is at most `kLa Cs`.** -/
theorem steady_nonneg_iff {kLa Cs our : K} (h : 0 < kLa) :
    0 ≤ steady kLa Cs our ↔ our ≤ kLa * Cs := by
  unfold steady
  rw [sub_nonneg, div_le_iff₀ h, mul_comm]

end Aeration

end Englib
