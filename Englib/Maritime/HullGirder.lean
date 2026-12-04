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
# Bending of a ship hull

The hull is a long beam. The still-water moment `Msw` and the wave moment `Mw` bend it; the deck and
the bottom carry the stress `(Msw + Mw) / Z`.

## Main definitions

* `HullGirder.stress`: `|Msw + Mw| / Z`.

## Main statements

* `HullGirder.stress_le_iff`: **safe exactly when `|Msw + Mw| ≤ σa Z`**.
* `HullGirder.stress_le_sum`: the stress is at most the two moments taken separately.

## Implementation notes

Signs distinguish hogging and sagging. Values of the wave moment and the allowed stress come from
the rules of a classification society, which Englib does not transcribe.

## Tags

hull girder, longitudinal strength, section modulus, ship structures
-/

namespace Englib

namespace HullGirder

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stress (Pa): moments `Msw`, `Mw` (N m), section modulus `Z` (m³). -/
def stress (Msw Mw Z : K) : K := |Msw + Mw| / Z

/-- **Safe exactly when `|Msw + Mw| ≤ σa Z`.** -/
theorem stress_le_iff {Msw Mw Z σa : K} (hZ : 0 < Z) :
    stress Msw Mw Z ≤ σa ↔ |Msw + Mw| ≤ σa * Z := by
  unfold stress
  exact div_le_iff₀ hZ

/-- The stress is at most the two moments taken separately. -/
theorem stress_le_sum {Msw Mw Z : K} (hZ : 0 < Z) :
    stress Msw Mw Z ≤ (|Msw| + |Mw|) / Z :=
  div_le_div_of_nonneg_right (abs_add_le Msw Mw) hZ.le

end HullGirder

end Englib
