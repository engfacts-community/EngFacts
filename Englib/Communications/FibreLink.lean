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
# Power budget of a fibre link

Light launched at `P` dBm loses `α` dB per km, plus splices and connectors. The receiver needs at
least its sensitivity plus a margin.

## Main definitions

* `FibreLink.received`: received power (dBm).
* `FibreLink.maxLength`: longest link (km).

## Main statements

* `FibreLink.works_iff`: **the link works exactly when it is no longer than `maxLength`**.

## Implementation notes

Power budget only; dispersion can limit the length further at high bit rates.

## Tags

optical fibre, link budget, attenuation
-/

namespace Englib

namespace FibreLink

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Received power (dBm): launched `P`, attenuation `α` (dB/km), length `L` (km), total splice and
connector loss `S` (dB). -/
def received (P α L S : K) : K := P - α * L - S

/-- Longest link (km) for a sensitivity `s` and a margin `m` (dB). -/
def maxLength (P α S s m : K) : K := (P - S - s - m) / α

/-- **The link works exactly when it is no longer than `maxLength`.** -/
theorem works_iff {P α L S s m : K} (hα : 0 < α) :
    s + m ≤ received P α L S ↔ L ≤ maxLength P α S s m := by
  unfold received maxLength
  rw [le_div_iff₀ hα]
  constructor <;> intro h <;> linarith

end FibreLink

end Englib
