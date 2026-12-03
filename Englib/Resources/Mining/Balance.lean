/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating ore

## Main definitions

* `Ore.IsSplit`: feed split into a rich and a poor part.

## Main statements

* `Ore.IsSplit.share`: **share of the feed that becomes the rich part**, from samples only.
* `Ore.IsSplit.recovery`: share of the metal that is kept.
* `Ore.IsSplit.recovery_le`: never more than all.

## Implementation notes

Steady plant; the samples represent the whole flow.

## Tags

ore, mineral processing, recovery
-/

namespace Englib

namespace Ore

variable {K : Type} [Field K]

/-- One unit of feed with metal content `f` gives `s` of a rich part (content `c`) and the rest as
waste (content `t`). -/
structure IsSplit (f c t s : K) : Prop where
  /-- Balance of the metal. -/
  metal : f = s * c + (1 - s) * t

namespace IsSplit

variable {f c t s : K}

/-- **Share of the feed that becomes the rich part.** -/
theorem share (h : IsSplit f c t s) (hd : c ≠ t) : s = (f - t) / (c - t) := by
  rw [eq_div_iff (sub_ne_zero.mpr hd)]
  linear_combination -h.metal

/-- Share of the metal that is kept. -/
theorem recovery (h : IsSplit f c t s) (hd : c ≠ t) :
    s * c / f = c * (f - t) / (f * (c - t)) := by
  rw [h.share hd, div_mul_eq_mul_div, div_div, mul_comm (f - t) c, mul_comm (c - t) f]

/-- **Never more than all the metal is kept.** -/
theorem recovery_le [LinearOrder K] [IsStrictOrderedRing K] (h : IsSplit f c t s) (hf : 0 < f)
    (ht : 0 ≤ t) (hs : s ≤ 1) : s * c / f ≤ 1 := by
  rw [div_le_one hf, h.metal]
  linarith [mul_nonneg (sub_nonneg.mpr hs) ht]

end IsSplit

end Ore

end Englib
