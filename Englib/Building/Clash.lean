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
# Clash detection in building models

BIM software checks that a duct does not run through a beam. A first test uses boxes aligned with
the
axes: two boxes clash when they overlap on all three axes.

## Main definitions

* `Clash.Box`: a box from its lowest and highest corners.
* `Clash.Overlap`: the decidable test.
* `Clash.Mem`: a point in a box.

## Main statements

* `Clash.not_overlap`: **boxes that fail the test share no point**.
* `Clash.overlap_common`: **boxes that pass it share a point**: the test is exact.

## Implementation notes

A box test finds candidates; the real shapes inside the boxes are checked after.

## Tags

BIM, clash detection, bounding box, building information modelling
-/

namespace Englib

namespace Clash

variable {K : Type} [LinearOrder K]

/-- A box aligned with the axes. -/
structure Box (K : Type) where
  /-- Lowest corner. -/
  lo : Fin 3 → K
  /-- Highest corner. -/
  hi : Fin 3 → K

/-- The box test. -/
def Overlap (a b : Box K) : Prop := ∀ i, a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i

instance (a b : Box K) : Decidable (Overlap a b) := by unfold Overlap; infer_instance

/-- A point in a box. -/
def Mem (p : Fin 3 → K) (a : Box K) : Prop := ∀ i, a.lo i ≤ p i ∧ p i ≤ a.hi i

/-- **Boxes that fail the test share no point.** -/
theorem not_overlap {a b : Box K} (h : ¬ Overlap a b) : ¬ ∃ p, Mem p a ∧ Mem p b := by
  rintro ⟨p, ha, hb⟩
  exact h fun i => ⟨(ha i).1.trans (hb i).2, (hb i).1.trans (ha i).2⟩

/-- **Boxes that pass the test share a point.** -/
theorem overlap_common {a b : Box K} (ha : ∀ i, a.lo i ≤ a.hi i) (hb : ∀ i, b.lo i ≤ b.hi i)
    (h : Overlap a b) : ∃ p, Mem p a ∧ Mem p b :=
  ⟨fun i => max (a.lo i) (b.lo i),
    fun i => ⟨le_max_left _ _, max_le (ha i) (h i).2⟩,
    fun i => ⟨le_max_right _ _, max_le (h i).1 (hb i)⟩⟩

end Clash

end Englib
