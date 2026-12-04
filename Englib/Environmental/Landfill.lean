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
# Life of a landfill

## Main definitions

* `Landfill.life`: years until a landfill of volume `V` is full, for `W` tonnes a year, a share `r`
  recycled and a compacted density `ρ`.

## Main statements

* `Landfill.life_mono`: **recycling more makes it last longer**.
* `Landfill.life_fill`: after `life` years, the waste fills the volume exactly.

## Implementation notes

Constant waste flow and density; cover soil and settlement are not included.

## Tags

landfill, recycling, waste management
-/

namespace Englib

namespace Landfill

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Years until full: volume `V` (m³), density `ρ` (t/m³), waste `W` (t/year), share recycled `r`.
-/
def life (V ρ W r : K) : K := V * ρ / (W * (1 - r))

/-- **Recycling more makes the landfill last longer.** -/
theorem life_mono {V ρ W r r' : K} (hV : 0 ≤ V * ρ) (hW : 0 < W) (h : r ≤ r') (h1 : r' < 1) :
    life V ρ W r ≤ life V ρ W r' :=
  div_le_div_of_nonneg_left hV (mul_pos hW (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hW.le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- After `life` years the waste left after recycling fills the volume exactly. -/
theorem life_fill {V ρ W r : K} (hρ : ρ ≠ 0) (hW : W ≠ 0) (hr : 1 - r ≠ 0) :
    life V ρ W r * (W * (1 - r)) / ρ = V := by
  unfold life
  field_simp

end Landfill

end Englib
