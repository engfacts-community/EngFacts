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
# Crystal size from an X-ray peak (Scherrer)

Small crystals broaden X-ray diffraction peaks. The size is `τ = k λ / (β cos θ)`, with the peak
width `β` (radians) and the shape factor `k` (about 0.9).

## Main definitions

* `Scherrer.size`, with `cθ` standing for `cos θ`.

## Main statements

* `Scherrer.size_anti`: **a broader peak means smaller crystals**.
* `Scherrer.size_half`: twice the width, half the size.

## Implementation notes

Instrument broadening must be removed from `β` first; strain also broadens peaks.

## Tags

Scherrer equation, crystallite size, X-ray diffraction, nanometrology
-/

namespace Englib

namespace Scherrer

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Crystal size (m): shape factor `k`, wavelength `w` (m), width `β` (rad), `cθ = cos θ`. -/
def size (k w β cθ : K) : K := k * w / (β * cθ)

/-- **A broader peak means smaller crystals.** -/
theorem size_anti {k w β β' cθ : K} (hkw : 0 ≤ k * w) (hβ : 0 < β) (hc : 0 < cθ) (h : β ≤ β') :
    size k w β' cθ ≤ size k w β cθ :=
  div_le_div_of_nonneg_left hkw (mul_pos hβ hc) (mul_le_mul_of_nonneg_right h hc.le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the width, half the size. -/
theorem size_half (k w β cθ : K) : size k w (2 * β) cθ = size k w β cθ / 2 := by
  unfold size
  rw [div_div, mul_comm (β * cθ) 2, mul_assoc]

end Scherrer

end Englib
