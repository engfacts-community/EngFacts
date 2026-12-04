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
# Microbial growth (Monod)

Microbes grow at the rate `μmax S / (Ks + S)` on a substrate of concentration `S`; they make the
biomass `Y` per mass of substrate used.

## Main definitions

* `Monod.rate`, `Monod.biomass`.

## Main statements

* `Monod.rate_le`: **the rate never exceeds `μmax`**.
* `Monod.rate_half`: half of it at `S = Ks`.
* `Monod.biomass_add`: the biomass made in two steps adds up.

## Implementation notes

One limiting substrate; no inhibition.

## Tags

industrial microbiology, Monod, growth rate, yield
-/

namespace Englib

namespace Monod

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Specific growth rate (1/h). -/
def rate (μmax Ks S : K) : K := μmax * S / (Ks + S)

/-- Biomass made when the substrate falls from `S₀` to `S`. -/
def biomass (Y S₀ S : K) : K := Y * (S₀ - S)

/-- **The rate never exceeds `μmax`.** -/
theorem rate_le {μmax Ks S : K} (hμ : 0 ≤ μmax) (hK : 0 < Ks) (hS : 0 ≤ S) :
    rate μmax Ks S ≤ μmax := by
  unfold rate
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Half of it at `S = Ks`. -/
theorem rate_half (μmax : K) {Ks : K} (hK : 0 < Ks) : rate μmax Ks Ks = μmax / 2 := by
  unfold rate
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The biomass made in two steps adds up. -/
theorem biomass_add (Y S₀ S₁ S₂ : K) : biomass Y S₀ S₁ + biomass Y S₁ S₂ = biomass Y S₀ S₂ := by
  unfold biomass
  ring

end Monod

end Englib
