/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lighting design (lumen method)

A room of area `A` needs the mean illuminance `E` (lux, from the rule for the task). Each luminaire
gives `Φ` lumens; the utilisation factor `U` and the maintenance factor `M` (from the maker's
tables) say how much reaches the work plane.

## Main definitions

* `Lighting.illuminance`: `N Φ U M / A`.
* `Lighting.count`: `⌈E A / (Φ U M)⌉`.

## Main statements

* `Lighting.count_ok`: **`count` luminaires give at least `E`**.
* `Lighting.count_least`: no fewer luminaires do.

## Implementation notes

Mean illuminance only; uniformity and glare need a full calculation.

## Tags

building technology, lighting, lumen method, illuminance
-/

namespace Englib

namespace Lighting



/-- Mean illuminance (lux) of `N` luminaires. -/
def illuminance (N : ℕ) (Φ U M A : ℚ) : ℚ := N * Φ * U * M / A

/-- Number of luminaires. -/
def count (E A Φ U M : ℚ) : ℕ := ⌈E * A / (Φ * U * M)⌉₊

/-- **`count` luminaires give at least `E`.** -/
theorem count_ok {E A Φ U M : ℚ} (hA : 0 < A) (hF : 0 < Φ * U * M) :
    E ≤ illuminance (count E A Φ U M) Φ U M A := by
  unfold illuminance count
  have := Nat.le_ceil (E * A / (Φ * U * M))
  rw [div_le_iff₀ hF] at this
  rw [le_div_iff₀ hA]
  linarith

/-- No fewer luminaires do. -/
theorem count_least {E A Φ U M : ℚ} (hA : 0 < A) (hF : 0 < Φ * U * M) {N : ℕ}
    (h : E ≤ illuminance N Φ U M A) : count E A Φ U M ≤ N := by
  unfold illuminance at h
  unfold count
  rw [Nat.ceil_le, div_le_iff₀ hF]
  rw [le_div_iff₀ hA] at h
  linarith

end Lighting

end Englib
