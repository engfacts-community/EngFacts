/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Size effects at the nanoscale: confinement and surface-to-volume ratio

Two size effects that make nanostructures behave differently from bulk
material:

* **Quantum confinement.** A particle of mass `m` confined to a box of
  width `L` (the textbook model of an electron in a quantum well or dot) has
  energy levels `Eₙ = n² h² / (8 m L²)`. The levels, and the gap between
  them, grow as `1/L²` when the structure shrinks: the size of a quantum dot
  tunes its colour.
* **Surface-to-volume ratio.** A sphere of radius `r` has `S / V = 3 / r`:
  halving the particle doubles the share of its surface, which drives
  catalytic activity and surface-dominated properties.

## Main definitions

* `Nano.boxEnergy h m L n`: level `n` of the particle in a box.
* `Nano.sphereSurfaceToVolume r`.

## Main statements

* `Nano.boxEnergy_scale`: `E(cL) = E(L) / c²`.
* `Nano.boxEnergy_lt`: smaller boxes have higher levels.
* `Nano.boxGap`: `E₂ − E₁ = 3 h² / (8 m L²)`.
* `Nano.sphereSurfaceToVolume_eq`: `S / V = 3 / r`.

## Implementation notes

Infinite square well in one dimension; effective masses, finite barriers,
Coulomb terms (Brus equation) and three-dimensional shapes are not covered.

## References

* [L. E. Brus, *Electron–electron and electron-hole interactions in small
  semiconductor crystallites*][brus1984]

## Tags

nanotechnology, quantum confinement, particle in a box, surface-to-volume ratio
-/

namespace EngFacts

namespace Nano

/-- Level `n` of a particle of mass `m` in a one-dimensional box of width `L`
(`h`: Planck's constant): `n² h² / (8 m L²)`. -/
noncomputable def boxEnergy (h m L : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * h ^ 2 / (8 * m * L ^ 2)

/-- Levels scale as `1/L²`: `E(cL) = E(L) / c²`. -/
theorem boxEnergy_scale (h m L c : ℝ) (n : ℕ) (hm : m ≠ 0) (hL : L ≠ 0) (hc : c ≠ 0) :
    boxEnergy h m (c * L) n = boxEnergy h m L n / c ^ 2 := by
  unfold boxEnergy
  field_simp

/-- **Confinement**: in a smaller box every level `n ≥ 1` is higher. -/
theorem boxEnergy_lt {h m L L' : ℝ} {n : ℕ} (hh : h ≠ 0) (hm : 0 < m) (hL : 0 < L) (hLL' : L < L')
    (hn : 1 ≤ n) : boxEnergy h m L' n < boxEnergy h m L n := by
  unfold boxEnergy
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 * h ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  apply div_lt_div_of_pos_left hn' (by positivity)
  have : L ^ 2 < L' ^ 2 := by nlinarith
  nlinarith

/-- Gap between the first two levels, `3 h² / (8 m L²)`. -/
theorem boxGap (h m L : ℝ) :
    boxEnergy h m L 2 - boxEnergy h m L 1 = 3 * h ^ 2 / (8 * m * L ^ 2) := by
  unfold boxEnergy
  push_cast
  ring

/-- Surface-to-volume ratio of a sphere of radius `r`. -/
noncomputable def sphereSurfaceToVolume (r : ℝ) : ℝ :=
  (4 * Real.pi * r ^ 2) / (4 / 3 * Real.pi * r ^ 3)

/-- A sphere of radius `r > 0` has `S / V = 3 / r`. -/
theorem sphereSurfaceToVolume_eq {r : ℝ} (hr : r ≠ 0) : sphereSurfaceToVolume r = 3 / r := by
  unfold sphereSurfaceToVolume
  have := Real.pi_pos.ne'
  field_simp

end Nano

end EngFacts
