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
# Reflection on a line

A load `Z` at the end of a line of impedance `Z₀` sends back part of the wave.

## Main definitions

* `Matching.reflection`: reflection coefficient `(Z - Z₀) / (Z + Z₀)`.
* `Matching.vswr`: standing-wave ratio `(1 + |Γ|) / (1 - |Γ|)`.

## Main statements

* `Matching.abs_reflection_le`: **a passive load never reflects more than it receives**.
* `Matching.reflection_eq_zero_iff`: no reflection exactly when `Z = Z₀`.
* `Matching.one_sub_sq`: power accepted `1 - Γ² = 4 Z Z₀ / (Z + Z₀)²`.
* `Matching.vswr_eq`: for `Z ≥ Z₀`, the ratio is `Z / Z₀`.

## Implementation notes

Resistive load and lossless line; reactances (complex impedances) are not included.

## Tags

reflection coefficient, VSWR, impedance matching, radio frequency
-/

namespace Englib

namespace Matching

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Reflection coefficient of a resistive load `Z` on a line of impedance `Z₀` (Ω). -/
def reflection (Z Z₀ : K) : K := (Z - Z₀) / (Z + Z₀)

/-- Voltage standing-wave ratio. -/
def vswr (Z Z₀ : K) : K := (1 + |reflection Z Z₀|) / (1 - |reflection Z Z₀|)

/-- **A passive load never reflects more than it receives.** -/
theorem abs_reflection_le {Z Z₀ : K} (hZ : 0 ≤ Z) (h0 : 0 < Z₀) : |reflection Z Z₀| ≤ 1 := by
  unfold reflection
  rw [abs_div, abs_of_pos (by linarith : 0 < Z + Z₀), div_le_one (by linarith), abs_le]
  constructor <;> linarith

omit [IsStrictOrderedRing K] in
/-- **No reflection exactly when the load matches the line.** -/
theorem reflection_eq_zero_iff {Z Z₀ : K} (h : 0 < Z + Z₀) : reflection Z Z₀ = 0 ↔ Z = Z₀ := by
  unfold reflection
  rw [div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h' => h'.resolve_right h.ne', Or.inl⟩

/-- Share of the power accepted by the load. -/
theorem one_sub_sq {Z Z₀ : K} (h : Z + Z₀ ≠ 0) :
    1 - reflection Z Z₀ ^ 2 = 4 * Z * Z₀ / (Z + Z₀) ^ 2 := by
  unfold reflection
  rw [div_pow, one_sub_div (pow_ne_zero 2 h)]
  congr 1
  ring

/-- For a load at least as large as the line, the standing-wave ratio is `Z / Z₀`. -/
theorem vswr_eq {Z Z₀ : K} (h0 : 0 < Z₀) (h : Z₀ ≤ Z) : vswr Z Z₀ = Z / Z₀ := by
  have hs : 0 < Z + Z₀ := by linarith
  have hr : 0 ≤ reflection Z Z₀ := div_nonneg (by linarith) hs.le
  unfold vswr
  rw [abs_of_nonneg hr]
  have e1 : 1 + reflection Z Z₀ = 2 * Z / (Z + Z₀) := by
    unfold reflection
    field_simp
    ring
  have e2 : 1 - reflection Z Z₀ = 2 * Z₀ / (Z + Z₀) := by
    unfold reflection
    field_simp
    ring
  rw [e1, e2]
  field_simp

end Matching

end Englib
