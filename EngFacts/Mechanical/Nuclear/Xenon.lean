/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Iodine and xenon in a reactor

`I' = γ_I F − λ_I I` and `X' = γ_X F + λ_I I − (λ_X + s) X`, where `F` is the
fission rate and `s = σ φ` the burnout rate of xenon in the flux.

## Main definitions

* `Nuclear.Xenon`: yields and decay constants; equilibrium values.

## Main statements

* `Nuclear.Xenon.steady`: the equilibrium values stop both equations.
* `Nuclear.Xenon.xenon_mono`, `xenon_lt_saturation`: equilibrium xenon rises with the
  power, never beyond a saturation value.
* `Nuclear.Xenon.rises_after_shutdown_iff`: after a shutdown xenon first
  rises **exactly** when `γ_X λ_X < γ_I s`.

## Implementation notes

One point; tellurium decays at once; fission rate proportional to flux,
`F = c s`. All data are parameters.

## Tags

nuclear engineering, xenon, iodine, poisoning, shutdown
-/

namespace EngFacts

namespace Nuclear

/-- Iodine and xenon data. -/
structure Xenon where
  /-- Iodine yield per fission. -/
  γI : ℝ
  /-- Direct xenon yield per fission. -/
  γX : ℝ
  /-- Iodine decay constant. -/
  decayI : ℝ
  /-- Xenon decay constant. -/
  decayX : ℝ
  /-- Fission rate per unit burnout rate. -/
  c : ℝ
  /-- Iodine is produced. -/
  γI_pos : 0 < γI
  /-- The direct yield is not negative. -/
  γX_nonneg : 0 ≤ γX
  /-- Iodine decays. -/
  decayI_pos : 0 < decayI
  /-- Xenon decays. -/
  decayX_pos : 0 < decayX
  /-- The flux causes fissions. -/
  c_pos : 0 < c

namespace Xenon

variable (D : Xenon)

/-- Rate of change of iodine at burnout rate `s`. -/
def iodineRate (s I : ℝ) : ℝ := D.γI * (D.c * s) - D.decayI * I

/-- Rate of change of xenon at burnout rate `s`. -/
def xenonRate (s I X : ℝ) : ℝ := D.γX * (D.c * s) + D.decayI * I - (D.decayX + s) * X

/-- Equilibrium iodine. -/
noncomputable def iodine (s : ℝ) : ℝ := D.γI * (D.c * s) / D.decayI

/-- Equilibrium xenon. -/
noncomputable def xenon (s : ℝ) : ℝ := (D.γI + D.γX) * (D.c * s) / (D.decayX + s)

/-- The equilibrium stops both equations. -/
theorem steady {s : ℝ} (hs : 0 ≤ s) :
    D.iodineRate s (D.iodine s) = 0 ∧ D.xenonRate s (D.iodine s) (D.xenon s) = 0 := by
  have h1 := D.decayI_pos.ne'
  have h2 : D.decayX + s ≠ 0 := by linarith [D.decayX_pos]
  have e : D.decayI * D.iodine s = D.γI * (D.c * s) := mul_div_cancel₀ _ h1
  have e' : (D.decayX + s) * D.xenon s = (D.γI + D.γX) * (D.c * s) := mul_div_cancel₀ _ h2
  constructor
  · rw [iodineRate, e, sub_self]
  · rw [xenonRate, e, e']; ring

/-- Equilibrium xenon rises with the power. -/
theorem xenon_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : D.xenon s ≤ D.xenon t := by
  have hX := D.decayX_pos
  have hg : 0 ≤ (D.γI + D.γX) * D.c := mul_nonneg (add_nonneg D.γI_pos.le D.γX_nonneg) D.c_pos.le
  unfold xenon
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hg hX.le)]

/-- It never reaches the saturation value. -/
theorem xenon_lt_saturation {s : ℝ} (hs : 0 ≤ s) : D.xenon s < (D.γI + D.γX) * D.c := by
  have hX := D.decayX_pos
  have hg : 0 < (D.γI + D.γX) * D.c :=
    mul_pos (add_pos_of_pos_of_nonneg D.γI_pos D.γX_nonneg) D.c_pos
  unfold xenon
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hg hX]

/-- **Xenon rises after a shutdown exactly when `γ_X λ_X < γ_I s`**, `s` being the burnout
rate before it, from equilibrium. -/
theorem rises_after_shutdown_iff {s : ℝ} (hs : 0 < s) :
    0 < D.xenonRate 0 (D.iodine s) (D.xenon s) ↔ D.γX * D.decayX < D.γI * s := by
  have hX : 0 < D.decayX + s := by linarith [D.decayX_pos]
  have e : D.decayI * D.iodine s = D.γI * (D.c * s) := mul_div_cancel₀ _ D.decayI_pos.ne'
  have e2 : D.xenonRate 0 (D.iodine s) (D.xenon s) =
      D.c * s * (D.γI * s - D.γX * D.decayX) / (D.decayX + s) := by
    rw [xenonRate, e, xenon, eq_div_iff hX.ne']
    field_simp
    ring
  rw [e2, div_pos_iff_of_pos_right hX, mul_pos_iff_of_pos_left (mul_pos D.c_pos hs), sub_pos]

end Xenon

end Nuclear

end EngFacts
