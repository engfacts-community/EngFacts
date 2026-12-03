/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bending of straight beams

## Main definitions

* `Beam.IsBeam`: deflection, slope, bending moment and shear force of an elastic beam.
* `Beam.SimpleHalf`: half of a beam on two supports, with a load at mid span.
* `Beam.Cantilever`: a beam held at one end, with a load at the other.

## Main statements

* `Beam.IsBeam.eq_of_uniform`: the state follows from the four values at the start.
* `Beam.SimpleHalf.moment_le`, `deflection_le`: `w L² / 8 + P L / 4` and
  `5 w L⁴ / (384 EI) + P L³ / (48 EI)`, **proved as upper bounds**.
* `Beam.Cantilever.moment_le`, `deflection_le`: `w L² / 2 + P L` and
  `w L⁴ / (8 EI) + P L³ / (3 EI)`.
* `Beam.exists_simpleHalf`, `exists_cantilever`: such states exist.

## Implementation notes

Euler-Bernoulli theory: small slopes, elastic material, constant `EI`, no shear deformation.
Loads and deflections are positive downwards; the moment is positive when it
stretches the bottom. The beam on two supports is symmetric, so half of it is studied: the
slope vanishes at mid span, where the shear force is half of the load there.
Equations are written on the whole line, for convenience; only the span is used.

## Tags

beam, bending, deflection, bending moment, Euler-Bernoulli
-/

namespace Englib

namespace Beam

/-- An elastic beam with stiffness `EI` under the load `w` per unit length: deflection `v`,
slope `s`, bending moment `M`, shear force `V`. -/
structure IsBeam (EI : ℝ) (w v s M V : ℝ → ℝ) : Prop where
  /-- The slope is the derivative of the deflection. -/
  slope : ∀ x, HasDerivAt v (s x) x
  /-- The curvature is proportional to the moment. -/
  curvature : ∀ x, HasDerivAt s (-(M x) / EI) x
  /-- Balance of moments of a slice. -/
  moment : ∀ x, HasDerivAt M (V x) x
  /-- Balance of forces of a slice. -/
  shear : ∀ x, HasDerivAt V (-(w x)) x

/-- Derivative of a polynomial of degree four. -/
theorem hasDerivAt_quartic (a b c d e x : ℝ) :
    HasDerivAt (fun x : ℝ => a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4)
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
  have h := ((((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    ((hasDerivAt_pow 2 x).const_mul c)).add ((hasDerivAt_pow 3 x).const_mul d)).add
    ((hasDerivAt_pow 4 x).const_mul e)
  exact h.congr_deriv (by push_cast; ring)

/-- A function with such a derivative is that polynomial. -/
theorem eq_quartic {f : ℝ → ℝ} {b c d e : ℝ}
    (h : ∀ x, HasDerivAt f (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x) (x : ℝ) :
    f x = f 0 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 := by
  have hg : ∀ y, HasDerivAt
      (fun y => f y - (f 0 + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4)) 0 y := fun y =>
    ((h y).sub (hasDerivAt_quartic (f 0) b c d e y)).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  linarith

namespace IsBeam

variable {EI w : ℝ} {v s M V : ℝ → ℝ}

/-- **Under a uniform load, the values at the start give the whole state.** -/
theorem eq_of_uniform (h : IsBeam EI (fun _ => w) v s M V) (x : ℝ) :
    V x = V 0 - w * x ∧ M x = M 0 + V 0 * x - w * x ^ 2 / 2 ∧
    s x = s 0 - (M 0 * x + V 0 * x ^ 2 / 2 - w * x ^ 3 / 6) / EI ∧
    v x = v 0 + s 0 * x - (M 0 * x ^ 2 / 2 + V 0 * x ^ 3 / 6 - w * x ^ 4 / 24) / EI := by
  have hV : ∀ x, V x = V 0 - w * x := fun x => by
    rw [eq_quartic (b := -w) (c := 0) (d := 0) (e := 0)
      (fun y => (h.shear y).congr_deriv (by ring)) x]
    ring
  have hM : ∀ x, M x = M 0 + V 0 * x - w * x ^ 2 / 2 := fun x => by
    rw [eq_quartic (b := V 0) (c := -w / 2) (d := 0) (e := 0)
      (fun y => (h.moment y).congr_deriv (by rw [hV y]; ring)) x]
    ring
  have hs : ∀ x, s x = s 0 - (M 0 * x + V 0 * x ^ 2 / 2 - w * x ^ 3 / 6) / EI := fun x => by
    rw [eq_quartic (b := -(M 0) / EI) (c := -(V 0) / (2 * EI)) (d := w / (6 * EI)) (e := 0)
      (fun y => (h.curvature y).congr_deriv (by rw [hM y]; ring)) x]
    ring
  refine ⟨hV x, hM x, hs x, ?_⟩
  rw [eq_quartic (b := s 0) (c := -(M 0) / (2 * EI)) (d := -(V 0) / (6 * EI))
    (e := w / (24 * EI)) (fun y => (h.slope y).congr_deriv (by rw [hs y]; ring)) x]
  ring

end IsBeam

/-- For any values at the start there is a beam state. -/
theorem exists_isBeam (EI w v₀ s₀ M₀ V₀ : ℝ) : ∃ v s M V : ℝ → ℝ,
    IsBeam EI (fun _ => w) v s M V ∧ v 0 = v₀ ∧ s 0 = s₀ ∧ M 0 = M₀ ∧ V 0 = V₀ := by
  refine ⟨fun x => v₀ + s₀ * x + (-M₀ / (2 * EI)) * x ^ 2 + (-V₀ / (6 * EI)) * x ^ 3 +
      w / (24 * EI) * x ^ 4,
    fun x => s₀ + -M₀ / EI * x + (-V₀ / (2 * EI)) * x ^ 2 + w / (6 * EI) * x ^ 3 + 0 * x ^ 4,
    fun x => M₀ + V₀ * x + (-w / 2) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4,
    fun x => V₀ + -w * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x => (hasDerivAt_quartic _ _ _ _ _ x).congr_deriv (by ring)
  · exact fun x => (hasDerivAt_quartic _ _ _ _ _ x).congr_deriv (by ring)
  · exact fun x => (hasDerivAt_quartic _ _ _ _ _ x).congr_deriv (by ring)
  · exact fun x => (hasDerivAt_quartic _ _ _ _ _ x).congr_deriv (by ring)
  · simp

/-- Left half of a beam of span `L` on two supports, under the uniform load `w` and the load
`P` at mid span. -/
structure SimpleHalf (EI L w P : ℝ) (v s M V : ℝ → ℝ) : Prop where
  /-- It is an elastic beam. -/
  beam : IsBeam EI (fun _ => w) v s M V
  /-- No deflection at the support. -/
  v_zero : v 0 = 0
  /-- The support lets the beam turn. -/
  moment_zero : M 0 = 0
  /-- Symmetry. -/
  slope_mid : s (L / 2) = 0
  /-- Half of the load at mid span. -/
  shear_mid : V (L / 2) = P / 2

/-- A beam of length `L` held at `0`, under the uniform load `w` and the load `P` at `L`. -/
structure Cantilever (EI L w P : ℝ) (v s M V : ℝ → ℝ) : Prop where
  /-- It is an elastic beam. -/
  beam : IsBeam EI (fun _ => w) v s M V
  /-- No deflection at the held end. -/
  v_zero : v 0 = 0
  /-- No rotation at the held end. -/
  slope_zero : s 0 = 0
  /-- No moment at the free end. -/
  moment_end : M L = 0
  /-- The load at the free end. -/
  shear_end : V L = P

section

variable {EI L w P : ℝ} {v s M V : ℝ → ℝ}

/-- Bending moment and deflection of the half beam. -/
theorem SimpleHalf.eq (h : SimpleHalf EI L w P v s M V) (x : ℝ) :
    M x = w * x * (L - x) / 2 + P * x / 2 ∧
    v x = (w * x * (L ^ 3 - 2 * L * x ^ 2 + x ^ 3) / 24 +
      P * x * (3 * L ^ 2 - 4 * x ^ 2) / 48) / EI := by
  have hV : V 0 = P / 2 + w * (L / 2) := by
    have := (h.beam.eq_of_uniform (L / 2)).1
    rw [h.shear_mid] at this
    linarith
  have hs : s 0 = (V 0 * (L / 2) ^ 2 / 2 - w * (L / 2) ^ 3 / 6) / EI := by
    have := (h.beam.eq_of_uniform (L / 2)).2.2.1
    rw [h.slope_mid, h.moment_zero] at this
    linear_combination -this
  obtain ⟨-, hM, -, hv⟩ := h.beam.eq_of_uniform x
  constructor
  · rw [hM, h.moment_zero, hV]; ring
  · rw [hv, hs, h.moment_zero, h.v_zero, hV]; ring

/-- The moment is at most `w L² / 8 + P L / 4`, and never negative. -/
theorem SimpleHalf.moment_le (h : SimpleHalf EI L w P v s M V) (hw : 0 ≤ w) (hP : 0 ≤ P)
    {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ L / 2) :
    0 ≤ M x ∧ M x ≤ w * L ^ 2 / 8 + P * L / 4 := by
  rw [(h.eq x).1]
  have hL : 0 ≤ L - x := by linarith
  have h1 : 0 ≤ w * x * (L - x) := mul_nonneg (mul_nonneg hw h0) hL
  have h2 : 0 ≤ P * x := mul_nonneg hP h0
  have h3 : 0 ≤ w * (L / 2 - x) ^ 2 := by positivity
  have h4 : 0 ≤ P * (L / 2 - x) := mul_nonneg hP (by linarith)
  constructor
  · linarith
  · nlinarith

/-- The deflection is at most `5 w L⁴ / (384 EI) + P L³ / (48 EI)`. -/
theorem SimpleHalf.deflection_le (h : SimpleHalf EI L w P v s M V) (hE : 0 < EI) (hw : 0 ≤ w)
    (hP : 0 ≤ P) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ L / 2) :
    v x ≤ (5 * w * L ^ 4 / 384 + P * L ^ 3 / 48) / EI := by
  rw [(h.eq x).2]
  refine div_le_div_of_nonneg_right ?_ hE.le
  have hL : 0 ≤ L := by linarith
  have h1 : 0 ≤ w * ((L / 2 - x) ^ 2 * (3 / 2 * L ^ 2 - (L / 2 - x) ^ 2)) := by
    refine mul_nonneg hw (mul_nonneg (sq_nonneg _) ?_)
    nlinarith
  have h2 : 0 ≤ P * ((L - 2 * x) ^ 2 * (L + x)) :=
    mul_nonneg hP (mul_nonneg (sq_nonneg _) (by linarith))
  have e1 : 5 * w * L ^ 4 / 384 - w * x * (L ^ 3 - 2 * L * x ^ 2 + x ^ 3) / 24 =
      w * ((L / 2 - x) ^ 2 * (3 / 2 * L ^ 2 - (L / 2 - x) ^ 2)) / 24 := by ring
  have e2 : P * L ^ 3 / 48 - P * x * (3 * L ^ 2 - 4 * x ^ 2) / 48 =
      P * ((L - 2 * x) ^ 2 * (L + x)) / 48 := by ring
  linarith

/-- Bending moment and deflection of the cantilever. -/
theorem Cantilever.eq (h : Cantilever EI L w P v s M V) (x : ℝ) :
    M x = -(w * (L - x) ^ 2 / 2 + P * (L - x)) ∧
    v x = (w * (6 * L ^ 2 * x ^ 2 - 4 * L * x ^ 3 + x ^ 4) / 24 +
      P * (3 * L * x ^ 2 - x ^ 3) / 6) / EI := by
  obtain ⟨hV, hM, -, -⟩ := h.beam.eq_of_uniform L
  rw [h.shear_end] at hV
  rw [h.moment_end] at hM
  have hV0 : V 0 = P + w * L := by linarith
  have hM0 : M 0 = -(P * L + w * L ^ 2 / 2) := by
    rw [hV0] at hM
    linear_combination -hM
  obtain ⟨-, hM, -, hv⟩ := h.beam.eq_of_uniform x
  constructor
  · rw [hM, hM0, hV0]; ring
  · rw [hv, hM0, hV0, h.slope_zero, h.v_zero]; ring

/-- The moment is at most `w L² / 2 + P L` in size. -/
theorem Cantilever.moment_le (h : Cantilever EI L w P v s M V) (hw : 0 ≤ w) (hP : 0 ≤ P)
    {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ L) : |M x| ≤ w * L ^ 2 / 2 + P * L := by
  have hL : 0 ≤ L - x := by linarith
  have h1 : 0 ≤ w * (L - x) ^ 2 := by positivity
  have h2 : 0 ≤ P * (L - x) := mul_nonneg hP hL
  have h3 : 0 ≤ w * (x * (2 * L - x)) := mul_nonneg hw (mul_nonneg h0 (by linarith))
  have h4 : 0 ≤ P * x := mul_nonneg hP h0
  rw [(h.eq x).1, abs_neg, abs_of_nonneg (by linarith)]
  nlinarith

/-- The deflection is at most `w L⁴ / (8 EI) + P L³ / (3 EI)`. -/
theorem Cantilever.deflection_le (h : Cantilever EI L w P v s M V) (hE : 0 < EI) (hw : 0 ≤ w)
    (hP : 0 ≤ P) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ L) :
    v x ≤ (w * L ^ 4 / 8 + P * L ^ 3 / 3) / EI := by
  rw [(h.eq x).2]
  refine div_le_div_of_nonneg_right ?_ hE.le
  have hd : 0 ≤ L - x := by linarith
  have hL : 0 ≤ L := by linarith
  have h1 : 0 ≤ w * ((L - x) * (3 * L ^ 3 + 3 * L * x * (L - x) + x ^ 3)) := by positivity
  have h2 : 0 ≤ P * ((L - x) * (2 * L ^ 2 + L * x + x * (L - x))) := by positivity
  have e1 : w * L ^ 4 / 8 - w * (6 * L ^ 2 * x ^ 2 - 4 * L * x ^ 3 + x ^ 4) / 24 =
      w * ((L - x) * (3 * L ^ 3 + 3 * L * x * (L - x) + x ^ 3)) / 24 := by ring
  have e2 : P * L ^ 3 / 3 - P * (3 * L * x ^ 2 - x ^ 3) / 6 =
      P * ((L - x) * (2 * L ^ 2 + L * x + x * (L - x))) / 6 := by ring
  linarith

end

/-- Such half beams exist: the bounds are not empty statements. -/
theorem exists_simpleHalf (EI L w P : ℝ) : ∃ v s M V, SimpleHalf EI L w P v s M V := by
  obtain ⟨v, s, M, V, h, hv, hs, hM, hV⟩ := exists_isBeam EI w 0
    (((P / 2 + w * (L / 2)) * (L / 2) ^ 2 / 2 - w * (L / 2) ^ 3 / 6) / EI) 0 (P / 2 + w * (L / 2))
  obtain ⟨e1, -, e3, -⟩ := h.eq_of_uniform (L / 2)
  refine ⟨v, s, M, V, h, hv, hM, ?_, ?_⟩
  · rw [e3, hs, hM, hV]; ring
  · rw [e1, hV]; ring

/-- Such cantilevers exist. -/
theorem exists_cantilever (EI L w P : ℝ) : ∃ v s M V, Cantilever EI L w P v s M V := by
  obtain ⟨v, s, M, V, h, hv, hs, hM, hV⟩ :=
    exists_isBeam EI w 0 0 (-(P * L + w * L ^ 2 / 2)) (P + w * L)
  obtain ⟨e1, e2, -, -⟩ := h.eq_of_uniform L
  refine ⟨v, s, M, V, h, hv, hs, ?_, ?_⟩
  · rw [e2, hM, hV]; ring
  · rw [e1, hV]; ring

end Beam

end Englib
