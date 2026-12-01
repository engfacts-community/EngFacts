/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Composites: the Voigt and Reuss bounds

A composite made of phases `i` with volume fractions `φᵢ` (summing to 1) and
moduli `Eᵢ` has an effective modulus between two classical estimates:

* **Voigt** (equal strain, fibres loaded along their axis; the *rule of
  mixtures*): `E_V = Σᵢ φᵢ Eᵢ`;
* **Reuss** (equal stress, layers loaded across): `E_R = (Σᵢ φᵢ / Eᵢ)⁻¹`.

We prove the ordering `min Eᵢ ≤ E_R ≤ E_V ≤ max Eᵢ`, the weighted
harmonic–arithmetic mean inequality. Hill showed that the true effective
modulus of any arrangement lies between `E_R` and `E_V`; that statement
needs elasticity theory and is not formalised here.

## Main definitions

* `voigt φ E`, `reuss φ E`.

## Main statements

* `reuss_le_voigt`: `E_R ≤ E_V`.
* `le_reuss`, `voigt_le`: bounds by the smallest and largest phase modulus.

## Implementation notes

The same formulas apply to any property that mixes like a modulus in
parallel and in series (thermal and electrical conductivity, density for
Voigt). Fractions are assumed positive (phases that are present).

## References

* [R. Hill, *The elastic behaviour of a crystalline aggregate*][hill1952]

## Tags

composite, rule of mixtures, Voigt bound, Reuss bound, effective modulus
-/

open Finset

namespace EngFacts

namespace Composite

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι : Type} [Fintype ι]

/-- Voigt (equal strain, rule of mixtures) estimate `Σ φᵢ Eᵢ`. -/
def voigt (φ E : ι → F) : F := ∑ i, φ i * E i

/-- Reuss (equal stress) estimate `(Σ φᵢ / Eᵢ)⁻¹`. -/
def reuss (φ E : ι → F) : F := (∑ i, φ i / E i)⁻¹

variable {φ E : ι → F}

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem univ_nonempty_of_sum_eq_one (hsum : ∑ i, φ i = 1) : (univ : Finset ι).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  simp [h] at hsum

/-- **Reuss ≤ Voigt** (weighted harmonic ≤ arithmetic mean). -/
theorem reuss_le_voigt (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = 1) (hE : ∀ i, 0 < E i) :
    reuss φ E ≤ voigt φ E := by
  have hne := univ_nonempty_of_sum_eq_one hsum
  have hV : 0 < voigt φ E := sum_pos (fun i _ => mul_pos (hφ i) (hE i)) hne
  have key := sq_sum_div_le_sum_sq_div univ φ (g := fun i => φ i * E i)
    (fun i _ => mul_pos (hφ i) (hE i))
  have e : ∀ i, φ i ^ 2 / (φ i * E i) = φ i / E i := fun i => by
    have := (hφ i).ne'; have := (hE i).ne'; field_simp
  simp only [e, hsum, one_pow] at key
  exact inv_le_of_inv_le₀ hV (by simpa [voigt, one_div] using key)

/-- The Reuss estimate is at least the smallest modulus. -/
theorem le_reuss {m : F} (hm : 0 < m) (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = 1)
    (hE : ∀ i, m ≤ E i) : m ≤ reuss φ E := by
  have hne := univ_nonempty_of_sum_eq_one hsum
  have hpos : 0 < ∑ i, φ i / E i :=
    sum_pos (fun i _ => div_pos (hφ i) (lt_of_lt_of_le hm (hE i))) hne
  have hle : ∑ i, φ i / E i ≤ 1 / m := by
    calc ∑ i, φ i / E i ≤ ∑ i, φ i / m :=
          sum_le_sum fun i _ => div_le_div_of_nonneg_left (hφ i).le hm (hE i)
      _ = 1 / m := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum]
  unfold reuss
  rw [le_inv_comm₀ hm hpos]
  simpa [one_div] using hle

omit [Fintype ι] in
/-- The Voigt estimate is at most the largest modulus. -/
theorem voigt_le [Fintype ι] {M : F} (hφ : ∀ i, 0 ≤ φ i) (hsum : ∑ i, φ i = 1)
    (hE : ∀ i, E i ≤ M) : voigt φ E ≤ M := by
  calc voigt φ E ≤ ∑ i, φ i * M := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE i) (hφ i)
    _ = M := by rw [← sum_mul, hsum, one_mul]

end Composite

end EngFacts
