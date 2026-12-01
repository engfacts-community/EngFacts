/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Dynamics.Lyapunov.Discrete

/-!
# Bounded disturbances: input-to-state stability with an explicit bound

A controller as implemented does not realise `x[k+1] = A x[k]` exactly:
fixed-point rounding, quantisation of measurements and actuators, and
unmodelled inputs add a disturbance, `x[k+1] = A x[k] + w[k]`. A Lyapunov
certificate for `A` (`StateSpace.LyapunovCert`, rate `ρ`) still bounds the
state, provided the disturbance is bounded: if `V(w[k]) ≤ γ` for every `k`
and `ρ' = (1 + η) ρ < 1` for some `η > 0`, then

`V(x[k]) ≤ ρ'ᵏ V(x[0]) + β / (1 − ρ')`,   `β = (1 + 1/η) γ`,

so every state component eventually stays within
`x[k]ᵢ² ≤ ρ'ᵏ V(x[0]) / ε + β / ((1 − ρ') ε)` (an explicit ultimate bound).
For a disturbance bounded componentwise, `|w[k]ᵢ| ≤ δᵢ`, one can take
`γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`.

## Main statements

* `StateSpace.quadForm_add_le`: `V(a + b) ≤ (1 + η) V(a) + (1 + 1/η) V(b)` for a
  positive semidefinite form (a Young-type inequality).
* `StateSpace.quadForm_le_of_abs_le`: the bound `γ` for box disturbances.
* `StateSpace.LyapunovCert.Valid.disturbed_le`: the bound on `V(x[k])`.
* `StateSpace.LyapunovCert.Valid.disturbed_sq_le`: the bound on every state
  component.

## Implementation notes

The disturbance enters additively; the certificate is the unchanged
Lyapunov certificate of `A`, and `η` is a free design parameter (smaller
`η` keeps `ρ'` close to `ρ` but inflates `β`). This is the step that lets
a bound on the rounding error of a controller implementation, obtained for
example by analysing its machine code, be turned into a bound on the
behaviour of the controlled system.

## References

* [E. D. Sontag, *Input to state stability: basic concepts and results*][sontag2008iss]

## Tags

input-to-state stability, disturbance, quantisation, ultimate bound,
Lyapunov function
-/

open Matrix Finset

namespace EngFacts

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ : Type} [Fintype σ]

/-- **Young-type inequality**: for a positive semidefinite form and `η > 0`,
`V(a + b) ≤ (1 + η) V(a) + (1 + 1/η) V(b)`. -/
theorem quadForm_add_le {P : Matrix σ σ K} (hP : ∀ z, 0 ≤ quadForm P z) {η : K} (hη : 0 < η)
    (a b : σ → K) :
    quadForm P (a + b) ≤ (1 + η) * quadForm P a + (1 + 1 / η) * quadForm P b := by
  have h := hP (η • a - b)
  simp only [quadForm, mulVec_sub, mulVec_smul, mulVec_add, dotProduct_sub, sub_dotProduct,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h ⊢
  set x := a ⬝ᵥ (P *ᵥ a)
  set y := b ⬝ᵥ (P *ᵥ b)
  set u := a ⬝ᵥ (P *ᵥ b)
  set v := b ⬝ᵥ (P *ᵥ a)
  -- h : 0 ≤ η (η x − u) − (η v − y), i.e. η (u + v) ≤ η² x + y
  have key : u + v ≤ η * x + y / η := by
    rw [← mul_le_mul_iff_of_pos_left hη]
    have : η * (η * x + y / η) = η ^ 2 * x + y := by field_simp
    rw [this]
    nlinarith
  have e : (1 + η) * x + (1 + 1 / η) * y = x + y + (η * x + y / η) := by field_simp; ring
  rw [e]
  linarith

/-- **Box disturbances**: if `|wᵢ| ≤ δᵢ`, then `V(w) ≤ Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`. -/
theorem quadForm_le_of_abs_le (P : Matrix σ σ K) {w δ : σ → K} (hw : ∀ i, |w i| ≤ δ i) :
    quadForm P w ≤ ∑ i, ∑ j, |P i j| * δ i * δ j := by
  simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi := hw i
  have hj := hw j
  have h0i : 0 ≤ δ i := le_trans (abs_nonneg _) hi
  calc w i * (P i j * w j) ≤ |w i * (P i j * w j)| := le_abs_self _
    _ = |P i j| * |w i| * |w j| := by rw [abs_mul, abs_mul]; ring
    _ ≤ |P i j| * δ i * δ j := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hj (abs_nonneg _)
      exact mul_nonneg (abs_nonneg _) h0i

namespace LyapunovCert

variable [DecidableEq σ] {A : Matrix σ σ K} {c : LyapunovCert σ K}

/-- **Disturbed trajectories**: if `x (k+1) = A x k + w k`, `V(w k) ≤ γ`,
`η > 0` and `ρ' = (1 + η) ρ < 1`, then
`V(x k) ≤ ρ'ᵏ V(x 0) + (1 + 1/η) γ / (1 − ρ')`. -/
theorem Valid.disturbed_le (h : c.Valid A) {x w : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + w k) {γ η : K} (hw : ∀ k, quadForm c.P (w k) ≤ γ)
    (hη : 0 < η) (hρ' : (1 + η) * c.rho < 1) (k : ℕ) :
    quadForm c.P (x k) ≤
      ((1 + η) * c.rho) ^ k * quadForm c.P (x 0) + (1 + 1 / η) * γ / (1 - (1 + η) * c.rho) := by
  set ρ' := (1 + η) * c.rho
  set B := (1 + 1 / η) * γ / (1 - ρ')
  have hρ'0 : 0 ≤ ρ' := mul_nonneg (by linarith) h.2.1
  have hd : 0 < 1 - ρ' := by linarith
  have hfix : ρ' * B + (1 + 1 / η) * γ = B := by
    simp only [B]; field_simp; ring
  have hstep : ∀ k, quadForm c.P (x (k + 1)) ≤ ρ' * quadForm c.P (x k) + (1 + 1 / η) * γ := by
    intro k
    rw [hx k]
    have h1 := quadForm_add_le h.quadForm_nonneg hη (A *ᵥ x k) (w k)
    have h2 := h.step (x k)
    have h3 := hw k
    have hη1 : 0 ≤ 1 + η := by linarith
    have hη2 : 0 ≤ 1 + 1 / η := by positivity
    calc quadForm c.P (A *ᵥ x k + w k)
        ≤ (1 + η) * quadForm c.P (A *ᵥ x k) + (1 + 1 / η) * quadForm c.P (w k) := h1
      _ ≤ (1 + η) * (c.rho * quadForm c.P (x k)) + (1 + 1 / η) * γ :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hη1) (mul_le_mul_of_nonneg_left h3 hη2)
      _ = ρ' * quadForm c.P (x k) + (1 + 1 / η) * γ := by simp only [ρ']; ring
  have hγ : 0 ≤ γ := le_trans (h.quadForm_nonneg (w 0)) (hw 0)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) hγ) hd.le
  induction k with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ k ih =>
    calc quadForm c.P (x (k + 1)) ≤ ρ' * quadForm c.P (x k) + (1 + 1 / η) * γ := hstep k
      _ ≤ ρ' * (ρ' ^ k * quadForm c.P (x 0) + B) + (1 + 1 / η) * γ :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ'0) le_rfl
      _ = ρ' ^ (k + 1) * quadForm c.P (x 0) + B := by linear_combination hfix

/-- **Ultimate bound on every state component** of a disturbed trajectory:
`x k i² ≤ (ρ'ᵏ V(x 0) + (1 + 1/η) γ / (1 − ρ')) / ε`. -/
theorem Valid.disturbed_sq_le (h : c.Valid A) {x w : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + w k) {γ η : K} (hw : ∀ k, quadForm c.P (w k) ≤ γ)
    (hη : 0 < η) (hρ' : (1 + η) * c.rho < 1) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ (((1 + η) * c.rho) ^ k * quadForm c.P (x 0) +
      (1 + 1 / η) * γ / (1 - (1 + η) * c.rho)) / c.eps := by
  have hi : x k i ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x k j * x k j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [le_div_iff₀ h.1]
  calc x k i ^ 2 * c.eps ≤ (x k ⬝ᵥ x k) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (x k ⬝ᵥ x k) := mul_comm _ _
    _ ≤ quadForm c.P (x k) := h.lower _
    _ ≤ _ := h.disturbed_le hx hw hη hρ' k

end LyapunovCert

end StateSpace

end EngFacts
