/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Matrix.Block
import EngFacts.Core.Dynamics.Lyapunov.Continuous
import EngFacts.Mechanical.Vibration.Linear

/-!
# Decay of free vibrations

With damping, free vibrations die out. This module certifies **how fast**:
writing `M ẍ + C ẋ + K x = 0` as the first-order system `ż = A z` with
`z = (x, ẋ)` and

`A = [[0, I], [−M⁻¹ K, −M⁻¹ C]]`,

a continuous-time Lyapunov certificate for `A` (`CTLyapunovCert`, decay rate
`α`) proves that every displacement and velocity of every free vibration
obeys `x i (t)² ≤ e^{−2αt} V(z(0)) / ε`: the response decays at least like
`e^{−α t}`. For example, the amplitude falls below 1 % of its bound after
`t = ln(100) / α`.

`M⁻¹` is part of the data and is checked by `M⁻¹ M = I`.

## Main definitions

* `LinearVibration.firstOrder Minv S`: the matrix `A` above.
* `LinearVibration.state x v t = (x t, v t)`.

## Main statements

* `LinearVibration.IsSolution.hasDerivAt_state`: a mechanical solution gives
  a solution of `ż = A z`.
* `LinearVibration.decay_sq_le`, `LinearVibration.decay_vel_sq_le`,
  `LinearVibration.decay_tendsto_zero`: exponential decay of displacements
  and velocities, and convergence to rest, for every free vibration.
* `LinearVibration.firstOrder_map`: the first-order matrix commutes with
  casting `ℚ → ℝ`, so certificates checked over `ℚ` apply.

## Implementation notes

The bound concerns the linear model with the given matrices. The certified
rate `α` is a lower bound on the true decay rate (it depends on the chosen
`P`); producers using the default recipe obtain a conservative `α`.

## Tags

vibration, damping, decay rate, transient, Lyapunov
-/

open Matrix

namespace EngFacts

namespace LinearVibration

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- First-order matrix `[[0, I], [−M⁻¹ K, −M⁻¹ C]]` of `M ẍ + C ẋ + K x = 0`. -/
def firstOrder {K : Type} [CommRing K] (Minv : Matrix σ σ K) (S : LinearVibration σ K) :
    Matrix (σ ⊕ σ) (σ ⊕ σ) K :=
  fromBlocks 0 1 (-(Minv * S.K)) (-(Minv * S.C))

/-- The first-order state `(x, v)`. -/
def state (x v : ℝ → σ → ℝ) (t : ℝ) : σ ⊕ σ → ℝ := Sum.elim (x t) (v t)

omit [Fintype σ] [DecidableEq σ] in
/-- The derivative of `(x, v)` is `(ẋ, v̇)`, componentwise. -/
theorem hasDerivAt_state {x v : ℝ → σ → ℝ} {x' a : σ → ℝ} {t : ℝ} (hx : HasDerivAt x x' t)
    (hv : HasDerivAt v a t) : HasDerivAt (state x v) (Sum.elim x' a) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  cases i with
  | inl i => simpa [state] using hasDerivAt_pi.1 hx i
  | inr i => simpa [state] using hasDerivAt_pi.1 hv i

/-- **A mechanical solution solves the first-order system** `ż = A z`
(given `M⁻¹ M = I`). -/
theorem IsSolution.hasDerivAt_state {S : LinearVibration σ ℝ} {Minv : Matrix σ σ ℝ}
    (hM : Minv * S.M = 1) {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) (t : ℝ) :
    HasDerivAt (state x v) (firstOrder Minv S *ᵥ state x v t) t := by
  obtain ⟨hx, a, hv, ha⟩ := h t
  have hz := LinearVibration.hasDerivAt_state hx hv
  convert hz using 1
  have ha' : a = Minv *ᵥ (-(S.C *ᵥ v t) - S.K *ᵥ x t) := by
    rw [← ha, mulVec_mulVec, hM, one_mulVec]
  simp only [firstOrder, state, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add, ha',
    neg_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_neg, Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  abel

/-- The first-order matrix commutes with casting `ℚ → ℝ`. -/
theorem firstOrder_map (Minv : Matrix σ σ ℚ) (S : LinearVibration σ ℚ) :
    (firstOrder Minv S).map (Rat.cast : ℚ → ℝ) =
      firstOrder (Minv.map Rat.cast) ⟨S.M.map Rat.cast, S.C.map Rat.cast, S.K.map Rat.cast⟩ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [firstOrder, Matrix.mul_apply, Matrix.one_apply, apply_ite]

variable {S : LinearVibration σ ℝ} {Minv : Matrix σ σ ℝ}
  {c : StateSpace.CTLyapunovCert (σ ⊕ σ) ℝ}

/-- **Decay of displacements**: `x i (t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`. -/
theorem decay_sq_le (hM : Minv * S.M = 1) (hc : c.Valid (firstOrder Minv S))
    {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) {t : ℝ} (ht : 0 ≤ t) (i : σ) :
    x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (state x v 0) / c.eps :=
  hc.sq_le (h.hasDerivAt_state hM) ht (Sum.inl i)

/-- **Decay of velocities**: `v i (t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`. -/
theorem decay_vel_sq_le (hM : Minv * S.M = 1) (hc : c.Valid (firstOrder Minv S))
    {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) {t : ℝ} (ht : 0 ≤ t) (i : σ) :
    v t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (state x v 0) / c.eps :=
  hc.sq_le (h.hasDerivAt_state hM) ht (Sum.inr i)

/-- **The structure comes to rest**: every displacement tends to `0`. -/
theorem decay_tendsto_zero (hM : Minv * S.M = 1) (hc : c.Valid (firstOrder Minv S))
    {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) (i : σ) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  hc.tendsto_zero (h.hasDerivAt_state hM) (Sum.inl i)

end LinearVibration

end EngFacts
