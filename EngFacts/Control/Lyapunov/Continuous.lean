/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import EngFacts.Control.Lyapunov.Basic

/-!
# Exact Lyapunov certificates for continuous-time linear systems

For the unforced dynamics `ẋ = A x`, a **Lyapunov certificate** consists of
a matrix `P`, constants `ε > 0` and `α > 0`, and two `LDLᵀ` factorisations
with nonnegative diagonals:

* `P − ε I = L₁ D₁ L₁ᵀ`, so `V(x) = xᵀ P x ≥ ε ‖x‖²`;
* `−(Aᵀ P + P A) − 2α P = L₂ D₂ L₂ᵀ`, so `V̇ = xᵀ (Aᵀ P + P A) x ≤ −2α V`.

Along every solution, `e^{2αt} V(x(t))` is then non-increasing, which gives
exponential decay with rate `α` for the state.

## Main definitions

* `StateSpace.CTLyapunovCert`, `StateSpace.CTLyapunovCert.Valid` (decidable
  over `ℚ`).

## Main statements

Over any ordered field:
* `CTLyapunovCert.Valid.lower`: `ε ‖x‖² ≤ V(x)`;
* `CTLyapunovCert.Valid.deriv_le`: `xᵀ (Aᵀ P + P A) x ≤ −2α V(x)`.

Over `ℝ`, for every `x : ℝ → σ → ℝ` with `ẋ(t) = A x(t)`:
* `CTLyapunovCert.Valid.decay`: `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))` for `s ≤ t`;
* `CTLyapunovCert.Valid.sq_le`: `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`,
  an explicit transient bound;
* `CTLyapunovCert.Valid.tendsto_zero`: every state component tends to `0`;
* `CTLyapunovCert.Valid.map_rat`: a certificate checked over `ℚ` is valid
  over `ℝ`, so all of the above applies to rational data;
* `CTLyapunovCert.Valid.contLTI_sq_le`: the bound for the zero-input
  solutions of a `ContLTI` system.

## Implementation notes

Certificates are checked exactly over `ℚ` and transported to `ℝ`
(`map_rat`), where the solution lives. The decay argument uses only the
derivative of `t ↦ e^{2αt} V(x(t))` and the mean value theorem; no matrix
exponential is needed.

Scope: the model `ẋ = A x` with exact coefficients. Discretisation,
saturation, delays, the controller's implementation and model uncertainty
are outside the statement.

## References

* [A. M. Lyapunov, *The general problem of the stability of motion*][lyapunov1992]
* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

Lyapunov function, exponential stability, continuous time, LDL
factorisation, certificate
-/

open Matrix Finset Filter Topology

namespace EngFacts

namespace StateSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A continuous-time Lyapunov certificate for `ẋ = A x` (see the module
docstring). -/
structure CTLyapunovCert (σ K : Type) where
  /-- The Lyapunov matrix; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : K
  /-- Decay rate: `V̇ ≤ −2α V`. -/
  alpha : K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- Factor of `−(Aᵀ P + P A) − 2α P`. -/
  L₂ : Matrix σ σ K
  /-- Diagonal for `−(Aᵀ P + P A) − 2α P`. -/
  D₂ : σ → K

namespace CTLyapunovCert

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Validity of a continuous-time Lyapunov certificate for `A`. -/
def Valid (A : Matrix σ σ K) (c : CTLyapunovCert σ K) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧
    PSDCert (-(Aᵀ * c.P + c.P * A) - (2 * c.alpha) • c.P) c.L₂ c.D₂

instance (A : Matrix σ σ K) (c : CTLyapunovCert σ K) : Decidable (c.Valid A) :=
  by unfold Valid; infer_instance

variable {A : Matrix σ σ K} {c : CTLyapunovCert σ K}

/-- `ε ‖x‖² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid A) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- `V ≥ 0`. -/
theorem Valid.quadForm_nonneg (h : c.Valid A) (x : σ → K) : 0 ≤ quadForm c.P x := by
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact le_trans (mul_nonneg h.1.le hx) (h.lower x)

omit [DecidableEq σ] [LinearOrder K] [IsStrictOrderedRing K] in
/-- `xᵀ (Aᵀ P + P A) x = (A x)ᵀ P x + xᵀ P (A x)`: the derivative of `V`
along `ẋ = A x`. -/
theorem quadForm_lyap (A P : Matrix σ σ K) (x : σ → K) :
    quadForm (Aᵀ * P + P * A) x = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
  simp only [quadForm, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- **Lyapunov inequality**: `V̇ = xᵀ (Aᵀ P + P A) x ≤ −2α V(x)`. -/
theorem Valid.deriv_le (h : c.Valid A) (x : σ → K) :
    quadForm (Aᵀ * c.P + c.P * A) x ≤ -(2 * c.alpha) * quadForm c.P x := by
  have := h.2.2.2.nonneg x
  rw [quadForm_sub, quadForm_smul] at this
  simp only [quadForm, neg_mulVec, dotProduct_neg] at this ⊢
  linarith

end Field

/-- A certificate checked over `ℚ` is valid over `ℝ` after casting. -/
theorem Valid.map_rat {A : Matrix σ σ ℚ} {c : CTLyapunovCert σ ℚ} (h : c.Valid A) :
    CTLyapunovCert.Valid (A.map (Rat.cast : ℚ → ℝ))
      ⟨c.P.map Rat.cast, c.eps, c.alpha, c.L₁.map Rat.cast, fun i => (c.D₁ i : ℝ),
        c.L₂.map Rat.cast, fun i => (c.D₂ i : ℝ)⟩ := by
  obtain ⟨he, ha, h1, h2⟩ := h
  refine ⟨Rat.cast_pos.2 he, Rat.cast_pos.2 ha, ?_, ?_⟩
  · have := h1.map_rat (K := ℝ)
    convert this using 1
    ext i j
    simp [Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> simp
  · have := h2.map_rat (K := ℝ)
    convert this using 1
    ext i j
    simp [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]

section Real

variable {A : Matrix σ σ ℝ} {c : CTLyapunovCert σ ℝ}

omit [DecidableEq σ] in
/-- Derivative of `V(x(t)) = x(t)ᵀ P x(t)` along a differentiable `x`. -/
theorem hasDerivAt_quadForm (P : Matrix σ σ ℝ) {x : ℝ → σ → ℝ} {x' : σ → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => quadForm P (x s)) (x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x')) t := by
  have hi : ∀ i, HasDerivAt (fun s => x s i) (x' i) t := fun i => hasDerivAt_pi.1 hx i
  have hP : ∀ i, HasDerivAt (fun s => ∑ j, P i j * x s j) (∑ j, P i j * x' j) t :=
    fun i => HasDerivAt.fun_sum fun j _ => (hi j).const_mul (P i j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hi i).mul (hP i)
  simp only [quadForm, dotProduct, mulVec]
  convert hs using 1
  rw [← Finset.sum_add_distrib]

/-- Along a solution of `ẋ = A x`, `V̇ ≤ −2α V`. -/
theorem Valid.hasDerivAt_le (h : c.Valid A) {x : ℝ → σ → ℝ} (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t)
    (t : ℝ) :
    HasDerivAt (fun s => quadForm c.P (x s)) (quadForm (Aᵀ * c.P + c.P * A) (x t)) t ∧
      quadForm (Aᵀ * c.P + c.P * A) (x t) ≤ -(2 * c.alpha) * quadForm c.P (x t) := by
  refine ⟨?_, h.deriv_le _⟩
  rw [quadForm_lyap]
  exact hasDerivAt_quadForm c.P (hx t)

/-- **Exponential decay**: `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))` for `s ≤ t`. -/
theorem Valid.decay (h : c.Valid A) {x : ℝ → σ → ℝ} (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t)
    {s t : ℝ} (hst : s ≤ t) :
    quadForm c.P (x t) ≤ Real.exp (-(2 * c.alpha) * (t - s)) * quadForm c.P (x s) := by
  set V := fun r => quadForm c.P (x r)
  set g := fun r => Real.exp (2 * c.alpha * r) * V r
  have hg : ∀ r, HasDerivAt g (Real.exp (2 * c.alpha * r) * (2 * c.alpha) * V r +
      Real.exp (2 * c.alpha * r) * quadForm (Aᵀ * c.P + c.P * A) (x r)) r := fun r => by
    have he : HasDerivAt (fun r => Real.exp (2 * c.alpha * r))
        (Real.exp (2 * c.alpha * r) * (2 * c.alpha)) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 * c.alpha)).exp
    exact he.mul (h.hasDerivAt_le hx r).1
  have hanti : Antitone g := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun r => Real.exp (2 * c.alpha * r) *
      (2 * c.alpha) * V r + Real.exp (2 * c.alpha * r) * quadForm (Aᵀ * c.P + c.P * A) (x r))
      hg fun r => ?_
    have hd := mul_le_mul_of_nonneg_left (h.hasDerivAt_le hx r).2
      (Real.exp_pos (2 * c.alpha * r)).le
    simp only [V, Pi.zero_apply]
    linarith
  have hgs : Real.exp (2 * c.alpha * t) * V t ≤ Real.exp (2 * c.alpha * s) * V s := hanti hst
  have key : V t = Real.exp (-(2 * c.alpha * t)) * (Real.exp (2 * c.alpha * t) * V t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  calc V t = Real.exp (-(2 * c.alpha * t)) * (Real.exp (2 * c.alpha * t) * V t) := key
    _ ≤ Real.exp (-(2 * c.alpha * t)) * (Real.exp (2 * c.alpha * s) * V s) :=
      mul_le_mul_of_nonneg_left hgs (Real.exp_pos _).le
    _ = Real.exp (-(2 * c.alpha) * (t - s)) * V s := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Transient bound**: `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem Valid.sq_le (h : c.Valid A) {x : ℝ → σ → ℝ} (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t)
    {t : ℝ} (ht : 0 ≤ t) (i : σ) :
    x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) / c.eps := by
  have hi : x t i ^ 2 ≤ x t ⬝ᵥ x t := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x t j * x t j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hd := h.decay hx ht
  rw [sub_zero] at hd
  rw [le_div_iff₀ h.1]
  calc x t i ^ 2 * c.eps ≤ (x t ⬝ᵥ x t) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (x t ⬝ᵥ x t) := mul_comm _ _
    _ ≤ quadForm c.P (x t) := h.lower _
    _ ≤ _ := hd

/-- **Asymptotic stability**: every state component tends to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid A) {x : ℝ → σ → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (i : σ) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set C := quadForm c.P (x 0) / c.eps
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(2 * c.alpha) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [h.2.1])
    exact Real.tendsto_exp_atBot.comp this
  have hC : Tendsto (fun t : ℝ => Real.exp (-(2 * c.alpha) * t) * C) atTop (𝓝 0) := by
    simpa using hexp.mul_const C
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h.sq_le hx ht i
    simp only [C]
    linarith [this, show Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) / c.eps =
      Real.exp (-(2 * c.alpha) * t) * (quadForm c.P (x 0) / c.eps) by ring]
  have habs : Tendsto (fun t => |x t i|) atTop (𝓝 0) := by
    have := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs] using this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

/-- The transient bound for the zero-input solutions of a `ContLTI` system. -/
theorem Valid.contLTI_sq_le {ι ο : Type} [Fintype ι] {G : ContLTI σ ι ο}
    {c : CTLyapunovCert σ ℝ} (h : c.Valid G.A) {x : ℝ → σ → ℝ}
    (hx : G.IsSolution (fun _ => 0) x) {t : ℝ} (ht : 0 ≤ t) (i : σ) :
    x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * quadForm c.P (x 0) / c.eps :=
  h.sq_le (fun t => by simpa using hx t) ht i

end Real

end CTLyapunovCert

end StateSpace

end EngFacts
