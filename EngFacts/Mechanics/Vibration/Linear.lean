/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import EngFacts.Core.QuadForm.Deriv

/-!
# Linear vibrations of multi-degree-of-freedom systems

A linear mechanical system with mass matrix `M`, damping matrix `C` and
stiffness matrix `K` moves according to `M ẍ + C ẋ + K x = 0` (free
vibration). Two facts every structural or mechanical engineer relies on are
proved here.

* **Energy**: the mechanical energy `E = ½ ẋᵀ M ẋ + ½ xᵀ K x` never increases
  when `M`, `K` are symmetric and the damping is dissipative (`C`
  positive semidefinite); it is constant without damping.
* **Natural frequencies**: a frequency certificate `λ` with an exact
  factorisation `K − λ M = L D Lᵀ`, `D ≥ 0`, proves `xᵀ K x ≥ λ xᵀ M x` for
  all `x` (a Rayleigh bound), hence `ω² ≥ λ` for every mode `K φ = ω² M φ`.
  This is the check behind requirements such as "the first natural
  frequency of the floor is above 3 Hz" (`f = ω / 2π`).

## Main definitions

* `LinearVibration σ K`: the matrices `M`, `C`, `K`;
  `LinearVibration.energy`.
* `LinearVibration.IsSolution`: `x` with velocity `v` and an acceleration
  `a` such that `M a = −C v − K x`, at every time.
* `LinearVibration.FreqCert`, `FreqCert.Valid` (decidable over `ℚ`).

## Main statements

* `LinearVibration.energy_antitone`: `E(t) ≤ E(s)` for `s ≤ t` along every
  solution, when `Mᵀ = M`, `Kᵀ = K` and `C` is positive semidefinite.
* `LinearVibration.FreqCert.Valid.rayleigh`: `λ xᵀ M x ≤ xᵀ K x`.
* `LinearVibration.FreqCert.Valid.le_of_mode`: `λ ≤ ω²` for every mode.
* `LinearVibration.FreqCert.Valid.map_rat`: a certificate checked over `ℚ`
  holds over `ℝ`.
* `LinearVibration.FreqCert.Valid.lam_le_rayleigh`,
  `LinearVibration.rayleighBound_le`: for any trial vector `φ` with
  `φᵀ M φ > 0`, the Rayleigh quotient `R(φ) = φᵀ K φ / φᵀ M φ` is an upper
  bound for `λ` and for every other Rayleigh lower bound. Hence the greatest
  lower bound of the Rayleigh quotient, which by the classical Rayleigh–Ritz
  theorem is the smallest `ω²` (not formalised here), lies in `[λ, R(φ)]`:
  a two-sided bound on the fundamental period.

## Implementation notes

Linear, time-invariant, viscously damped model with exact matrices. Not
covered: nonlinear stiffness or damping, forced and resonant response
amplitudes, damping estimates, model updating, and the accuracy of the
matrices with respect to the real structure.

## References

* [R. W. Clough and J. Penzien, *Dynamics of structures*][clough1993dynamics]

## Tags

vibration, natural frequency, modal analysis, energy, Rayleigh quotient
-/

open Matrix Finset

namespace EngFacts

/-- A linear mechanical system `M ẍ + C ẋ + K x = 0`. -/
structure LinearVibration (σ K : Type) where
  /-- Mass matrix. -/
  M : Matrix σ σ K
  /-- Damping matrix. -/
  C : Matrix σ σ K
  /-- Stiffness matrix. -/
  K : Matrix σ σ K

namespace LinearVibration

variable {σ : Type} [Fintype σ]

section Energy

variable (S : LinearVibration σ ℝ)

/-- Mechanical energy `½ vᵀ M v + ½ xᵀ K x` (kinetic plus strain energy). -/
noncomputable def energy (x v : σ → ℝ) : ℝ := (quadForm S.M v + quadForm S.K x) / 2

/-- `x` is a free-vibration solution with velocity `v`: at every time, `ẋ = v`
and `v̇ = a` for some acceleration `a` with `M a = −C v − K x`. -/
def IsSolution (x v : ℝ → σ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ S.M *ᵥ a = -(S.C *ᵥ v t) - S.K *ᵥ x t

variable {S}

/-- Along a solution, `Ė = −vᵀ C v` (for symmetric `M`, `K`). -/
theorem hasDerivAt_energy (hM : S.Mᵀ = S.M) (hK : S.Kᵀ = S.K) {x v : ℝ → σ → ℝ}
    (h : S.IsSolution x v) (t : ℝ) :
    HasDerivAt (fun s => S.energy (x s) (v s)) (-quadForm S.C (v t)) t := by
  obtain ⟨hx, a, hv, ha⟩ := h t
  have h1 := ((hasDerivAt_quadForm S.M hv).add (hasDerivAt_quadForm S.K hx)).div_const 2
  have hf : (fun s => S.energy (x s) (v s)) =
      fun s => ((fun s => quadForm S.M (v s)) + fun s => quadForm S.K (x s)) s / 2 := rfl
  rw [hf]
  convert h1 using 1
  have e1 : a ⬝ᵥ (S.M *ᵥ v t) = v t ⬝ᵥ (S.M *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have e2 : x t ⬝ᵥ (S.K *ᵥ v t) = v t ⬝ᵥ (S.K *ᵥ x t) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]
  rw [e1, e2, ha]
  simp only [quadForm, dotProduct_sub, dotProduct_neg]
  ring

/-- **Energy never increases** along a free vibration, if `M`, `K` are
symmetric and the damping is dissipative (`vᵀ C v ≥ 0`). -/
theorem energy_antitone (hM : S.Mᵀ = S.M) (hK : S.Kᵀ = S.K)
    (hC : ∀ w, 0 ≤ quadForm S.C w) {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) :
    Antitone fun t => S.energy (x t) (v t) :=
  antitone_of_hasDerivAt_nonpos (fun t => hasDerivAt_energy hM hK h t)
    fun t => by simpa using hC (v t)

/-- **Energy is conserved** without damping (`C = 0`). -/
theorem energy_const (hM : S.Mᵀ = S.M) (hK : S.Kᵀ = S.K) (hC : S.C = 0)
    {x v : ℝ → σ → ℝ} (h : S.IsSolution x v) (s t : ℝ) :
    S.energy (x t) (v t) = S.energy (x s) (v s) := by
  have hd : ∀ r, HasDerivAt (fun r => S.energy (x r) (v r)) 0 r := fun r => by
    simpa [hC, quadForm] using hasDerivAt_energy hM hK h r
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t s

end Energy

section Frequency

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ]

/-- The Rayleigh quotient `xᵀ K x / xᵀ M x`. -/
def rayleigh (S : LinearVibration σ K) (x : σ → K) : K := quadForm S.K x / quadForm S.M x

/-- `λ'` is a Rayleigh lower bound: `λ' xᵀ M x ≤ xᵀ K x` for every `x`. -/
def IsRayleighBound (S : LinearVibration σ K) (l : K) : Prop :=
  ∀ x, l * quadForm S.M x ≤ quadForm S.K x

omit [DecidableEq σ] in
/-- **Every** Rayleigh lower bound is at most the Rayleigh quotient of any
trial vector `φ` with `φᵀ M φ > 0`. -/
theorem rayleighBound_le {S : LinearVibration σ K} {l : K}
    (hl : IsRayleighBound S l) {φ : σ → K} (hφ : 0 < quadForm S.M φ) : l ≤ rayleigh S φ := by
  unfold rayleigh
  rw [le_div_iff₀ hφ]
  exact hl φ

/-- A natural-frequency certificate: `λ` and exact factorisations
`M − ε I = L₀ D₀ L₀ᵀ` (mass positive definite) and `K − λ M = L D Lᵀ`. -/
structure FreqCert (σ K : Type) where
  /-- Lower bound `λ` for every `ω²`. -/
  lam : K
  /-- `ε > 0` with `M ≽ ε I`. -/
  eps : K
  /-- Factor of `M − ε I`. -/
  L₀ : Matrix σ σ K
  /-- Diagonal for `M − ε I`. -/
  D₀ : σ → K
  /-- Factor of `K − λ M`. -/
  L : Matrix σ σ K
  /-- Diagonal for `K − λ M`. -/
  D : σ → K

namespace FreqCert

/-- Validity of a frequency certificate for the system `S`. -/
def Valid (S : LinearVibration σ K) (c : FreqCert σ K) : Prop :=
  0 < c.eps ∧ PSDCert (S.M - c.eps • 1) c.L₀ c.D₀ ∧ PSDCert (S.K - c.lam • S.M) c.L c.D

instance (S : LinearVibration σ K) (c : FreqCert σ K) : Decidable (c.Valid S) := by
  unfold Valid; infer_instance

variable {S : LinearVibration σ K} {c : FreqCert σ K}

/-- **Rayleigh bound**: `λ xᵀ M x ≤ xᵀ K x` for every `x`. -/
theorem Valid.rayleigh (h : c.Valid S) (x : σ → K) :
    c.lam * quadForm S.M x ≤ quadForm S.K x := by
  have := h.2.2.nonneg x
  rw [quadForm_sub, quadForm_smul] at this
  linarith

/-- The mass is positive definite: `ε ‖x‖² ≤ xᵀ M x`. -/
theorem Valid.mass_lower (h : c.Valid S) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm S.M x := by
  have := h.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- **Frequency bound**: every mode `K φ = μ M φ` with `φ ≠ 0` has `λ ≤ μ`
(`μ = ω²`). -/
theorem Valid.le_of_mode (h : c.Valid S) {φ : σ → K} (hφ : φ ≠ 0) {μ : K}
    (hmode : S.K *ᵥ φ = μ • (S.M *ᵥ φ)) : c.lam ≤ μ := by
  have hpos : 0 < quadForm S.M φ := by
    have hφφ : 0 < φ ⬝ᵥ φ := by
      obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
        by_contra hc
        exact hφ (funext fun i => by by_contra hi; exact hc ⟨i, hi⟩)
      exact lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (f := fun j => φ j * φ j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i))
    exact lt_of_lt_of_le (mul_pos h.1 hφφ) (h.mass_lower φ)
  have hK : quadForm S.K φ = μ * quadForm S.M φ := by
    simp only [quadForm, hmode, dotProduct_smul, smul_eq_mul]
  have := h.rayleigh φ
  rw [hK] at this
  exact le_of_mul_le_mul_right this hpos

/-- A certified `λ` is a Rayleigh lower bound. -/
theorem Valid.isRayleighBound (h : c.Valid S) : LinearVibration.IsRayleighBound S c.lam :=
  h.rayleigh

/-- **Two-sided bracket**: `λ ≤ R(φ)` for every trial vector with `φᵀ M φ > 0`. -/
theorem Valid.lam_le_rayleigh (h : c.Valid S) {φ : σ → K} (hφ : 0 < quadForm S.M φ) :
    c.lam ≤ LinearVibration.rayleigh S φ :=
  LinearVibration.rayleighBound_le h.isRayleighBound hφ

end FreqCert

end Frequency

/-- A frequency certificate checked over `ℚ` is valid over `ℝ`. -/
theorem FreqCert.Valid.map_rat [DecidableEq σ] {S : LinearVibration σ ℚ} {c : FreqCert σ ℚ}
    (h : c.Valid S) :
    FreqCert.Valid ⟨S.M.map (Rat.cast : ℚ → ℝ), S.C.map Rat.cast, S.K.map Rat.cast⟩
      ⟨c.lam, c.eps, c.L₀.map Rat.cast, fun i => (c.D₀ i : ℝ), c.L.map Rat.cast,
        fun i => (c.D i : ℝ)⟩ := by
  obtain ⟨he, h0, h1⟩ := h
  refine ⟨Rat.cast_pos.2 he, ?_, ?_⟩
  · convert h0.map_rat (K := ℝ) using 1
    ext i j
    simp [Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> simp
  · convert h1.map_rat (K := ℝ) using 1
    ext i j
    simp [Matrix.sub_apply]

end LinearVibration

end EngFacts
