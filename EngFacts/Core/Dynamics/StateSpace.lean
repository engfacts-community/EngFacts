/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Linear time-invariant state-space models

Discrete time: `x (k+1) = A x k + B u k`, `y k = C x k + D u k`. The state,
input and output spaces are indexed by finite types `σ`, `ι`, `ο`; for the
classic `n` states, `m` inputs and `p` outputs use `DLTI R n m p`, indexed by
`Fin n`, `Fin m`, `Fin p`. A mismatched matrix shape is a type error, not a
runtime error.

## Main definitions

* `StateSpace R σ ι ο`, `DLTI R n m p`.
* `StateSpace.step`, `StateSpace.output`, `StateSpace.traj`,
  `StateSpace.outputs`: one step, output map, trajectories.
* `ContLTI`, `ContLTI.IsSolution`: the continuous-time model
  `ẋ = A x + B u` (as a predicate on trajectories).

## Main statements

* `StateSpace.step_add`, `StateSpace.step_smul`, `StateSpace.output_add`:
  linearity of one step.
* `StateSpace.traj_add`: superposition of trajectories;
  `StateSpace.traj_decomp`: free plus forced response.
* `StateSpace.traj_zero_input`: the zero-input response is `Aᵏ x₀`.
* `ContLTI.const_isSolution`: a constant state at an equilibrium solves the
  continuous-time model.

## Implementation notes

Everything holds over any commutative ring: `ℤ` for kernel computation,
`ℚ` for certificates, `ℝ` for analysis.

## Tags

state space, linear time-invariant system, LTI, superposition
-/

open Matrix

namespace EngFacts

/-- A finite-dimensional LTI system `(A, B, C, D)` over a commutative ring `R`
with state index `σ`, input index `ι` and output index `ο`. -/
structure StateSpace (R : Type) [CommRing R] (σ ι ο : Type) [Fintype σ] [Fintype ι] where
  /-- State matrix `σ × σ`. -/
  A : Matrix σ σ R
  /-- Input matrix `σ × ι`. -/
  B : Matrix σ ι R
  /-- Output matrix `ο × σ`. -/
  C : Matrix ο σ R
  /-- Feedthrough matrix `ο × ι`. -/
  D : Matrix ο ι R

/-- Classic `n`-state, `m`-input, `p`-output discrete LTI system. -/
abbrev DLTI (R : Type) [CommRing R] (n m p : ℕ) := StateSpace R (Fin n) (Fin m) (Fin p)

namespace StateSpace

variable {R : Type} [CommRing R] {σ ι ο : Type} [Fintype σ] [Fintype ι]
variable (G : StateSpace R σ ι ο)

/-- One discrete-time update `A x + B u`. -/
def step (x : σ → R) (u : ι → R) : σ → R := G.A *ᵥ x + G.B *ᵥ u

/-- Output map `C x + D u`. -/
def output (x : σ → R) (u : ι → R) : ο → R := G.C *ᵥ x + G.D *ᵥ u

/-- State trajectory from `x₀` under the input sequence `u`. -/
def traj (x₀ : σ → R) (u : ℕ → ι → R) : ℕ → σ → R
  | 0 => x₀
  | k + 1 => G.step (traj x₀ u k) (u k)

/-- Output sequence `y k = C x k + D u k`. -/
def outputs (x₀ : σ → R) (u : ℕ → ι → R) (k : ℕ) : ο → R :=
  G.output (G.traj x₀ u k) (u k)

@[simp] theorem traj_zero' (x₀ : σ → R) (u : ℕ → ι → R) : G.traj x₀ u 0 = x₀ := rfl
@[simp] theorem traj_succ (x₀ : σ → R) (u : ℕ → ι → R) (k : ℕ) :
    G.traj x₀ u (k + 1) = G.step (G.traj x₀ u k) (u k) := rfl

/-- The step map is additive in `(x, u)` jointly. -/
theorem step_add (x x' : σ → R) (u u' : ι → R) :
    G.step (x + x') (u + u') = G.step x u + G.step x' u' := by
  simp only [step, mulVec_add]; abel

/-- The step map is homogeneous in `(x, u)` jointly. -/
theorem step_smul (c : R) (x : σ → R) (u : ι → R) :
    G.step (c • x) (c • u) = c • G.step x u := by
  simp only [step, mulVec_smul, smul_add]

/-- The origin is an equilibrium of the unforced system. -/
@[simp] theorem step_zero : G.step 0 0 = 0 := by simp [step]

/-- The output map is additive in `(x, u)` jointly. -/
theorem output_add (x x' : σ → R) (u u' : ι → R) :
    G.output (x + x') (u + u') = G.output x u + G.output x' u' := by
  simp only [output, mulVec_add]; abel

/-- **Superposition**: trajectories add. -/
theorem traj_add (x₀ x₀' : σ → R) (u u' : ℕ → ι → R) (k : ℕ) :
    G.traj (x₀ + x₀') (u + u') k = G.traj x₀ u k + G.traj x₀' u' k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traj_succ, ih, Pi.add_apply, step_add]

/-- Zero initial state and zero input stay at the origin forever. -/
@[simp] theorem traj_zero_zero (k : ℕ) : G.traj 0 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Every trajectory is the free response plus the forced response. -/
theorem traj_decomp (x₀ : σ → R) (u : ℕ → ι → R) (k : ℕ) :
    G.traj x₀ u k = G.traj x₀ 0 k + G.traj 0 u k := by
  simpa using G.traj_add x₀ 0 0 u k

/-- The zero-input response is `Aᵏ x₀`. -/
theorem traj_zero_input [DecidableEq σ] (x₀ : σ → R) (k : ℕ) :
    G.traj x₀ 0 k = (G.A ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, step, pow_succ', mulVec_mulVec]

end StateSpace

/-- A continuous-time LTI system `ẋ = A x + B u`, `y = C x + D u` over `ℝ`. -/
abbrev ContLTI (σ ι ο : Type) [Fintype σ] [Fintype ι] := StateSpace ℝ σ ι ο

namespace ContLTI

variable {σ ι ο : Type} [Fintype σ] [Fintype ι]

/-- `x` solves `ẋ = A x + B u` for the input signal `u`, at every time `t`. -/
def IsSolution (G : ContLTI σ ι ο) (u : ℝ → ι → ℝ) (x : ℝ → σ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (G.A *ᵥ x t + G.B *ᵥ u t) t

/-- A state `xₑ` with `A xₑ + B uₑ = 0` is a constant solution under the
constant input `uₑ`. -/
theorem const_isSolution (G : ContLTI σ ι ο) (xₑ : σ → ℝ) (uₑ : ι → ℝ)
    (h : G.A *ᵥ xₑ + G.B *ᵥ uₑ = 0) : G.IsSolution (fun _ => uₑ) (fun _ => xₑ) := by
  intro t
  rw [h]
  exact hasDerivAt_const t xₑ

end ContLTI

end EngFacts
