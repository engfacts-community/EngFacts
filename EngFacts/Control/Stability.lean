/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Order.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Defs
import EngFacts.Control.StateSpace

/-!
# Invariant sets and Lyapunov-style arguments (discrete time)

Everything is stated for an arbitrary step map `f : X → X`, so it applies to
LTI systems, nonlinear maps and closed loops alike.

## Main definitions

* `IsInvariant f S`: `S` is forward invariant under `f`.
* `LyapunovNonincreasing f V`, `sublevel V c`.
* `StateSpace.quadForm P x = xᵀ P x`.

## Main statements

* `sublevel_isInvariant`: a Lyapunov function that does not increase along
  `f` makes every sublevel set forward invariant; `lyapunov_iterate_le`
  bounds `V` along every trajectory.
* `reaches_of_rank`: a `ℕ`-valued ranking function that strictly decreases
  outside a target set forces the target to be reached within `V x` steps.
* `StateSpace.quadratic_nonincreasing`: the quadratic test `Aᵀ P A ≼ P`
  for the free response of an LTI system.

## References

* [A. M. Lyapunov, *The general problem of the stability of motion*][lyapunov1992]

## Tags

invariant set, Lyapunov function, ranking function, reachability
-/

namespace EngFacts

variable {X : Type} (f : X → X)

/-- `S` is forward invariant under `f`. -/
def IsInvariant (S : Set X) : Prop := ∀ x ∈ S, f x ∈ S

/-- `V` does not increase along one step of `f`. -/
def LyapunovNonincreasing {β : Type} [Preorder β] (V : X → β) : Prop := ∀ x, V (f x) ≤ V x

/-- The sublevel set `{x | V x ≤ c}`. -/
def sublevel {β : Type} [Preorder β] (V : X → β) (c : β) : Set X := {x | V x ≤ c}

variable {f}

/-- Invariance is preserved under any number of steps. -/
theorem IsInvariant.iterate {S : Set X} (h : IsInvariant f S) (k : ℕ) :
    IsInvariant f^[k] S := by
  induction k with
  | zero => exact fun x hx => hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact h _ (ih x hx)

/-- Intersections of invariant sets are invariant. -/
theorem IsInvariant.inter {S T : Set X} (hS : IsInvariant f S) (hT : IsInvariant f T) :
    IsInvariant f (S ∩ T) := fun x hx => ⟨hS x hx.1, hT x hx.2⟩

/-- **Sublevel sets of a Lyapunov function are invariant.** -/
theorem sublevel_isInvariant {β : Type} [Preorder β] {V : X → β}
    (hV : LyapunovNonincreasing f V) (c : β) : IsInvariant f (sublevel V c) :=
  fun x hx => le_trans (hV x) hx

/-- A non-increasing `V` stays bounded by its initial value along trajectories. -/
theorem lyapunov_iterate_le {β : Type} [Preorder β] {V : X → β}
    (hV : LyapunovNonincreasing f V) (x : X) (k : ℕ) : V (f^[k] x) ≤ V x :=
  (sublevel_isInvariant hV (V x)).iterate k x le_rfl

/-- **Finite-time reachability via a ranking function.** If `V : X → ℕ`
strictly decreases at every step taken outside `T`, every trajectory enters
`T` within `V x` steps. -/
theorem reaches_of_rank (V : X → ℕ) (T : Set X) (hdec : ∀ x, x ∉ T → V (f x) < V x) :
    ∀ x, ∃ k ≤ V x, f^[k] x ∈ T := by
  intro x
  induction hn : V x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ T
    · exact ⟨0, Nat.zero_le _, hx⟩
    · have hlt := hdec x hx
      obtain ⟨k, hk, hkT⟩ := ih (V (f x)) (hn ▸ hlt) (f x) rfl
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

namespace StateSpace

open Matrix

variable {R : Type} [CommRing R] [Preorder R] {σ ι ο : Type} [Fintype σ] [Fintype ι]

/-- Quadratic form `xᵀ P x`. -/
def quadForm (P : Matrix σ σ R) (x : σ → R) : R := x ⬝ᵥ (P *ᵥ x)

omit [Preorder R] in
/-- `V(A x) = xᵀ (Aᵀ P A) x`. -/
theorem quadForm_mulVec (A P : Matrix σ σ R) (x : σ → R) :
    quadForm P (A *ᵥ x) = quadForm (Aᵀ * P * A) x := by
  simp only [quadForm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Quadratic Lyapunov test.** If `xᵀ (Aᵀ P A) x ≤ xᵀ P x` for all `x`, then
`V x = xᵀ P x` is non-increasing along the unforced dynamics `x ↦ A x`. -/
theorem quadratic_nonincreasing (G : StateSpace R σ ι ο) (P : Matrix σ σ R)
    (hP : ∀ x, quadForm (G.Aᵀ * P * G.A) x ≤ quadForm P x) :
    LyapunovNonincreasing (fun x => G.A *ᵥ x) (quadForm P) := by
  intro x
  rw [quadForm_mulVec]
  exact hP x

end StateSpace

end EngFacts
