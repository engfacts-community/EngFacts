/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Limit analysis: the bound theorems of plastic collapse

A structure made of members (bars, or sections of beams) carries the loads `μ p`, a load pattern
`p` times a load factor `μ`. Member `k` carries a force `s k` and can carry at most `c k` either
way. The equilibrium matrix `A` turns member forces into nodal forces.

* Static (lower bound): forces `s` in equilibrium with `μ p` and within capacity show that the
  structure does not collapse below `μ` (if it is ductile enough to share the forces).
* Kinematic (upper bound): a collapse mechanism, nodal velocities `v`, gives the load factor
  `∑ c_k |eₖ| / (p ⬝ v)`, where `e = Aᵀ v` are the member stretching rates.

Every static factor is at most every kinematic one. So a pair of a static and a kinematic solution
brackets the collapse load factor; when they are close, both are close to it.

## Main definitions

* `LimitAnalysis.Static A c p μ s`: the forces `s` are in equilibrium with `μ p` and
  within capacity.
* `LimitAnalysis.dissipation A c v`: plastic dissipation `∑ cₖ |(Aᵀ v)ₖ|` of the mechanism `v`.

## Main statements

* `LimitAnalysis.static_le`: **`μ (p ⬝ v) ≤ dissipation`** for every static `μ` and every `v`.
* `LimitAnalysis.le_kinematic`: every static factor is at most every kinematic factor.
* `LimitAnalysis.within`: **a static and a kinematic solution within `ε` bracket every static
  factor**.
* `LimitAnalysis.Static.scale`: a lower load factor is carried too.

## Implementation notes

Rigid, perfectly plastic members, small displacements, symmetric capacity in tension and
compression. Buckling, fracture and loss of stability are not covered: a check based on these
theorems needs separate stability checks. The lower bound theorem is due to Gvozdev (1936) and to
Drucker, Greenberg and Prager (1952).

## Tags

limit analysis, plastic collapse, lower bound theorem, upper bound theorem, load factor
-/

namespace Englib

namespace LimitAnalysis

open Matrix Finset

variable {d m : Type*} [Fintype d] [Fintype m]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Statically admissible: `A s = μ p` and `|sₖ| ≤ cₖ` for every member. -/
def Static (A : Matrix d m F) (c : m → F) (p : d → F) (μ : F) (s : m → F) : Prop :=
  A *ᵥ s = μ • p ∧ ∀ k, |s k| ≤ c k

/-- Plastic dissipation of the mechanism `v`: `∑ cₖ |(Aᵀ v)ₖ|`. -/
def dissipation (A : Matrix d m F) (c : m → F) (v : d → F) : F := ∑ k, c k * |(v ᵥ* A) k|

instance (A : Matrix d m F) (c : m → F) (p : d → F) (μ : F) (s : m → F) :
    Decidable (Static A c p μ s) := by
  unfold Static
  infer_instance

/-- **The work of a static load is at most the dissipation of any mechanism.** -/
theorem static_le {A : Matrix d m F} {c : m → F} {p : d → F} {μ : F} {s : m → F}
    (h : Static A c p μ s) (v : d → F) : μ * (p ⬝ᵥ v) ≤ dissipation A c v := by
  calc μ * (p ⬝ᵥ v) = (μ • p) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
    _ = (A *ᵥ s) ⬝ᵥ v := by rw [h.1]
    _ = v ⬝ᵥ (A *ᵥ s) := dotProduct_comm _ _
    _ = (v ᵥ* A) ⬝ᵥ s := dotProduct_mulVec _ _ _
    _ = ∑ k, (v ᵥ* A) k * s k := rfl
    _ ≤ ∑ k, c k * |(v ᵥ* A) k| := sum_le_sum fun k _ => by
        calc (v ᵥ* A) k * s k ≤ |(v ᵥ* A) k * s k| := le_abs_self _
          _ = |(v ᵥ* A) k| * |s k| := abs_mul _ _
          _ ≤ |(v ᵥ* A) k| * c k := mul_le_mul_of_nonneg_left (h.2 k) (abs_nonneg _)
          _ = c k * |(v ᵥ* A) k| := mul_comm _ _
    _ = dissipation A c v := rfl

/-- **Every static load factor is at most the kinematic factor of any mechanism.** -/
theorem le_kinematic {A : Matrix d m F} {c : m → F} {p : d → F} {μ : F} {s : m → F}
    (h : Static A c p μ s) {v : d → F} (hv : 0 < p ⬝ᵥ v) :
    μ ≤ dissipation A c v / (p ⬝ᵥ v) := by
  rw [le_div_iff₀ hv]
  exact static_le h v

/-- **Bracket**: if the kinematic factor of `v` is at most `μ + ε`, where `μ` is static, every
static factor is at most `μ + ε`. So `μ` is within `ε` of the largest static factor. -/
theorem within {A : Matrix d m F} {c : m → F} {p : d → F} {μ ε : F} {s : m → F}
    (_h : Static A c p μ s) {v : d → F} (hv : 0 < p ⬝ᵥ v)
    (hgap : dissipation A c v / (p ⬝ᵥ v) ≤ μ + ε) {μ' : F} {s' : m → F}
    (h' : Static A c p μ' s') : μ' ≤ μ + ε :=
  (le_kinematic h' hv).trans hgap

omit [Fintype d] in
/-- **A lower load factor is carried too**: scale the forces by `t ∈ [0, 1]`. -/
theorem Static.scale {A : Matrix d m F} {c : m → F} {p : d → F} {μ : F} {s : m → F}
    (h : Static A c p μ s) (hc : ∀ k, 0 ≤ c k) {t : F} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Static A c p (t * μ) (t • s) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [mulVec_smul, h.1, smul_smul]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
    calc t * |s k| ≤ t * c k := mul_le_mul_of_nonneg_left (h.2 k) h0
      _ ≤ 1 * c k := mul_le_mul_of_nonneg_right h1 (hc k)
      _ = c k := one_mul _

end LimitAnalysis

end Englib
