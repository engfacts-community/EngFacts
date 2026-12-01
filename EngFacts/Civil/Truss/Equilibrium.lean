/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring
import EngFacts.Civil.Truss.Boundary

/-!
# Static equilibrium of pin-jointed trusses (force-density form)

Each element `e = (u, v)` carries a **force density** `q_e` (axial force per
unit length, positive in tension). The force it exerts on node `u` is
`q_e · (x_v − x_u)` and on node `v` is `q_e · (x_u − x_v)`. Nodal
equilibrium: for every node `i`, `internal i + P i + r i = 0` (member forces,
applied loads, reactions).

## Main definitions

* `Mesh.contrib`, `Mesh.internal`: member end forces and their sum at a node.
* `Mesh.Equilibrium q P r`: nodal equilibrium.
* `Boundary.Admissible r`: reactions only at restrained DOFs.
* `TrussSolution B`, `TrussSolution.Valid`; the Bool checker
  `TrussSolution.checkB`.

## Main statements

* `Mesh.Equilibrium.force_balance`: loads plus reactions sum to zero.
* `Mesh.Equilibrium.moment_balance`: global moment balance in 2D.
* `TrussSolution.checkB_sound`: the Bool checker is sound.

## Implementation notes

The force-density form keeps the whole theory polynomial in the data (no
square roots), so it holds over any commutative ring and rational
certificates are checked exactly.

## References

* [H.-J. Schek, *The force density method for form finding and computation
  of general networks*][schek1974fdm]

## Tags

truss, static equilibrium, force density, reaction
-/

open Finset

namespace EngFacts

variable {n d : ℕ} {R : Type} [CommRing R]

namespace Mesh

variable (M : Mesh n d R)

/-- Force that element `e` (force density `qe`) exerts on node `i`. -/
def contrib (e : Edge n) (qe : R) (i : Fin n) : Fin d → R :=
  (if e.u = i then qe • (M.coords e.v - M.coords e.u) else 0) +
  (if e.v = i then qe • (M.coords e.u - M.coords e.v) else 0)

/-- Total internal (member) force on node `i`. -/
def internal (q : Fin M.numElements → R) (i : Fin n) : Fin d → R :=
  ∑ j, M.contrib (M.elem j) (q j) i

/-- Each element's two end forces are equal and opposite (Newton's third law). -/
theorem sum_contrib (e : Edge n) (qe : R) : ∑ i, M.contrib e qe i = 0 := by
  simp only [contrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

/-- Internal forces cancel globally. -/
theorem sum_internal (q : Fin M.numElements → R) : ∑ i, M.internal q i = 0 := by
  simp only [internal]
  rw [sum_comm]
  simp [sum_contrib]

/-- Nodal equilibrium under force densities `q`, loads `P`, reactions `r`. -/
def Equilibrium (q : Fin M.numElements → R) (P r : Fin n → Fin d → R) : Prop :=
  ∀ i, M.internal q i + P i + r i = 0

instance [DecidableEq R] (q : Fin M.numElements → R) (P r : Fin n → Fin d → R) :
    Decidable (M.Equilibrium q P r) :=
  by unfold Equilibrium; infer_instance

/-- **Global force balance**: in equilibrium, loads and reactions sum to zero. -/
theorem Equilibrium.force_balance {M : Mesh n d R} {q : Fin M.numElements → R}
    {P r : Fin n → Fin d → R} (h : M.Equilibrium q P r) : ∑ i, (P i + r i) = 0 := by
  have h0 : ∑ i, (M.internal q i + P i + r i) = 0 := by simp [h _]
  simp only [add_assoc, sum_add_distrib, M.sum_internal, zero_add] at h0
  rw [sum_add_distrib]; exact h0

end Mesh

/-- 2D cross product (moment of `f` about the origin, applied at `a`). -/
def cross2 (a f : Fin 2 → R) : R := a 0 * f 1 - a 1 * f 0

theorem cross2_add (a f g : Fin 2 → R) : cross2 a (f + g) = cross2 a f + cross2 a g := by
  simp only [cross2, Pi.add_apply]; ring

theorem cross2_sum {ι : Type} (s : Finset ι) (a : Fin 2 → R) (f : ι → Fin 2 → R) :
    cross2 a (∑ j ∈ s, f j) = ∑ j ∈ s, cross2 a (f j) := by
  simp only [cross2, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

namespace Mesh

variable (M : Mesh n 2 R)

/-- Each element exerts zero net moment (forces are collinear with the member). -/
theorem sum_moment_contrib (e : Edge n) (qe : R) :
    ∑ i, cross2 (M.coords i) (M.contrib e qe i) = 0 := by
  simp only [contrib, cross2_add]
  simp only [apply_ite (cross2 _), sum_add_distrib]
  simp only [cross2, Pi.zero_apply, mul_zero, sub_zero, sum_ite_eq, mem_univ, ite_true,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **Global moment balance** (2D): in equilibrium, the moments of loads plus
reactions about the origin sum to zero. -/
theorem Equilibrium.moment_balance {q : Fin M.numElements → R} {P r : Fin n → Fin 2 → R}
    (h : M.Equilibrium q P r) : ∑ i, cross2 (M.coords i) (P i + r i) = 0 := by
  have hint : ∑ i, cross2 (M.coords i) (M.internal q i) = 0 := by
    simp only [internal, cross2_sum]
    rw [sum_comm]
    simp [sum_moment_contrib]
  have h0 : ∑ i, cross2 (M.coords i) (M.internal q i + (P i + r i)) = 0 := by
    have hi : ∀ i, M.internal q i + (P i + r i) = 0 := fun i => by rw [← add_assoc]; exact h i
    simp only [hi]
    simp [cross2]
  simpa [cross2_add, sum_add_distrib, hint] using h0

end Mesh

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- Reactions only act on restrained DOFs. -/
def Admissible (r : Fin n → Fin d → R) : Prop := ∀ i k, ¬ B.Restrained i k → r i k = 0

instance [DecidableEq R] (r : Fin n → Fin d → R) : Decidable (B.Admissible r) :=
  by unfold Admissible; infer_instance

end Boundary

/-- A complete static-equilibrium claim for a supported truss. -/
structure TrussSolution {M : Mesh n d R} (B : Boundary M) where
  /-- Force densities, one per element. -/
  q : Fin M.numElements → R
  /-- Applied nodal loads. -/
  P : Fin n → Fin d → R
  /-- Support reactions. -/
  r : Fin n → Fin d → R

namespace TrussSolution

variable {M : Mesh n d R} {B : Boundary M} (S : TrussSolution B)

/-- The solution is valid: nodal equilibrium and admissible reactions. -/
def Valid : Prop := M.Equilibrium S.q S.P S.r ∧ B.Admissible S.r

instance [DecidableEq R] : Decidable S.Valid := by unfold Valid; infer_instance

/-- Bool checker for external use. -/
def checkB [DecidableEq R] : Bool := decide S.Valid

/-- **Soundness** of the checker. -/
theorem checkB_sound [DecidableEq R] (h : S.checkB = true) : S.Valid := of_decide_eq_true h

end TrussSolution

end EngFacts
