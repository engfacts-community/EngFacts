/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import EngFacts.Core.Graph

/-!
# Structural meshes

A `Mesh n d R` has `n` nodes (indexed by `Fin n`) with coordinates in `R^d`,
and elements given by a `FinGraph n`: every element joins two **distinct**
node indices (from `Edge.ne`) and, via `nondegenerate`, two distinct
**positions** (no zero-length members).

## Main definitions

* `Mesh n d R`, with the constructors `Mesh.ofDecide` (proof obligation
  discharged by `decide`) and `Mesh.mk?` (checked, for external data).
* `Mesh.elem`, `Mesh.numElements`, `Mesh.delta` (member direction
  `x_v − x_u`), `Mesh.sqLength`.

## Main statements

* `Mesh.sqLength_pos`: over an ordered field every element has strictly
  positive squared length.

## Tags

truss, mesh, node, element
-/

namespace EngFacts

/-- A node-element mesh in `d` dimensions with exact coordinates in `R`. -/
structure Mesh (n d : ℕ) (R : Type) where
  /-- Coordinates of each node. -/
  coords : Fin n → Fin d → R
  /-- Element connectivity (each element joins distinct node indices). -/
  graph : FinGraph n
  /-- No element joins two nodes at the same position. -/
  nondegenerate : ∀ e ∈ graph.edges, coords e.u ≠ coords e.v

namespace Mesh

variable {n d : ℕ} {R : Type}

/-- The element list. -/
abbrev elements (M : Mesh n d R) : List (Edge n) := M.graph.edges

/-- Number of elements. -/
abbrev numElements (M : Mesh n d R) : ℕ := M.elements.length

/-- The `j`-th element. -/
abbrev elem (M : Mesh n d R) (j : Fin M.numElements) : Edge n := M.elements.get j

/-- Smart constructor: the non-degeneracy obligation is discharged by a
decision procedure (works with `by decide` for concrete data). -/
def ofDecide [DecidableEq R] (coords : Fin n → Fin d → R) (edges : List (Edge n))
    (h : decide (∀ e ∈ edges, coords e.u ≠ coords e.v) = true := by decide) : Mesh n d R :=
  ⟨coords, ⟨edges⟩, of_decide_eq_true h⟩

/-- Checked constructor for external data: `none` if any element is degenerate. -/
def mk? [DecidableEq R] (coords : Fin n → Fin d → R) (edges : List (Edge n)) :
    Option (Mesh n d R) :=
  if h : ∀ e ∈ edges, coords e.u ≠ coords e.v then some ⟨coords, ⟨edges⟩, h⟩ else none

section Ring
variable [CommRing R]

/-- Direction vector of an element, from `e.u` to `e.v`. -/
def delta (M : Mesh n d R) (e : Edge n) : Fin d → R := M.coords e.v - M.coords e.u

/-- Squared length `‖x_v - x_u‖²` (exact; avoids square roots). -/
def sqLength (M : Mesh n d R) (e : Edge n) : R := ∑ k, M.delta e k ^ 2

end Ring

/-- **Every mesh element has positive squared length.** -/
theorem sqLength_pos [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : Mesh n d R) {e : Edge n} (he : e ∈ M.elements) : 0 < M.sqLength e := by
  have hne := M.nondegenerate e he
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ M.delta e k ^ 2 := fun k _ => sq_nonneg _
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hne
    funext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm k (Finset.mem_univ k)
    have : M.delta e k = 0 := (pow_eq_zero_iff two_ne_zero).1 hk
    simp only [delta, Pi.sub_apply, sub_eq_zero] at this
    exact this.symm

end Mesh

end EngFacts
