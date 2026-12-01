/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Fintype.Prod
import EngFacts.Civil.Truss.Mesh

/-!
# Supports and boundary conditions

A support restrains a non-empty subset of a node's translational degrees of
freedom (DOFs). `Boundary M` packages a non-empty support list where every
supported node is attached to at least one element of the mesh `M`.

## Main definitions

* `Support n d`, with `Support.pinned` and `Support.roller`.
* `Boundary M`, `Boundary.mk?`; `Boundary.Restrained i k` (decidable);
  `Boundary.numRestraints`, the number `r` of distinct restrained DOFs.
* `Boundary.MaxwellCount`: Maxwell's counting condition `m + r ≥ d·n`.

## Main statements

* `Boundary.exists_restrained`, `Boundary.numRestraints_pos`: at least one
  DOF is restrained.

## Implementation notes

`MaxwellCount` is a necessary, not sufficient, condition for a pin-jointed
truss to carry every load; its necessity is proved in
`EngFacts.Civil.Truss.Statics`.

## References

* [J. C. Maxwell, *On the calculation of the equilibrium and stiffness of
  frames*][maxwell1864frames]

## Tags

support, boundary condition, restraint, Maxwell's rule
-/

namespace EngFacts

/-- A support at `node` restraining the DOFs flagged in `restrained`. -/
structure Support (n d : ℕ) where
  /-- The supported node. -/
  node : Fin n
  /-- Which translational DOFs are restrained. -/
  restrained : Fin d → Bool
  /-- A support restrains at least one DOF. -/
  nontrivial : ∃ k, restrained k = true

namespace Support

variable {n d : ℕ}

/-- Pinned support: all `d` translations restrained (requires `d > 0`). -/
def pinned (i : Fin n) (hd : 0 < d) : Support n d :=
  ⟨i, fun _ => true, ⟨⟨0, hd⟩, rfl⟩⟩

/-- Roller restraining only DOF `k`. -/
def roller (i : Fin n) (k : Fin d) : Support n d :=
  ⟨i, fun j => decide (j = k), ⟨k, by simp⟩⟩

end Support

variable {n d : ℕ} {R : Type}

/-- Boundary conditions for a mesh `M`. -/
structure Boundary (M : Mesh n d R) where
  /-- The supports. -/
  supports : List (Support n d)
  /-- There is at least one support. -/
  nonempty : supports ≠ []
  /-- Every supported node belongs to some element. -/
  attached : ∀ s ∈ supports, M.graph.Attached s.node

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- DOF `k` of node `i` is restrained by some support. -/
def Restrained (i : Fin n) (k : Fin d) : Prop :=
  ∃ s ∈ B.supports, s.node = i ∧ s.restrained k = true

instance (i : Fin n) (k : Fin d) : Decidable (B.Restrained i k) :=
  inferInstanceAs (Decidable (∃ s ∈ B.supports, _))

/-- Total number of distinct restrained DOFs `r`. -/
def numRestraints : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin d => B.Restrained p.1 p.2).card

/-- At least one DOF is restrained (consequence of `nonempty` + `nontrivial`). -/
theorem exists_restrained : ∃ i k, B.Restrained i k := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ B.nonempty
  obtain ⟨k, hk⟩ := s.nontrivial
  exact ⟨s.node, k, s, hs, rfl, hk⟩

/-- `r ≥ 1`. -/
theorem numRestraints_pos : 0 < B.numRestraints := by
  obtain ⟨i, k, h⟩ := B.exists_restrained
  exact Finset.card_pos.2 ⟨(i, k), by simp [h]⟩

/-- Maxwell's counting condition `m + r ≥ d · n`. -/
def MaxwellCount : Prop := d * n ≤ M.numElements + B.numRestraints

instance : Decidable B.MaxwellCount := inferInstanceAs (Decidable (_ ≤ _))

end Boundary

/-- Checked constructor for external data. -/
def Boundary.mk? (M : Mesh n d R) (supports : List (Support n d)) : Option (Boundary M) :=
  if h₁ : supports ≠ [] then
    if h₂ : ∀ s ∈ supports, M.graph.Attached s.node then some ⟨supports, h₁, h₂⟩ else none
  else none

end EngFacts
