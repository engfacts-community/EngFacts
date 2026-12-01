/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import EngFacts.Civil.Truss.Equilibrium

/-!
# Equilibrium matrix, virtual work and Maxwell's rule

This module recasts nodal equilibrium (`Mesh.Equilibrium`) in matrix form
and proves two classical results of structural statics.

## Main definitions

* `Mesh.eqMatrix`: the **equilibrium matrix** `A`, with rows indexed by
  degrees of freedom `(node, direction)` and one column per element, so that
  member forces are `A q` (`Mesh.internal_eq_mulVec`).
* `Mesh.elongation u e = ⟨x_v − x_u, u_v − u_u⟩`: first-order change of
  `‖x_v − x_u‖² / 2` under a virtual displacement `u`.
* `Boundary.RDOF`, `Boundary.reactMatrix` `E`, `Boundary.staticsMatrix`
  `S = [A | E]`: unknowns are the force densities and the reactions at the
  restrained DOFs.
* `Boundary.LoadCarrying`: every nodal load pattern can be equilibrated
  (static stability).

## Main statements

* `Mesh.virtual_work`: **principle of virtual work**; the work of the member
  forces over any virtual displacement `u` is `−∑ⱼ qⱼ · elongation u eⱼ`
  (`A` is minus the transpose of the force-density-scaled compatibility
  matrix). `Mesh.Equilibrium.external_work`: external work equals internal
  work.
* `TrussSolution.Valid.staticsMatrix_mulVec`: a valid solution solves
  `[A | E] (q, r) = −P`.
* `Boundary.maxwellCount_of_loadCarrying`: **Maxwell's rule is necessary**
  over any field: a truss that carries every load has `m + r ≥ d·n`.
  Contrapositive `Boundary.exists_unbalanced_load`: if the count fails, some
  load cannot be equilibrated at all.

## Implementation notes

Maxwell's count is not sufficient; the exact criterion (full row rank of
`S`) and its certificates are in `EngFacts.Civil.Truss.Determinacy`.

## References

* [J. C. Maxwell, *On the calculation of the equilibrium and stiffness of
  frames*][maxwell1864frames]
* [C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk
  Maxwell's rules for the construction of stiff frames*][calladine1978maxwell]

## Tags

equilibrium matrix, statics matrix, virtual work, Maxwell's rule
-/

open Finset Matrix

namespace EngFacts

variable {n d : ℕ} {R : Type} [CommRing R]

namespace Mesh

variable (M : Mesh n d R)

/-- The element force is linear in its force density. -/
theorem contrib_eq_smul (e : Edge n) (qe : R) (i : Fin n) :
    M.contrib e qe i = qe • M.contrib e 1 i := by
  simp only [contrib, one_smul, smul_add]
  split_ifs <;> simp

/-- **Equilibrium matrix**: entry `((i, k), j)` is the `k`-th component of the
force exerted on node `i` by element `j` under unit force density. -/
def eqMatrix : Matrix (Fin n × Fin d) (Fin M.numElements) R :=
  fun p j => M.contrib (M.elem j) 1 p.1 p.2

theorem internal_apply (q : Fin M.numElements → R) (i : Fin n) (k : Fin d) :
    M.internal q i k = ∑ j, M.contrib (M.elem j) (q j) i k := by
  unfold internal; exact Finset.sum_apply k _ _

/-- Member forces are `A q`. -/
theorem internal_eq_mulVec (q : Fin M.numElements → R) (i : Fin n) (k : Fin d) :
    M.internal q i k = (M.eqMatrix *ᵥ q) (i, k) := by
  simp only [internal_apply, Matrix.mulVec, dotProduct, eqMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contrib_eq_smul]
  simp [mul_comm]

/-- `⟨xᵥ − xᵤ, uᵥ − uᵤ⟩`: first-order change of `‖xᵥ − xᵤ‖² / 2` when the nodes
move by `u` (the element's elongation times its length). -/
def elongation (u : Fin n → Fin d → R) (e : Edge n) : R :=
  ∑ k, M.delta e k * (u e.v k - u e.u k)

/-- Virtual work of one element's end forces. -/
theorem work_contrib (e : Edge n) (qe : R) (u : Fin n → Fin d → R) :
    ∑ i, ∑ k, M.contrib e qe i k * u i k = -(qe * M.elongation u e) := by
  rw [elongation, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [contrib, Pi.add_apply, apply_ite (fun f : Fin d → R => f k), Pi.zero_apply,
    add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, delta]
  ring

/-- **Principle of virtual work.** For any virtual displacement field `u`,
the work of the member forces is `−∑ⱼ qⱼ · ⟨xᵥ − xᵤ, uᵥ − uᵤ⟩`. -/
theorem virtual_work (q : Fin M.numElements → R) (u : Fin n → Fin d → R) :
    ∑ i, ∑ k, M.internal q i k * u i k = -∑ j, q j * M.elongation u (M.elem j) := by
  have hr : -∑ j, q j * M.elongation u (M.elem j) =
      ∑ j, ∑ i, ∑ k, M.contrib (M.elem j) (q j) i k * u i k := by
    simp only [work_contrib, Finset.sum_neg_distrib]
  rw [hr]
  simp only [internal_apply, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  exact Finset.sum_comm

/-- **External work equals internal work.** In equilibrium, the work of loads
and reactions over any virtual displacement `u` equals
`∑ⱼ qⱼ · ⟨xᵥ − xᵤ, uᵥ − uᵤ⟩`. -/
theorem Equilibrium.external_work {M : Mesh n d R} {q : Fin M.numElements → R}
    {P r : Fin n → Fin d → R} (h : M.Equilibrium q P r) (u : Fin n → Fin d → R) :
    ∑ i, ∑ k, (P i k + r i k) * u i k = ∑ j, q j * M.elongation u (M.elem j) := by
  have hpt : ∀ i k, P i k + r i k = -M.internal q i k := fun i k => by
    have := congrFun (h i) k
    simp only [Pi.add_apply, Pi.zero_apply] at this
    linear_combination this
  simp only [hpt, neg_mul, Finset.sum_neg_distrib, M.virtual_work, neg_neg]

end Mesh

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- The restrained degrees of freedom. -/
abbrev RDOF : Type := {p : Fin n × Fin d // B.Restrained p.1 p.2}

omit [CommRing R] in
/-- `B.RDOF` has exactly `B.numRestraints` elements. -/
theorem card_RDOF : Fintype.card B.RDOF = B.numRestraints := by
  rw [Fintype.card_subtype]; rfl

/-- Reaction injection `E`: column `s` is the unit vector of DOF `s`. -/
def reactMatrix : Matrix (Fin n × Fin d) B.RDOF R :=
  fun p s => if p = s.1 then 1 else 0

/-- Reaction values at the restrained DOFs. -/
def restrict (r : Fin n → Fin d → R) : B.RDOF → R := fun s => r s.1.1 s.1.2

/-- An admissible reaction field is recovered from its restrained values. -/
theorem reactMatrix_mulVec {r : Fin n → Fin d → R} (hr : B.Admissible r)
    (p : Fin n × Fin d) : (B.reactMatrix *ᵥ B.restrict r) p = r p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, reactMatrix, restrict, ite_mul, one_mul, zero_mul]
  by_cases h : B.Restrained p.1 p.2
  · rw [Finset.sum_eq_single ⟨p, h⟩]
    · simp
    · intro s _ hs
      exact ite_eq_right_iff.2 fun hp => (hs (Subtype.ext hp.symm)).elim
    · simp
  · rw [hr _ _ h]
    refine Finset.sum_eq_zero fun s _ => ?_
    exact ite_eq_right_iff.2 fun hp => (h (hp ▸ s.2)).elim

/-- The **statics matrix** `[A | E]`: unknowns are the force densities and the
reactions at restrained DOFs. -/
def staticsMatrix : Matrix (Fin n × Fin d) (Fin M.numElements ⊕ B.RDOF) R :=
  Matrix.fromCols M.eqMatrix B.reactMatrix

theorem staticsMatrix_mulVec (q : Fin M.numElements → R) {r : Fin n → Fin d → R}
    (hr : B.Admissible r) (p : Fin n × Fin d) :
    (B.staticsMatrix *ᵥ Sum.elim q (B.restrict r)) p = M.internal q p.1 p.2 + r p.1 p.2 := by
  rw [staticsMatrix, Matrix.fromCols_mulVec_sumElim, Pi.add_apply, B.reactMatrix_mulVec hr,
    M.internal_eq_mulVec]

/-- The truss can carry **every** nodal load pattern: for each load there are
force densities and admissible reactions in equilibrium (static stability). -/
def LoadCarrying : Prop :=
  ∀ P : Fin n → Fin d → R, ∃ q r, M.Equilibrium q P r ∧ B.Admissible r

end Boundary

/-- A valid solution solves the linear system `[A | E] (q, r) = −P`. -/
theorem TrussSolution.Valid.staticsMatrix_mulVec {M : Mesh n d R} {B : Boundary M}
    {S : TrussSolution B} (h : S.Valid) :
    B.staticsMatrix *ᵥ Sum.elim S.q (B.restrict S.r) = fun p => -S.P p.1 p.2 := by
  funext p
  rw [B.staticsMatrix_mulVec _ h.2]
  have := congrFun (h.1 p.1) p.2
  simp only [Pi.add_apply, Pi.zero_apply] at this
  linear_combination this

namespace Boundary

variable {K : Type} [Field K] {M : Mesh n d K} (B : Boundary M)

/-- **Maxwell's rule is necessary.** If a truss can equilibrate every nodal
load, then `d · n ≤ m + r`. Proof: `[A | E]` is then surjective onto `K^(d·n)`,
so its `m + r` columns span a space of dimension `d · n`. -/
theorem maxwellCount_of_loadCarrying (h : B.LoadCarrying) : B.MaxwellCount := by
  have hsurj : Function.Surjective B.staticsMatrix.mulVecLin := by
    intro y
    obtain ⟨q, r, heq, hr⟩ := h fun i k => -y (i, k)
    refine ⟨Sum.elim q (B.restrict r), funext fun p => ?_⟩
    rw [Matrix.mulVecLin_apply, B.staticsMatrix_mulVec q hr]
    have := congrFun (heq p.1) p.2
    simp only [Pi.add_apply, Pi.zero_apply] at this
    linear_combination this
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, card_RDOF] at hle
  unfold MaxwellCount
  rw [Nat.mul_comm]
  exact hle

/-- **Mechanism detection.** If Maxwell's count fails, some nodal load cannot
be equilibrated by any member forces and admissible reactions. -/
theorem exists_unbalanced_load (h : ¬ B.MaxwellCount) :
    ∃ P : Fin n → Fin d → K, ∀ q r, ¬ (M.Equilibrium q P r ∧ B.Admissible r) := by
  by_contra hc
  refine h (B.maxwellCount_of_loadCarrying fun P => ?_)
  by_contra hP
  exact hc ⟨P, fun q r hqr => hP ⟨q, r, hqr⟩⟩

end Boundary

end EngFacts
