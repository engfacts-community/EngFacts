/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import EngFacts.Civil.Truss.Statics

/-!
# Stability and determinacy certificates (rank of the statics matrix)

`EngFacts.Civil.Truss.Statics` proves that Maxwell's count is necessary for a
truss to carry every load, but the count is not sufficient. The exact
criterion is that the statics matrix `S = [A | E]` has full row rank. This
module turns both answers into small certificates checked by matrix
arithmetic.

* **Stability certificate**: a right inverse `G` with `S * G = 1`; every load
  `P` is carried by the solution `G (−P)`. If also `G * S = 1`, the solution
  is unique: the truss is **statically determinate**.
* **Mechanism certificate**: a nonzero virtual displacement `u` that
  vanishes at every restrained DOF and lengthens no member to first order.
  By virtual work, no load that does work on `u` can be equilibrated.

## Main definitions

* `Boundary.Determinate`: carries every load, with a unique equilibrium
  state.
* `Boundary.IsMechanism u` (decidable).

## Main statements

* `Boundary.loadCarrying_of_mul_eq_one`, `Boundary.determinate_of_inverse`,
  `Boundary.Determinate.count_eq` (over a field, `m + r = d·n`).
* `Boundary.not_loadCarrying_of_mechanism` (any commutative ring);
  `Boundary.not_mechanism_of_mul_eq_one`: the certificates exclude each
  other.
* `Boundary.isMechanism_iff_vecMul`: mechanisms are exactly the left kernel
  of `S`.
* `Boundary.loadCarrying_iff_no_mechanism`, `Boundary.exists_rightInverse_iff`:
  over a field exactly one certificate exists (Fredholm alternative).
* `Boundary.determinate_iff`: over a field, determinate iff carries every load
  and `m + r = d·n`.
* `Boundary.loadCarrying_of_submatrix`: any column indexing of `S` may be
  used (e.g. `Fin m ⊕ Fin r` in the checker).

## Implementation notes

This is **first-order (infinitesimal) statics of a pin-jointed model** with
exact coordinates. It says nothing about member strength, buckling, large
displacements, or how close a stable truss is to being a mechanism.

## References

* [S. Pellegrino and C. R. Calladine, *Matrix analysis of statically and
  kinematically indeterminate frameworks*][pellegrino1986matrix]

## Tags

static determinacy, mechanism, rigidity, Fredholm alternative, certificate
-/

open Finset Matrix

namespace EngFacts

variable {n d : ℕ} {R : Type} [CommRing R]

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- Reaction field from values at the restrained DOFs (zero elsewhere). -/
def extend (ρ : B.RDOF → R) : Fin n → Fin d → R :=
  fun i k => if h : B.Restrained i k then ρ ⟨(i, k), h⟩ else 0

theorem extend_admissible (ρ : B.RDOF → R) : B.Admissible (B.extend ρ) :=
  fun i k h => by simp [extend, h]

theorem restrict_extend (ρ : B.RDOF → R) : B.restrict (B.extend ρ) = ρ := by
  funext s
  simp [restrict, extend, s.2]

/-- Admissible reactions are determined by their restrained values. -/
theorem eq_of_restrict_eq {r₁ r₂ : Fin n → Fin d → R} (h₁ : B.Admissible r₁)
    (h₂ : B.Admissible r₂) (h : B.restrict r₁ = B.restrict r₂) : r₁ = r₂ := by
  funext i k
  by_cases hk : B.Restrained i k
  · exact congrFun h ⟨(i, k), hk⟩
  · rw [h₁ i k hk, h₂ i k hk]

/-- Any solution vector of `S x = −P` is an equilibrium state. -/
theorem equilibrium_of_mulVec (x : Fin M.numElements ⊕ B.RDOF → R)
    (P : Fin n → Fin d → R) (hx : B.staticsMatrix *ᵥ x = fun p => -P p.1 p.2) :
    M.Equilibrium (x ∘ Sum.inl) P (B.extend (x ∘ Sum.inr)) := by
  intro i
  funext k
  have h1 := congrFun hx (i, k)
  have hx' : x = Sum.elim (x ∘ Sum.inl) (B.restrict (B.extend (x ∘ Sum.inr))) := by
    rw [restrict_extend, Sum.elim_comp_inl_inr]
  rw [hx', B.staticsMatrix_mulVec _ (B.extend_admissible _)] at h1
  simp only [Pi.add_apply, Pi.zero_apply]
  linear_combination h1

/-- **Stability certificate.** A right inverse of the statics matrix shows
that every nodal load can be carried. -/
theorem loadCarrying_of_mul_eq_one (G : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) R)
    (hG : B.staticsMatrix * G = 1) : B.LoadCarrying := by
  intro P
  refine ⟨_, _, B.equilibrium_of_mulVec (G *ᵥ fun p => -P p.1 p.2) P ?_,
    B.extend_admissible _⟩
  rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]

/-- A left inverse of the statics matrix makes equilibrium states unique. -/
theorem unique_of_mul_eq_one (H : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) R)
    (hH : H * B.staticsMatrix = 1) {P q₁ r₁ q₂ r₂}
    (e₁ : M.Equilibrium q₁ P r₁) (a₁ : B.Admissible r₁)
    (e₂ : M.Equilibrium q₂ P r₂) (a₂ : B.Admissible r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have v₁ := TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q₁, P, r₁⟩) ⟨e₁, a₁⟩
  have v₂ := TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q₂, P, r₂⟩) ⟨e₂, a₂⟩
  have hx : Sum.elim q₁ (B.restrict r₁) = Sum.elim q₂ (B.restrict r₂) :=
    calc Sum.elim q₁ (B.restrict r₁)
        = (H * B.staticsMatrix) *ᵥ Sum.elim q₁ (B.restrict r₁) := by rw [hH, one_mulVec]
      _ = H *ᵥ (B.staticsMatrix *ᵥ Sum.elim q₁ (B.restrict r₁)) := (mulVec_mulVec _ _ _).symm
      _ = H *ᵥ (B.staticsMatrix *ᵥ Sum.elim q₂ (B.restrict r₂)) := by rw [v₁, v₂]
      _ = (H * B.staticsMatrix) *ᵥ Sum.elim q₂ (B.restrict r₂) := mulVec_mulVec _ _ _
      _ = Sum.elim q₂ (B.restrict r₂) := by rw [hH, one_mulVec]
  refine ⟨funext fun j => congrFun hx (Sum.inl j), B.eq_of_restrict_eq a₁ a₂ ?_⟩
  exact funext fun s => congrFun hx (Sum.inr s)

/-- **Static determinacy**: every load has exactly one equilibrium state
(force densities and admissible reactions). -/
def Determinate : Prop :=
  B.LoadCarrying ∧
    ∀ P q₁ r₁ q₂ r₂, M.Equilibrium q₁ P r₁ → B.Admissible r₁ →
      M.Equilibrium q₂ P r₂ → B.Admissible r₂ → q₁ = q₂ ∧ r₁ = r₂

/-- **Determinacy certificate.** A two-sided inverse of the statics matrix. -/
theorem determinate_of_inverse (G : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) R)
    (h₁ : B.staticsMatrix * G = 1) (h₂ : G * B.staticsMatrix = 1) : B.Determinate :=
  ⟨B.loadCarrying_of_mul_eq_one G h₁,
    fun _ _ _ _ _ e₁ a₁ e₂ a₂ => B.unique_of_mul_eq_one G h₂ e₁ a₁ e₂ a₂⟩

/-- `u` is an **infinitesimal mechanism**: it vanishes at every restrained DOF
and no member changes length to first order. -/
def IsMechanism (u : Fin n → Fin d → R) : Prop :=
  (∀ i k, B.Restrained i k → u i k = 0) ∧ ∀ j, M.elongation u (M.elem j) = 0

instance [DecidableEq R] (u : Fin n → Fin d → R) : Decidable (B.IsMechanism u) :=
  by unfold IsMechanism; infer_instance

/-- Loads in equilibrium do no work on a mechanism. -/
theorem work_eq_zero_of_mechanism {u : Fin n → Fin d → R} (hu : B.IsMechanism u)
    {q P r} (he : M.Equilibrium q P r) (ha : B.Admissible r) :
    ∑ i, ∑ k, P i k * u i k = 0 := by
  have hw := he.external_work u
  simp only [hu.2, mul_zero, Finset.sum_const_zero] at hw
  have hr : ∀ i k, r i k * u i k = 0 := fun i k => by
    by_cases h : B.Restrained i k
    · rw [hu.1 i k h, mul_zero]
    · rw [ha i k h, zero_mul]
  simpa [add_mul, Finset.sum_add_distrib, hr] using hw

/-- **Mechanism certificate.** If `u` is a mechanism with `u i k ≠ 0`, a unit
load at DOF `(i, k)` cannot be equilibrated. -/
theorem exists_unbalanced_load_of_mechanism {u : Fin n → Fin d → R}
    (hu : B.IsMechanism u) (hne : u ≠ 0) :
    ∃ P : Fin n → Fin d → R, ∀ q r, ¬ (M.Equilibrium q P r ∧ B.Admissible r) := by
  obtain ⟨i, k, hik⟩ : ∃ i k, u i k ≠ 0 := by
    by_contra hc
    exact hne (funext fun i => funext fun k => by
      by_contra h
      exact hc ⟨i, k, h⟩)
  refine ⟨fun i' k' => if i' = i ∧ k' = k then 1 else 0, fun q r ⟨he, ha⟩ => hik ?_⟩
  have hw := B.work_eq_zero_of_mechanism hu he ha
  rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)] at hw
  simpa using hw

theorem not_loadCarrying_of_mechanism {u : Fin n → Fin d → R}
    (hu : B.IsMechanism u) (hne : u ≠ 0) : ¬ B.LoadCarrying := fun h => by
  obtain ⟨P, hP⟩ := B.exists_unbalanced_load_of_mechanism hu hne
  obtain ⟨q, r, he, ha⟩ := h P
  exact hP q r ⟨he, ha⟩

/-- The two certificates are mutually exclusive. -/
theorem not_mechanism_of_mul_eq_one (G : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) R)
    (hG : B.staticsMatrix * G = 1) {u : Fin n → Fin d → R} (hu : B.IsMechanism u) : u = 0 := by
  by_contra hne
  exact B.not_loadCarrying_of_mechanism hu hne (B.loadCarrying_of_mul_eq_one G hG)

end Boundary

namespace Mesh

/-- With zero force densities, member forces vanish. -/
theorem internal_zero (M : Mesh n d R) (i : Fin n) : M.internal 0 i = 0 := by
  funext k
  simp [internal_apply, contrib]

end Mesh

namespace Boundary

variable {K : Type} [Field K] {M : Mesh n d K} {B : Boundary M}

/-- Over a field, a statically determinate truss satisfies Maxwell's count
with equality: `m + r = d · n`. -/
theorem Determinate.count_eq (h : B.Determinate) :
    M.numElements + B.numRestraints = d * n := by
  have hinj : Function.Injective B.staticsMatrix.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e₁ := B.equilibrium_of_mulVec x 0 (by
      funext p
      have := congrFun hx p
      simpa using this)
    have e₂ : M.Equilibrium 0 0 0 := fun i => by simp [M.internal_zero]
    obtain ⟨hq, hr⟩ := h.2 0 _ _ 0 0 e₁ (B.extend_admissible _) e₂ (fun _ _ _ => rfl)
    funext s
    cases s with
    | inl j => exact congrFun hq j
    | inr s =>
      have := congrFun (congrArg B.restrict hr) s
      rw [restrict_extend] at this
      simpa [restrict] using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, card_RDOF] at hle
  have hge := B.maxwellCount_of_loadCarrying h.1
  unfold MaxwellCount at hge
  rw [Nat.mul_comm] at hle
  omega

end Boundary

/-! ## Completeness: the Fredholm alternative -/

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- Element columns of `uᵀ S` are minus the elongations of `u`. -/
theorem vecMul_staticsMatrix_inl (u : Fin n × Fin d → R) (j : Fin M.numElements) :
    (u ᵥ* B.staticsMatrix) (Sum.inl j) = -M.elongation (fun i k => u (i, k)) (M.elem j) := by
  have hw := M.work_contrib (M.elem j) 1 (fun i k => u (i, k))
  rw [one_mul] at hw
  rw [← hw]
  simp only [vecMul, dotProduct, staticsMatrix, Matrix.fromCols_apply_inl, Mesh.eqMatrix,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Reaction columns of `uᵀ S` read off `u` at the restrained DOF. -/
theorem vecMul_staticsMatrix_inr (u : Fin n × Fin d → R) (s : B.RDOF) :
    (u ᵥ* B.staticsMatrix) (Sum.inr s) = u s.1 := by
  simp [vecMul, dotProduct, staticsMatrix, reactMatrix]

/-- Mechanisms are exactly the (unflattened) vectors of the left kernel of `S`. -/
theorem isMechanism_iff_vecMul (u : Fin n × Fin d → R) :
    B.IsMechanism (fun i k => u (i, k)) ↔ u ᵥ* B.staticsMatrix = 0 := by
  constructor
  · rintro ⟨hfix, hel⟩
    funext c
    cases c with
    | inl j => rw [vecMul_staticsMatrix_inl, hel j, neg_zero, Pi.zero_apply]
    | inr s => rw [vecMul_staticsMatrix_inr, Pi.zero_apply]; exact hfix _ _ s.2
  · intro h
    refine ⟨fun i k hik => ?_, fun j => ?_⟩
    · have := congrFun h (Sum.inr ⟨(i, k), hik⟩)
      rwa [vecMul_staticsMatrix_inr] at this
    · have := congrFun h (Sum.inl j)
      rw [vecMul_staticsMatrix_inl, Pi.zero_apply] at this
      exact neg_eq_zero.mp this

/-- A truss that carries every load has a right inverse (over any commutative
ring): solve for each unit load. -/
theorem exists_rightInverse_of_loadCarrying (h : B.LoadCarrying) :
    ∃ G : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) R, B.staticsMatrix * G = 1 := by
  have hs : ∀ p : Fin n × Fin d, ∃ x, B.staticsMatrix *ᵥ x = Pi.single p 1 := by
    intro p
    obtain ⟨q, r, he, ha⟩ := h fun i k => -((Pi.single p (1 : R) : Fin n × Fin d → R) (i, k))
    refine ⟨Sum.elim q (B.restrict r), ?_⟩
    rw [TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q, _, r⟩) ⟨he, ha⟩]
    funext p'
    simp
  choose X hX using hs
  refine ⟨Matrix.of fun x p => X p x, ?_⟩
  ext p' p
  calc (B.staticsMatrix * Matrix.of fun x p => X p x) p' p
      = (B.staticsMatrix *ᵥ X p) p' := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = (Pi.single p (1 : R) : Fin n × Fin d → R) p' := by rw [hX]
    _ = (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) R) p' p := by
      simp [Pi.single_apply, Matrix.one_apply]

/-- Multiplying by `S` with columns selected through `f` is multiplying by `S`
after summing the coefficients of each column. -/
theorem submatrix_mulVec {ι : Type} [Fintype ι] (f : ι → Fin M.numElements ⊕ B.RDOF)
    (x : ι → R) :
    B.staticsMatrix.submatrix id f *ᵥ x =
      B.staticsMatrix *ᵥ fun c => ∑ i, if f i = c then x i else 0 := by
  funext a
  simp only [mulVec, dotProduct, submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- **Stability certificate, reindexed.** A right inverse of any column
selection of `S` (for example, columns indexed by `Fin m ⊕ Fin r` instead of
`Fin m ⊕ RDOF`) also proves that every load is carried. Used by the fast
checker. -/
theorem loadCarrying_of_submatrix {ι : Type} [Fintype ι] (f : ι → Fin M.numElements ⊕ B.RDOF)
    (G : Matrix ι (Fin n × Fin d) R) (hG : B.staticsMatrix.submatrix id f * G = 1) :
    B.LoadCarrying := by
  intro P
  let x := G *ᵥ fun p => -P p.1 p.2
  refine ⟨_, _, B.equilibrium_of_mulVec (fun c => ∑ i, if f i = c then x i else 0) P ?_,
    B.extend_admissible _⟩
  rw [← submatrix_mulVec, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]

end Boundary

namespace Boundary

variable {K : Type} [Field K] {M : Mesh n d K} (B : Boundary M)

theorem mulVecLin_surjective (h : B.LoadCarrying) :
    Function.Surjective B.staticsMatrix.mulVecLin := by
  intro y
  obtain ⟨q, r, heq, hr⟩ := h fun i k => -y (i, k)
  refine ⟨Sum.elim q (B.restrict r), ?_⟩
  rw [Matrix.mulVecLin_apply,
    TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q, _, r⟩) ⟨heq, hr⟩]
  funext p
  simp

/-- **Completeness of mechanism certificates** (over a field). If a truss
cannot carry every load, a nonzero mechanism exists. -/
theorem exists_mechanism_of_not_loadCarrying (h : ¬ B.LoadCarrying) :
    ∃ u, B.IsMechanism u ∧ u ≠ 0 := by
  have hns : ¬ Function.Surjective B.staticsMatrix.mulVecLin := by
    intro hs
    apply h
    intro P
    obtain ⟨x, hx⟩ := hs fun p => -P p.1 p.2
    rw [Matrix.mulVecLin_apply] at hx
    exact ⟨_, _, B.equilibrium_of_mulVec x P hx, B.extend_admissible _⟩
  have hlt : LinearMap.range B.staticsMatrix.mulVecLin < ⊤ :=
    lt_top_iff_ne_top.2 fun he => hns (LinearMap.range_eq_top.1 he)
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  let u : Fin n × Fin d → K := fun p => φ (Pi.single p 1)
  have hφu : ∀ y, φ y = u ⬝ᵥ y := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    simp only [dotProduct, u]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : Pi.single p (y p) = y p • (Pi.single p (1 : K) : Fin n × Fin d → K) := by
      ext q
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hvec : u ᵥ* B.staticsMatrix = 0 := by
    funext c
    have h1 : φ (B.staticsMatrix.mulVecLin (Pi.single c 1)) = 0 := by
      have hm : φ (B.staticsMatrix.mulVecLin (Pi.single c 1)) ∈
          (LinearMap.range B.staticsMatrix.mulVecLin).map φ :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      rw [hmap] at hm
      simpa using hm
    rw [hφu, Matrix.mulVecLin_apply, dotProduct_mulVec, dotProduct_single, mul_one] at h1
    simpa using h1
  refine ⟨fun i k => u (i, k), (B.isMechanism_iff_vecMul u).2 hvec, fun hu => hφ ?_⟩
  ext y
  have hu' : u = 0 := funext fun p => congrFun (congrFun hu p.1) p.2
  simp [hφu, hu']

/-- **Stability alternative** (over a field): a truss carries every load iff
it has no nonzero mechanism. Exactly one of the two certificates exists. -/
theorem loadCarrying_iff_no_mechanism :
    B.LoadCarrying ↔ ∀ u, B.IsMechanism u → u = 0 := by
  constructor
  · intro h u hu
    by_contra hne
    exact B.not_loadCarrying_of_mechanism hu hne h
  · intro h
    by_contra hc
    obtain ⟨u, hu, hne⟩ := B.exists_mechanism_of_not_loadCarrying hc
    exact hne (h u hu)

/-- A right inverse exists iff the truss carries every load. -/
theorem exists_rightInverse_iff :
    (∃ G : Matrix (Fin M.numElements ⊕ B.RDOF) (Fin n × Fin d) K, B.staticsMatrix * G = 1) ↔
      B.LoadCarrying :=
  ⟨fun ⟨G, hG⟩ => B.loadCarrying_of_mul_eq_one G hG, B.exists_rightInverse_of_loadCarrying⟩

/-- **Determinacy from the count** (over a field): a truss that carries every
load and has exactly `m + r = d · n` unknowns is statically determinate. -/
theorem determinate_of_loadCarrying_of_count (h : B.LoadCarrying)
    (hc : M.numElements + B.numRestraints = d * n) : B.Determinate := by
  have hinj : Function.Injective B.staticsMatrix.mulVecLin := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
      (B.mulVecLin_surjective h)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, card_RDOF]
    rw [hc, Nat.mul_comm]
  refine ⟨h, fun P q₁ r₁ q₂ r₂ e₁ a₁ e₂ a₂ => ?_⟩
  have v₁ := TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q₁, P, r₁⟩) ⟨e₁, a₁⟩
  have v₂ := TrussSolution.Valid.staticsMatrix_mulVec (S := ⟨q₂, P, r₂⟩) ⟨e₂, a₂⟩
  have hx : Sum.elim q₁ (B.restrict r₁) = Sum.elim q₂ (B.restrict r₂) :=
    hinj (by simp only [Matrix.mulVecLin_apply]; rw [v₁, v₂])
  refine ⟨funext fun j => congrFun hx (Sum.inl j), B.eq_of_restrict_eq a₁ a₂ ?_⟩
  exact funext fun s => congrFun hx (Sum.inr s)

/-- Static determinacy, characterised: carries every load, and `m + r = d · n`. -/
theorem determinate_iff :
    B.Determinate ↔ B.LoadCarrying ∧ M.numElements + B.numRestraints = d * n :=
  ⟨fun h => ⟨h.1, h.count_eq⟩, fun h => B.determinate_of_loadCarrying_of_count h.1 h.2⟩

end Boundary

end EngFacts
