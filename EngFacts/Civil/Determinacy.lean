import EngFacts.Civil.Statics

/-!
# Stability and determinacy certificates (rank of the statics matrix)

`Civil.Statics` proves that Maxwell's count is necessary for a truss to carry
every load, but the count is not sufficient. The exact criterion is that the
statics matrix `S = [A | E]` has full row rank. This module turns both
answers into small certificates that can be checked by matrix arithmetic.

**Stability certificate.** A right inverse `G` with `S * G = 1`. Then every
load `P` is carried by the solution `G (−P)`
(`Boundary.loadCarrying_of_mul_eq_one`). If additionally `G * S = 1`, the
solution is unique: the truss is **statically determinate**
(`Boundary.determinate_of_inverse`), and over a field Maxwell's count then
holds with equality (`Boundary.Determinate.count_eq`).

**Mechanism certificate.** A nonzero virtual displacement `u` that vanishes
at every restrained DOF and does not lengthen any member to first order
(`Boundary.IsMechanism`). By the principle of virtual work, no load that does
work on `u` can be equilibrated (`Boundary.not_loadCarrying_of_mechanism`).
This holds over any commutative ring.

The two certificates exclude each other (`Boundary.not_mechanism_of_mul_eq_one`).
Over a field, exactly one of them exists (Fredholm alternative: a mechanism is
a nonzero vector in the kernel of `Sᵀ`); that completeness direction is not
needed for soundness and is not formalized here.

Scope: this is **first-order (infinitesimal) statics of a pin-jointed model**
with exact coordinates. It says nothing about member strength, buckling,
large displacements, or how close a stable truss is to being a mechanism.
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

end EngFacts
