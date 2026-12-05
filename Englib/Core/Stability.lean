/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.QuadForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stability under load: the energy criterion

A structure with stiffness matrix `K` carries a load that grows with a factor `μ`. The load
softens the structure by `μ B`, where `B` is the geometric stiffness of the reference load. The
structure is **stable at `μ`** when every small displacement `x ≠ 0` stores energy:
`xᵀ (K − μ B) x > 0` (the energy criterion). The smallest `μ` where this fails is the critical
(buckling) load factor.

The proofs need no eigenvalues. A factorisation `M = L D Lᵀ` with `L` unit lower triangular and
`D > 0` proves that `M` is positive definite; the checker computes it with exact fractions.

## Main definitions

* `Stability.PosDef M`: `xᵀ M x > 0` for every `x ≠ 0`.
* `Stability.LDLCert M L D`: `M = L D Lᵀ`, `L` unit lower triangular, `D > 0` (decidable).
* `Stability.StableAt K B μ`: `K − μ B` is positive definite.

## Main statements

* `Stability.LDLCert.posDef`: **the factorisation proves positive definiteness**.
* `Stability.stable_between`: **stable at `0` and at `λ` implies stable at every `μ` between**.
* `Stability.not_stable_of_rayleigh`: **one trial shape `x` with `xᵀ B x > 0` shows the structure is
  not stable at its Rayleigh quotient `xᵀ K x / xᵀ B x` or above**.
* `Stability.PosDef.eq_of_mulVec_eq`: **a positive definite matrix gives at most one solution**.

So the critical load factor lies between a certified `λ` and the Rayleigh quotient of any trial
shape.

## Implementation notes

`K` and `B` are any square matrices over an ordered field; symmetry is not assumed. The criterion
is the static energy criterion for conservative loads (dead loads, not follower loads). It says
nothing about imperfections, plasticity or the behaviour after buckling.

## Tags

buckling, stability, energy criterion, geometric stiffness, positive definite, LDL
-/

open Matrix Finset

namespace Englib

namespace Stability

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- `M` is positive definite: `xᵀ M x > 0` for every `x ≠ 0`. -/
def PosDef (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ x, x ≠ 0 → 0 < quadForm M x

/-- An `LDLᵀ` certificate of positive definiteness: `M = L D Lᵀ`, `L` lower triangular with ones
on its diagonal, and `D > 0`. -/
def LDLCert (M L : Matrix (Fin n) (Fin n) F) (D : Fin n → F) : Prop :=
  M = L * diagonal D * Lᵀ ∧ (∀ i, 0 < D i) ∧ (∀ i j, i < j → L i j = 0) ∧ ∀ i, L i i = 1

instance (M L : Matrix (Fin n) (Fin n) F) (D : Fin n → F) : Decidable (LDLCert M L D) := by
  haveI : ∀ i j : Fin n, Decidable (L i j = 0) := fun i j => decEq (L i j) 0
  haveI : ∀ i : Fin n, Decidable (L i i = 1) := fun i => decEq (L i i) 1
  unfold LDLCert
  infer_instance

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- A unit lower triangular matrix sends only `0` to `0` (through its transpose). -/
lemma transpose_mulVec_eq_zero {L : Matrix (Fin n) (Fin n) F} (hL : ∀ i j, i < j → L i j = 0)
    (h1 : ∀ i, L i i = 1) {x : Fin n → F} (hx : Lᵀ *ᵥ x = 0) : x = 0 := by
  have hdet : Lᵀ.det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [h1]
    · intro i j hij
      exact hL j i hij
  have hu : IsUnit Lᵀ := (isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one)
  have hinj := (mulVec_injective_iff_isUnit).2 hu
  exact hinj (hx.trans (mulVec_zero _).symm)

/-- **The factorisation proves positive definiteness.** -/
theorem LDLCert.posDef {M L : Matrix (Fin n) (Fin n) F} {D : Fin n → F} (h : LDLCert M L D) :
    PosDef M := by
  intro x hx
  rw [h.1, quadForm_ldl]
  have hnn : ∀ i ∈ univ, 0 ≤ D i * (Lᵀ *ᵥ x) i ^ 2 := fun i _ =>
    mul_nonneg (h.2.1 i).le (sq_nonneg _)
  rcases (sum_nonneg hnn).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hx
    apply transpose_mulVec_eq_zero h.2.2.1 h.2.2.2
    funext i
    have := (sum_eq_zero_iff_of_nonneg hnn).1 heq.symm i (mem_univ i)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (h.2.1 i).ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h0

/-- The structure is stable at the load factor `μ`: `K − μ B` is positive definite. -/
def StableAt (K B : Matrix (Fin n) (Fin n) F) (μ : F) : Prop := PosDef (K - μ • B)

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- `xᵀ (K − μ B) x = xᵀ K x − μ xᵀ B x`. -/
lemma quadForm_sub_smul (K B : Matrix (Fin n) (Fin n) F) (μ : F) (x : Fin n → F) :
    quadForm (K - μ • B) x = quadForm K x - μ * quadForm B x := by
  rw [quadForm_sub, quadForm_smul]

/-- **Stable at `0` and at `λ` implies stable at every load factor between.** -/
theorem stable_between {K B : Matrix (Fin n) (Fin n) F} {lam μ : F} (h0 : PosDef K)
    (hl : StableAt K B lam) (hμ0 : 0 ≤ μ) (hμl : μ ≤ lam) : StableAt K B μ := by
  intro x hx
  have a := h0 x hx
  have b := hl x hx
  rw [quadForm_sub_smul] at b ⊢
  rcases hμ0.lt_or_eq with hpos | hzero
  · -- lam * (a - μ q) = (lam - μ) a + μ (a - lam q)
    have hlam : 0 < lam := hpos.trans_le hμl
    have key : lam * (quadForm K x - μ * quadForm B x) =
        (lam - μ) * quadForm K x + μ * (quadForm K x - lam * quadForm B x) := by ring
    have : 0 < lam * (quadForm K x - μ * quadForm B x) := by
      rw [key]
      have := mul_nonneg (sub_nonneg.2 hμl) a.le
      have := mul_pos hpos b
      linarith
    exact pos_of_mul_pos_right this hlam.le
  · rw [← hzero, zero_mul, sub_zero]
    exact a

omit [IsStrictOrderedRing F] in
/-- A shape `x ≠ 0` that stores no energy at `μ` shows the structure is not stable at `μ`. -/
theorem not_stable {K B : Matrix (Fin n) (Fin n) F} {μ : F} {x : Fin n → F} (hx : x ≠ 0)
    (h : quadForm (K - μ • B) x ≤ 0) : ¬ StableAt K B μ :=
  fun hs => (hs x hx).not_ge h

/-- **Not stable at the Rayleigh quotient of a trial shape, or above.** -/
theorem not_stable_of_rayleigh {K B : Matrix (Fin n) (Fin n) F} {μ : F} {x : Fin n → F}
    (hB : 0 < quadForm B x) (hμ : quadForm K x / quadForm B x ≤ μ) : ¬ StableAt K B μ := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [quadForm] at hB
  refine not_stable hx ?_
  rw [quadForm_sub_smul]
  have := (div_le_iff₀ hB).1 hμ
  linarith

omit [IsStrictOrderedRing F] in
/-- **A positive definite matrix gives at most one solution**: if `M v = M u`, then `v = u`. So
a structure that is stable at a load level has one and only one displacement under any extra load
at that level. -/
theorem PosDef.eq_of_mulVec_eq {M : Matrix (Fin n) (Fin n) F} (h : PosDef M) {u v : Fin n → F}
    (e : M *ᵥ v = M *ᵥ u) : v = u := by
  by_contra hne
  have := h (v - u) (sub_ne_zero.2 hne)
  rw [quadForm, Matrix.mulVec_sub, e, sub_self, dotProduct_zero] at this
  exact lt_irrefl _ this

end Stability

end Englib
