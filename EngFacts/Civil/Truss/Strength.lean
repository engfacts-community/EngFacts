/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.Order
import EngFacts.Civil.Truss.Equilibrium

/-!
# Member strength and Euler buckling checks

A valid truss state (`TrussSolution.Valid`) says the structure is in
equilibrium; it does not say that the members can carry their forces. This
module adds the two checks a designer makes for every pin-jointed member:

* **strength**: `|N| ≤ A · σ_allow` (axial stress within the allowable
  stress, which already includes the material safety factor);
* **Euler buckling** of members in compression, pin-ended (effective length
  factor `1`), with a safety factor `γ ≥ 1`: `|N| ≤ π² E I / (γ L²)`.

The axial force of member `e` is `N = q_e · L_e` with `L_e = √(ℓ²_e)`, where
`ℓ²_e = Mesh.sqLength e`. Square roots and `π` are irrational, so the
checkable conditions (`StrengthOK`, `BucklingOK`) are stated without them:
`q² ℓ² ≤ (A σ)²` and `γ² q² ℓ⁶ ≤ (c E I)²` with the rational constant
`c = piSqLower = 9.869 ≤ π²`, which makes the exact buckling check slightly
conservative. Both are decidable over `ℚ`; the theorems then give the real
statements with `√` and `π`.

## Main definitions

* `MemberProps K`: area `A`, allowable stress `σ_allow`, Young's modulus `E`,
  second moment of area `I` (about the weak axis).
* `piSqLower`: the rational lower bound `9869 / 1000` for `π²`.
* `Mesh.StrengthOK`, `Mesh.BucklingOK`, `TrussSolution.DesignOK` (decidable).

## Main statements

* `piSqLower_le`: `9.869 ≤ π²` (from `Real.pi_gt_d4`).
* `Mesh.abs_axialForce_le_of_strengthOK`: `|q √ℓ²| ≤ A σ_allow` over `ℝ`.
* `Mesh.abs_axialForce_le_of_bucklingOK`: for a member in compression,
  `|q √ℓ²| ≤ π² E I / (γ ℓ²)` over `ℝ`.
* `TrussSolution.DesignOK.strength`, `TrussSolution.DesignOK.buckling`: the
  same for every member of a checked design.

## Implementation notes

Scope, stated plainly: linear-elastic, pin-ended members with axial forces
only; Euler (elastic) buckling about the axis given by `I`, effective length
equal to the member length. **Not covered**: inelastic buckling (short and
intermediate columns, where the Euler load overestimates capacity),
imperfections and residual stresses, lateral-torsional and local buckling,
connection design, self-weight and bending of members, out-of-plane
buckling of the whole truss, fatigue, dynamic loads, and the partial
factors of any design code. Allowable stresses and `γ` are inputs: choosing
them is the engineer's responsibility. Units must be coherent (e.g. N, m,
Pa, m², m⁴).

## References

* [L. Euler, *Methodus inveniendi lineas curvas*][euler1744]

## Tags

strength, buckling, Euler load, member check, truss design
-/

open Finset

namespace EngFacts

/-- Section and material properties of a truss member. -/
structure MemberProps (K : Type) where
  /-- Cross-section area `A`. -/
  area : K
  /-- Allowable axial stress `σ_allow` (material safety factor included). -/
  allowStress : K
  /-- Young's modulus `E`. -/
  young : K
  /-- Second moment of area `I` about the buckling (weak) axis. -/
  inertia : K

/-- Rational lower bound for `π²` used in buckling checks: `9.869`. -/
def piSqLower : ℚ := 9869 / 1000

/-- `9.869 ≤ π²`, so buckling checks with `piSqLower` are conservative. -/
theorem piSqLower_le : ((piSqLower : ℚ) : ℝ) ≤ Real.pi ^ 2 := by
  have h := Real.pi_gt_d4
  have h0 : (0 : ℝ) ≤ 3.1415 := by norm_num
  have : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ h0 h.le 2
  simp only [piSqLower]
  push_cast
  nlinarith

namespace Mesh

variable {n d : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strength check** of a member with force density `q`:
`q² ℓ² ≤ (A σ_allow)²`, i.e. `|N| ≤ A σ_allow` with `N = q ℓ`. -/
def StrengthOK (M : Mesh n d K) (p : MemberProps K) (e : Edge n) (q : K) : Prop :=
  0 ≤ p.area * p.allowStress ∧ q ^ 2 * M.sqLength e ≤ (p.area * p.allowStress) ^ 2

/-- **Euler buckling check** of a member in compression (`q < 0`), with
safety factor `γ`: `γ² q² ℓ⁶ ≤ (c E I)²`, `c = piSqLower`. -/
def BucklingOK (M : Mesh n d K) (p : MemberProps K) (γ : K) (e : Edge n) (q : K) : Prop :=
  q < 0 → 0 < γ ∧ 0 ≤ p.young * p.inertia ∧
    γ ^ 2 * q ^ 2 * M.sqLength e ^ 3 ≤ ((piSqLower : K) * p.young * p.inertia) ^ 2

instance (M : Mesh n d K) (p : MemberProps K) (e : Edge n) (q : K) :
    Decidable (M.StrengthOK p e q) := by
  unfold StrengthOK; infer_instance

instance (M : Mesh n d K) (p : MemberProps K) (γ : K) (e : Edge n) (q : K) :
    Decidable (M.BucklingOK p γ e q) := by
  unfold BucklingOK; infer_instance

variable (M : Mesh n d ℚ)

/-- **Strength**: if the check holds over `ℚ`, the axial force
`N = q √ℓ²` satisfies `|N| ≤ A σ_allow` over `ℝ`. -/
theorem abs_axialForce_le_of_strengthOK {p : MemberProps ℚ} {e : Edge n} {q : ℚ}
    (h : M.StrengthOK p e q) :
    |(q : ℝ) * Real.sqrt (M.sqLength e)| ≤ ((p.area * p.allowStress : ℚ) : ℝ) := by
  have hs : (0 : ℝ) ≤ (M.sqLength e : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun k _ => sq_nonneg (M.delta e k))
  refine abs_le_of_sq_le_sq ?_ (by exact_mod_cast h.1)
  rw [mul_pow, Real.sq_sqrt hs]
  exact_mod_cast h.2

/-- **Euler buckling**: if the check holds over `ℚ` and the member is in
compression, `|N| ≤ π² E I / (γ ℓ²)` over `ℝ` (with `ℓ² > 0`). -/
theorem abs_axialForce_le_of_bucklingOK {p : MemberProps ℚ} {γ : ℚ} {e : Edge n} {q : ℚ}
    (h : M.BucklingOK p γ e q) (hq : q < 0) (hl : 0 < M.sqLength e) :
    |(q : ℝ) * Real.sqrt (M.sqLength e)| ≤
      Real.pi ^ 2 * (p.young * p.inertia : ℚ) / ((γ : ℝ) * (M.sqLength e : ℝ)) := by
  obtain ⟨hγ, hEI, hb⟩ := h hq
  set s : ℝ := ((M.sqLength e : ℚ) : ℝ) with hs_def
  set L := Real.sqrt s
  set C : ℚ := piSqLower * p.young * p.inertia
  have hs : 0 < s := by rw [hs_def]; exact_mod_cast hl
  have hL : 0 ≤ L := Real.sqrt_nonneg s
  have hLs : L ^ 2 = s := Real.sq_sqrt hs.le
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hEI' : (0 : ℝ) ≤ ((p.young * p.inertia : ℚ) : ℝ) := by exact_mod_cast hEI
  have hC : (0 : ℝ) ≤ (C : ℝ) := by
    have : (0 : ℚ) ≤ C := by
      simp only [C, mul_assoc]; exact mul_nonneg (by norm_num [piSqLower]) hEI
    exact_mod_cast this
  -- `γ |q| L ℓ² ≤ c E I`, by squaring
  have hsq : ((γ : ℝ) * |(q : ℝ)| * L * s) ^ 2 ≤ (C : ℝ) ^ 2 := by
    have e1 : ((γ : ℝ) * |(q : ℝ)| * L * s) ^ 2 =
        ((γ ^ 2 * q ^ 2 * M.sqLength e ^ 3 : ℚ) : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, hLs]
      push_cast [hs_def]
      ring
    rw [e1]
    exact_mod_cast hb
  have key : (γ : ℝ) * |(q : ℝ)| * L * s ≤ C :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq hC)
  have hpi : (C : ℝ) ≤ Real.pi ^ 2 * ((p.young * p.inertia : ℚ) : ℝ) := by
    have : (C : ℝ) = ((piSqLower : ℚ) : ℝ) * ((p.young * p.inertia : ℚ) : ℝ) := by
      simp only [C]; push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right piSqLower_le hEI'
  rw [abs_mul, abs_of_nonneg hL, le_div_iff₀ (mul_pos hγ' hs)]
  nlinarith [abs_nonneg (q : ℝ)]

end Mesh

namespace TrussSolution

variable {n d : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {M : Mesh n d K} {B : Boundary M}

/-- **Design check** of a truss state: every member passes the strength
check and, if compressed, the Euler buckling check with safety factor `γ`. -/
def DesignOK (S : TrussSolution B) (props : Fin M.numElements → MemberProps K) (γ : K) :
    Prop :=
  ∀ j, M.StrengthOK (props j) (M.elem j) (S.q j) ∧
    M.BucklingOK (props j) γ (M.elem j) (S.q j)

instance (S : TrussSolution B) (props : Fin M.numElements → MemberProps K)
    (γ : K) : Decidable (S.DesignOK props γ) := by
  unfold DesignOK; infer_instance

end TrussSolution

/-- Strength of every member of a checked design (axial force `q √ℓ²`). -/
theorem TrussSolution.DesignOK.strength {n d : ℕ} {M : Mesh n d ℚ} {B : Boundary M}
    {S : TrussSolution B} {props : Fin M.numElements → MemberProps ℚ} {γ : ℚ}
    (h : S.DesignOK props γ) (j : Fin M.numElements) :
    |(S.q j : ℝ) * Real.sqrt (M.sqLength (M.elem j))| ≤
      (((props j).area * (props j).allowStress : ℚ) : ℝ) :=
  M.abs_axialForce_le_of_strengthOK (h j).1

/-- Euler buckling of every compressed member of a checked design. -/
theorem TrussSolution.DesignOK.buckling {n d : ℕ} {M : Mesh n d ℚ} {B : Boundary M}
    {S : TrussSolution B} {props : Fin M.numElements → MemberProps ℚ} {γ : ℚ}
    (h : S.DesignOK props γ) (j : Fin M.numElements) (hq : S.q j < 0) :
    |(S.q j : ℝ) * Real.sqrt (M.sqLength (M.elem j))| ≤
      Real.pi ^ 2 * (((props j).young * (props j).inertia : ℚ) : ℝ) /
        ((γ : ℝ) * (M.sqLength (M.elem j) : ℝ)) :=
  M.abs_axialForce_le_of_bucklingOK (h j).2 hq (M.sqLength_pos (List.get_mem _ _))

end EngFacts
