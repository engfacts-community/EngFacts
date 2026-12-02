/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.Order
import EngFacts.Civil.Truss.Equilibrium

/-!
# Member strength and buckling checks under named, versioned laws

A truss member of force density `q` and length `ℓ` carries the axial force
`N = q ℓ`. This module checks `N` against a capacity given by a **named and
versioned law** chosen by the user. Every number in a law is a parameter.

## Main definitions

* `MemberProps K`: area, allowable stress, yield stress, Young's modulus,
  second moment of area.
* `BucklingLaw`: `eulerV1` (elastic) or `johnsonV1` (parabola, short columns).
* `BucklingParams K`: safety factor `γ`, effective length factor `k`, and the
  rational `piSq` used in place of `π²`.
* `BucklingLaw.capacity`: the real capacity each law stands for.
* `Mesh.StrengthOK`, `Mesh.BucklingOK`, `TrussSolution.DesignOK` (decidable).

## Main statements

* `Mesh.abs_axialForce_le_of_strengthOK`: `|N| ≤ A σ_allow` over `ℝ`.
* `Mesh.abs_axialForce_le_of_bucklingOK`: for a member in compression,
  `|N| ≤ capacity` of the chosen law over `ℝ`, provided `piSq ≤ π²`.
* `piSqCertified_le`: every `piSq ≤ piSqCertified` satisfies that proviso.

## Implementation notes

What is proved is that `N` is below the capacity **formula** of the chosen
law, nothing more. That the formula describes a real member is an engineering
assumption: both laws concern pin-jointed members with axial force only, and
Johnson's is empirical. Not covered: imperfections, residual stresses, local
and lateral-torsional buckling, connections, bending, fatigue, dynamics. No
law here is a design code. A law never changes once released: a changed
formula gets a new version. Units must be coherent.

## References

* [L. Euler, *Methodus inveniendi lineas curvas*][euler1744] (`eulerV1`)
* J. B. Johnson's parabolic column formula, tangent to Euler's curve at half
  the yield load (`johnsonV1`)

## Tags

strength, buckling, Euler load, Johnson parabola, member check, truss design
-/

open Finset

namespace EngFacts

/-- Section and material properties of a truss member. -/
structure MemberProps (K : Type) where
  /-- Cross-section area `A`. -/
  area : K
  /-- Allowable axial stress `σ_allow` (material safety factor included). -/
  allowStress : K
  /-- Yield stress `σ_y` (no safety factor); used by `BucklingLaw.johnsonV1`. -/
  yieldStress : K
  /-- Young's modulus `E`. -/
  young : K
  /-- Second moment of area `I` about the buckling (weak) axis. -/
  inertia : K

/-- A named, versioned buckling law. The version is part of the law. -/
inductive BucklingLaw where
  /-- Euler's elastic load, version 1: `π² E I / (γ (k ℓ)²)`. -/
  | eulerV1
  /-- Johnson's parabola, version 1: `A σ_y (1 − A σ_y (k ℓ)² / (4 π² E I)) / γ`,
  only where `A σ_y (k ℓ)² ≤ 2 π² E I`. -/
  | johnsonV1
  deriving DecidableEq, Repr

/-- The name of a law, as written in certificates. -/
def BucklingLaw.name : BucklingLaw → String
  | eulerV1 => "euler"
  | johnsonV1 => "johnson-parabola"

/-- The version of a law, as written in certificates. -/
def BucklingLaw.version : BucklingLaw → Nat
  | eulerV1 => 1
  | johnsonV1 => 1

/-- Every available law. -/
def BucklingLaw.all : List BucklingLaw := [eulerV1, johnsonV1]

/-- Find a law by exact name and version. -/
def BucklingLaw.find? (name : String) (version : Nat) : Option BucklingLaw :=
  all.find? fun l => l.name == name && l.version == version

/-- Parameters of a buckling check. -/
structure BucklingParams (K : Type) where
  /-- Safety factor `γ` on the law's load. -/
  factor : K
  /-- Effective length factor `k` (`1` for pinned ends): effective length `k ℓ`. -/
  lengthFactor : K
  /-- Rational used in place of `π²`; safe when at most `π²`. -/
  piSq : K

/-- The largest value of `piSq` the certificate checker accepts: the square of
the first 20 decimals of `π` (Mathlib's `Real.pi_gt_d20`). -/
def piSqCertified : ℚ := (314159265358979323846 / 100000000000000000000) ^ 2

/-- Any `c ≤ piSqCertified` is at most `π²`. -/
theorem piSqCertified_le {c : ℚ} (hc : c ≤ piSqCertified) : (c : ℝ) ≤ Real.pi ^ 2 := by
  have h : (314159265358979323846 / 100000000000000000000 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have h2 : ((piSqCertified : ℚ) : ℝ) ≤ Real.pi ^ 2 := by
    simp only [piSqCertified]
    push_cast
    exact pow_le_pow_left₀ (by norm_num) h 2
  exact le_trans (by exact_mod_cast hc) h2

/-- **The real capacity each law stands for**, for squared length `s = ℓ²`. -/
noncomputable def BucklingLaw.capacity (law : BucklingLaw) (p : MemberProps ℚ)
    (b : BucklingParams ℚ) (s : ℝ) : ℝ :=
  let EI : ℝ := (p.young * p.inertia : ℚ)
  let Ny : ℝ := (p.area * p.yieldStress : ℚ)
  match law with
  | .eulerV1 => Real.pi ^ 2 * EI / (b.factor * (b.lengthFactor ^ 2 * s))
  | .johnsonV1 => Ny * (1 - Ny * (b.lengthFactor ^ 2 * s) / (4 * Real.pi ^ 2 * EI)) / b.factor

namespace Mesh

variable {n d : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strength check** of a member with force density `q`:
`q² ℓ² ≤ (A σ_allow)²`, i.e. `|N| ≤ A σ_allow` with `N = q ℓ`. -/
def StrengthOK (M : Mesh n d K) (p : MemberProps K) (e : Edge n) (q : K) : Prop :=
  0 ≤ p.area * p.allowStress ∧ q ^ 2 * M.sqLength e ≤ (p.area * p.allowStress) ^ 2

/-- **Buckling check** under `law`, for a member in compression (`q < 0`),
written without square roots. Tension members pass. -/
def BucklingOK (M : Mesh n d K) (law : BucklingLaw) (p : MemberProps K) (b : BucklingParams K)
    (e : Edge n) (q : K) : Prop :=
  q < 0 → 0 < b.factor ∧ 0 < b.lengthFactor ∧ 0 < b.piSq ∧ 0 < p.young * p.inertia ∧
    match law with
    | .eulerV1 =>
      b.factor ^ 2 * (q ^ 2 * M.sqLength e) * (b.lengthFactor ^ 2 * M.sqLength e) ^ 2 ≤
        (b.piSq * (p.young * p.inertia)) ^ 2
    | .johnsonV1 =>
      0 < p.area * p.yieldStress ∧
      p.area * p.yieldStress * (b.lengthFactor ^ 2 * M.sqLength e) ≤
        2 * b.piSq * (p.young * p.inertia) ∧
      b.factor ^ 2 * (q ^ 2 * M.sqLength e) ≤
        (p.area * p.yieldStress * (1 - p.area * p.yieldStress *
          (b.lengthFactor ^ 2 * M.sqLength e) / (4 * b.piSq * (p.young * p.inertia)))) ^ 2

instance (M : Mesh n d K) (p : MemberProps K) (e : Edge n) (q : K) :
    Decidable (M.StrengthOK p e q) := by
  unfold StrengthOK; infer_instance

instance (M : Mesh n d K) (law : BucklingLaw) (p : MemberProps K) (b : BucklingParams K)
    (e : Edge n) (q : K) : Decidable (M.BucklingOK law p b e q) := by
  cases law <;> unfold BucklingOK <;> infer_instance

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

/-- **Buckling**: if the check holds over `ℚ` with `piSq ≤ π²` and the member
is in compression, `|N| ≤ law.capacity` over `ℝ`. -/
theorem abs_axialForce_le_of_bucklingOK {law : BucklingLaw} {p : MemberProps ℚ}
    {b : BucklingParams ℚ} {e : Edge n} {q : ℚ} (h : M.BucklingOK law p b e q)
    (hpi : (b.piSq : ℝ) ≤ Real.pi ^ 2) (hq : q < 0) (hl : 0 < M.sqLength e) :
    |(q : ℝ) * Real.sqrt (M.sqLength e)| ≤ law.capacity p b (M.sqLength e) := by
  obtain ⟨hγ, hk, hc, hEI, hb⟩ := h hq
  have hs : (0 : ℝ) < (M.sqLength e : ℝ) := by exact_mod_cast hl
  have hγ' : (0 : ℝ) < b.factor := by exact_mod_cast hγ
  have hk' : (0 : ℝ) < b.lengthFactor := by exact_mod_cast hk
  have hc' : (0 : ℝ) < b.piSq := by exact_mod_cast hc
  have hEI' : (0 : ℝ) < ((p.young * p.inertia : ℚ) : ℝ) := by exact_mod_cast hEI
  have hN : ((q : ℝ) * Real.sqrt (M.sqLength e)) ^ 2 = (q : ℝ) ^ 2 * M.sqLength e := by
    rw [mul_pow, Real.sq_sqrt hs.le]
  set N : ℝ := (q : ℝ) * Real.sqrt (M.sqLength e)
  set EI : ℝ := ((p.young * p.inertia : ℚ) : ℝ) with hEIdef
  set Ny : ℝ := ((p.area * p.yieldStress : ℚ) : ℝ) with hNydef
  cases law with
  | eulerV1 =>
    have hb' : (b.factor : ℝ) ^ 2 * ((q : ℝ) ^ 2 * M.sqLength e) *
        ((b.lengthFactor : ℝ) ^ 2 * M.sqLength e) ^ 2 ≤ (b.piSq * EI) ^ 2 := by
      rw [hEIdef]; exact_mod_cast hb
    have hT : (0 : ℝ) < (b.lengthFactor : ℝ) ^ 2 * M.sqLength e := by positivity
    have hsq : ((b.factor : ℝ) * |N| * ((b.lengthFactor : ℝ) ^ 2 * M.sqLength e)) ^ 2 ≤
        (b.piSq * EI) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, hN]; exact hb'
    have key := le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq (by positivity))
    have hm : (b.piSq : ℝ) * EI ≤ Real.pi ^ 2 * EI := mul_le_mul_of_nonneg_right hpi hEI'.le
    change |N| ≤ Real.pi ^ 2 * EI / (b.factor * ((b.lengthFactor : ℝ) ^ 2 * M.sqLength e))
    rw [le_div_iff₀ (mul_pos hγ' hT)]
    linarith
  | johnsonV1 =>
    obtain ⟨hNy, hrange, hb⟩ := hb
    have hNy' : (0 : ℝ) < Ny := by rw [hNydef]; exact_mod_cast hNy
    set T : ℝ := (b.lengthFactor : ℝ) ^ 2 * M.sqLength e with hT
    have hT0 : 0 < T := by positivity
    have hr' : Ny * T ≤ 2 * b.piSq * EI := by
      rw [hNydef, hT, hEIdef]; exact_mod_cast hrange
    have hb' : (b.factor : ℝ) ^ 2 * ((q : ℝ) ^ 2 * M.sqLength e) ≤
        (Ny * (1 - Ny * T / (4 * b.piSq * EI))) ^ 2 := by
      rw [hNydef, hT, hEIdef]; exact_mod_cast hb
    have hfrac : Ny * T / (4 * b.piSq * EI) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_pos hc' hEI']
    have hsq : ((b.factor : ℝ) * |N|) ^ 2 ≤ (Ny * (1 - Ny * T / (4 * b.piSq * EI))) ^ 2 := by
      rw [mul_pow, sq_abs, hN]; exact hb'
    have key := le_trans (le_abs_self _)
      (abs_le_of_sq_le_sq hsq (mul_nonneg hNy'.le (by linarith)))
    have hmono : Ny * T / (4 * Real.pi ^ 2 * EI) ≤ Ny * T / (4 * b.piSq * EI) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hpi hEI'.le]
    change |N| ≤ Ny * (1 - Ny * T / (4 * Real.pi ^ 2 * EI)) / b.factor
    rw [le_div_iff₀ hγ']
    nlinarith [mul_le_mul_of_nonneg_left hmono hNy'.le]

end Mesh

namespace TrussSolution

variable {n d : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {M : Mesh n d K} {B : Boundary M}

/-- **Design check** of a truss state: every member passes the strength
check and, if compressed, the buckling check of `law` with parameters `b`. -/
def DesignOK (S : TrussSolution B) (law : BucklingLaw)
    (props : Fin M.numElements → MemberProps K) (b : BucklingParams K) : Prop :=
  ∀ j, M.StrengthOK (props j) (M.elem j) (S.q j) ∧
    M.BucklingOK law (props j) b (M.elem j) (S.q j)

instance (S : TrussSolution B) (law : BucklingLaw) (props : Fin M.numElements → MemberProps K)
    (b : BucklingParams K) : Decidable (S.DesignOK law props b) := by
  unfold DesignOK; infer_instance

end TrussSolution

/-- Strength of every member of a checked design (axial force `q √ℓ²`). -/
theorem TrussSolution.DesignOK.strength {n d : ℕ} {M : Mesh n d ℚ} {B : Boundary M}
    {S : TrussSolution B} {law : BucklingLaw} {props : Fin M.numElements → MemberProps ℚ}
    {b : BucklingParams ℚ} (h : S.DesignOK law props b) (j : Fin M.numElements) :
    |(S.q j : ℝ) * Real.sqrt (M.sqLength (M.elem j))| ≤
      (((props j).area * (props j).allowStress : ℚ) : ℝ) :=
  M.abs_axialForce_le_of_strengthOK (h j).1

/-- Every compressed member of a checked design is below the capacity of `law`. -/
theorem TrussSolution.DesignOK.buckling {n d : ℕ} {M : Mesh n d ℚ} {B : Boundary M}
    {S : TrussSolution B} {law : BucklingLaw} {props : Fin M.numElements → MemberProps ℚ}
    {b : BucklingParams ℚ} (h : S.DesignOK law props b) (hpi : (b.piSq : ℝ) ≤ Real.pi ^ 2)
    (j : Fin M.numElements) (hq : S.q j < 0) :
    |(S.q j : ℝ) * Real.sqrt (M.sqLength (M.elem j))| ≤
      law.capacity (props j) b (M.sqLength (M.elem j)) :=
  M.abs_axialForce_le_of_bucklingOK (h j).2 hpi hq (M.sqLength_pos (List.get_mem _ _))

end EngFacts
