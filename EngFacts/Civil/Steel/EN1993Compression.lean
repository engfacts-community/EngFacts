/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import EngFacts.Civil.Truss.Strength

/-!
# Eurocode 3: steel members in axial compression (EN 1993-1-1:2005)

A transcription, in our own words, of the clauses of EN 1993-1-1:2005 on
uniform members of cross-section class 1, 2 or 3 in axial compression:
cross-section resistance (6.2.4) and flexural buckling (6.3.1).

## Main definitions

* `EN1993.Curve`, `EN1993.Curve.alpha`: buckling curves, Table 6.1.
* `EN1993.phi`, `EN1993.chi`: the reduction factor, (6.49).
* `EN1993.NationalChoice`: `γ_M0`, `γ_M1`, with the text that fixes them.
* `EN1993.Compression`: a member, with the facts Lean cannot compute.
* `EN1993.compressionRule`: the clauses as a `Rule`.

## Main statements

* `EN1993.lt_phi`: `λ < Φ`, so the square root in (6.49) is always defined.
* `EN1993.chi_pos`, `EN1993.chi_le_one`, `EN1993.chi_eq_one`: `0 < χ ≤ 1`, and
  `χ = 1` for `λ ≤ 0.2`.
* `EN1993.le_chi`: a lower bound of `χ` from a polynomial check.
* `EN1993.Compression.compliesGiven`: exact rational checks give compliance
  with the computed clauses, over `ℝ`.

## Implementation notes

Source read: the English text with the corrigendum marked AC2. The
amendment A1:2014, other corrigenda and the edition of 2022 were **not** read.
National annexes may fix `γ_M0` and `γ_M1`: they are parameters, with no
default. **Which edition and annex apply, and whether they bind, depends on
the country and the date.** This file does not say.

Not covered: class 4 sections, torsional and torsional-flexural buckling,
bending, shear, non-uniform members, joints, fire, seismic rules. Clause
6.3.1.2(4), which allows buckling to be ignored in some cases, is not used;
this is on the safe side. `N_cr` is Euler's force for the buckling length.
Both buckling planes must be checked, one case each. Units must be coherent.
The transcription has not been reviewed by an independent engineer.

## References

* EN 1993-1-1:2005, *Eurocode 3: Design of steel structures, Part 1-1*

## Tags

Eurocode 3, EN 1993-1-1, steel, compression, buckling, compliance
-/

namespace EngFacts

namespace EN1993

/-- A clause of EN 1993-1-1:2005. -/
def clause (c : String) : RuleRef where
  issuer := "CEN"
  identifier := "EN 1993-1-1"
  edition := "2005 (with the corrigendum AC2)"
  clause := c
  jurisdiction := .none
  force := .standard

/-- Buckling curves. Which one applies is given by Table 6.2. -/
inductive Curve where
  /-- Curve `a₀`. -/
  | a0
  /-- Curve `a`. -/
  | a
  /-- Curve `b`. -/
  | b
  /-- Curve `c`. -/
  | c
  /-- Curve `d`. -/
  | d
  deriving DecidableEq, Repr

/-- Imperfection factor `α`, Table 6.1. -/
def Curve.alpha : Curve → ℚ
  | a0 => 13 / 100
  | a => 21 / 100
  | b => 34 / 100
  | c => 49 / 100
  | d => 76 / 100

/-- The slenderness `0.2` up to which there is no reduction, 6.3.1.2(1). -/
def plateau : ℚ := 1 / 5

/-- Every imperfection factor is positive. -/
theorem Curve.alpha_pos (k : Curve) : 0 < k.alpha := by cases k <;> norm_num [alpha]

/-- Every imperfection factor is below `1`. -/
theorem Curve.alpha_lt_one (k : Curve) : k.alpha < 1 := by cases k <;> norm_num [alpha]

/-- `Φ = (1 + α (λ − 0.2) + λ²) / 2`, 6.3.1.2(1). -/
def phi {K : Type} [Field K] (k : Curve) (l : K) : K :=
  (1 + (k.alpha : K) * (l - (plateau : K)) + l ^ 2) / 2

/-- Reduction factor `χ = 1 / (Φ + √(Φ² − λ²))`, at most `1`, (6.49). -/
noncomputable def chi (k : Curve) (l : ℝ) : ℝ :=
  min 1 (1 / (phi k l + Real.sqrt (phi k l ^ 2 - l ^ 2)))

/-- `λ < Φ`: the square root in (6.49) is always of a positive number. -/
theorem lt_phi (k : Curve) {l : ℝ} (hl : 0 ≤ l) : l < phi k l := by
  have h0 : (0 : ℝ) < k.alpha := by exact_mod_cast k.alpha_pos
  have h1 : (k.alpha : ℝ) < 1 := by exact_mod_cast k.alpha_lt_one
  simp only [phi, plateau]
  push_cast
  rcases le_total l (1 / 5) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h)]
  · rcases eq_or_lt_of_le h with e | h'
    · subst e; norm_num
    · nlinarith [sq_nonneg (l - 1), mul_pos h0 (sub_pos.mpr h')]

/-- `Φ` is positive. -/
theorem phi_pos (k : Curve) {l : ℝ} (hl : 0 ≤ l) : 0 < phi k l := hl.trans_lt (lt_phi k hl)

/-- `χ` is positive. -/
theorem chi_pos (k : Curve) {l : ℝ} (hl : 0 ≤ l) : 0 < chi k l :=
  lt_min one_pos (div_pos one_pos (add_pos_of_pos_of_nonneg (phi_pos k hl) (Real.sqrt_nonneg _)))

/-- `χ` never exceeds `1`. -/
theorem chi_le_one (k : Curve) (l : ℝ) : chi k l ≤ 1 := min_le_left _ _

/-- **Lower bound of `χ`.** If `x` passes the polynomial check at some `m ≥ λ`,
then `x ≤ χ(λ)`. -/
theorem le_chi (k : Curve) {l m x : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hphi : phi k m * x ≤ 1) (hcheck : 2 * phi k m * x ≤ 1 + m ^ 2 * x ^ 2) : x ≤ chi k l := by
  have h0 : (0 : ℝ) < k.alpha := by exact_mod_cast k.alpha_pos
  have hmono : phi k l ≤ phi k m := by
    simp only [phi]
    nlinarith [mul_le_mul_of_nonneg_left hlm h0.le]
  have hphi' : phi k l * x ≤ 1 := (mul_le_mul_of_nonneg_right hmono hx.le).trans hphi
  have hcheck' : 2 * phi k l * x ≤ 1 + l ^ 2 * x ^ 2 := by
    have hsq : l ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hl hlm 2
    have e1 : 2 * phi k m * x - 2 * phi k l * x =
        k.alpha * (m - l) * x + (m ^ 2 - l ^ 2) * x := by simp only [phi]; ring
    have e2 : (m ^ 2 - l ^ 2) * x ^ 2 ≤ (m ^ 2 - l ^ 2) * x :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hsq)
    have e3 : 0 ≤ k.alpha * (m - l) * x :=
      mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr hlm)) hx.le
    linarith
  have hD : 0 < phi k l + Real.sqrt (phi k l ^ 2 - l ^ 2) :=
    add_pos_of_pos_of_nonneg (phi_pos k hl) (Real.sqrt_nonneg _)
  refine le_min hx1 ?_
  rw [le_div_iff₀ hD]
  have hs : Real.sqrt (phi k l ^ 2 - l ^ 2) ≤ (1 - phi k l * x) / x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (by linarith) hx.le, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hs hx.le
  rw [mul_div_cancel₀ _ hx.ne'] at this
  linarith

/-- No reduction for `λ ≤ 0.2`. -/
theorem chi_eq_one (k : Curve) {l : ℝ} (hl : 0 ≤ l) (h : l ≤ 1 / 5) : chi k l = 1 := by
  refine le_antisymm (chi_le_one k l) (le_chi k hl h one_pos le_rfl ?_ ?_) <;>
  · simp only [phi, plateau]
    push_cast
    norm_num

/-- Partial factors chosen by a country, with the text that fixes them. -/
structure NationalChoice where
  /-- Country whose choices these are. -/
  country : Country
  /-- The national annex or law. -/
  ref : RuleRef
  /-- `γ_M0`, 6.1(1). -/
  gammaM0 : ℚ
  /-- `γ_M1`, 6.1(1). -/
  gammaM1 : ℚ

/-- A uniform member in axial compression, in one buckling plane. The fields
of type `Prop` are facts established by evidence, outside Lean. -/
structure Compression where
  /-- Design compression force `N_Ed`, counted positive. -/
  NEd : ℚ
  /-- Gross area `A`. -/
  area : ℚ
  /-- Yield strength `f_y`. -/
  fy : ℚ
  /-- Young's modulus `E`. -/
  young : ℚ
  /-- Second moment of area in the buckling plane. -/
  inertia : ℚ
  /-- Buckling length `L_cr`. -/
  length : ℚ
  /-- Buckling curve. -/
  curve : Curve
  /-- National choices. -/
  national : NationalChoice
  /-- The cross-section is of class 1, 2 or 3 in compression (5.5). -/
  ClassAtMost3 : Prop
  /-- `curve` is the one Table 6.2 gives for this section, steel and plane. -/
  CurveFromTable62 : Prop
  /-- Torsional and torsional-flexural buckling do not govern (6.3.1.4). -/
  TorsionNotGoverning : Prop

namespace Compression

variable (c : Compression)

/-- Elastic critical force for flexural buckling, `π² E I / L_cr²`. -/
noncomputable def Ncr : ℝ := Real.pi ^ 2 * (c.young * c.inertia : ℚ) / (c.length : ℝ) ^ 2

/-- Slenderness `√(A f_y / N_cr)`, (6.50). -/
noncomputable def slenderness : ℝ := Real.sqrt ((c.area * c.fy : ℚ) / c.Ncr)

/-- Cross-section resistance `A f_y / γ_M0`, (6.10). -/
noncomputable def NcRd : ℝ := (c.area * c.fy : ℚ) / (c.national.gammaM0 : ℝ)

/-- Buckling resistance `χ A f_y / γ_M1`, (6.47). -/
noncomputable def NbRd : ℝ :=
  chi c.curve c.slenderness * (c.area * c.fy : ℚ) / (c.national.gammaM1 : ℝ)

/-- The quantity compared with `χ`. -/
def ratio : ℚ := c.NEd * c.national.gammaM1 / (c.area * c.fy)

/-- **Exact check.** `piSq` stands for `π²` and `m` is an upper bound of the
slenderness; both are chosen by the user and verified here. -/
def Check (piSq m : ℚ) : Prop :=
  0 < c.NEd ∧ 0 < c.area * c.fy ∧ 0 < c.young * c.inertia ∧ 0 < c.length ∧
  0 < c.national.gammaM0 ∧ 0 < c.national.gammaM1 ∧ 0 < piSq ∧ piSq ≤ piSqCertified ∧ 0 ≤ m ∧
  c.NEd * c.national.gammaM0 ≤ c.area * c.fy ∧
  c.area * c.fy * c.length ^ 2 ≤ m ^ 2 * (piSq * (c.young * c.inertia)) ∧
  c.ratio ≤ 1 ∧ phi c.curve m * c.ratio ≤ 1 ∧
  2 * phi c.curve m * c.ratio ≤ 1 + m ^ 2 * c.ratio ^ 2

instance (piSq m : ℚ) : Decidable (c.Check piSq m) := by unfold Check; infer_instance

/-- The check proves the cross-section requirement (6.9). -/
theorem NEd_le_NcRd {piSq m : ℚ} (h : c.Check piSq m) : (c.NEd : ℝ) ≤ c.NcRd := by
  obtain ⟨-, -, -, -, h0, -, -, -, -, hN, -⟩ := h
  rw [NcRd, le_div_iff₀ (by exact_mod_cast h0)]
  exact_mod_cast hN

/-- The bound `m` is above the real slenderness. -/
theorem slenderness_le {piSq m : ℚ} (h : c.Check piSq m) : c.slenderness ≤ m := by
  obtain ⟨-, hA, hEI, hL, -, -, -, hpi, hm, -, hs, -⟩ := h
  have hEI' : (0 : ℝ) < ((c.young * c.inertia : ℚ) : ℝ) := by exact_mod_cast hEI
  have hL' : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast hL
  have hN : 0 < c.Ncr := by unfold Ncr; have := Real.pi_pos; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by exact_mod_cast hm, ?_⟩
  rw [div_le_iff₀ hN, Ncr, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hs' : ((c.area * c.fy : ℚ) : ℝ) * (c.length : ℝ) ^ 2 ≤
      (m : ℝ) ^ 2 * (piSq * ((c.young * c.inertia : ℚ) : ℝ)) := by exact_mod_cast hs
  exact hs'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (piSqCertified_le hpi) hEI'.le) (sq_nonneg _))

/-- The check proves the buckling requirement (6.46). -/
theorem NEd_le_NbRd {piSq m : ℚ} (h : c.Check piSq m) : (c.NEd : ℝ) ≤ c.NbRd := by
  have hsl := c.slenderness_le h
  obtain ⟨hNE, hA, -, -, -, h1, -, -, -, -, -, hr, hp, hq⟩ := h
  have hA' : (0 : ℝ) < ((c.area * c.fy : ℚ) : ℝ) := by exact_mod_cast hA
  have h1' : (0 : ℝ) < (c.national.gammaM1 : ℝ) := by exact_mod_cast h1
  have hphi : ((phi c.curve m : ℚ) : ℝ) = phi c.curve (m : ℝ) := by
    simp only [phi]; push_cast; ring
  have hr0 : 0 < c.ratio := div_pos (mul_pos hNE h1) hA
  have hx : (c.ratio : ℝ) ≤ chi c.curve c.slenderness := by
    refine le_chi c.curve (Real.sqrt_nonneg _) hsl (by exact_mod_cast hr0)
      (by exact_mod_cast hr) ?_ ?_
    · rw [← hphi]; exact_mod_cast hp
    · rw [← hphi]; exact_mod_cast hq
  have e : (c.ratio : ℝ) * ((c.area * c.fy : ℚ) : ℝ) = c.NEd * c.national.gammaM1 := by
    have : c.ratio * (c.area * c.fy) = c.NEd * c.national.gammaM1 := div_mul_cancel₀ _ hA.ne'
    exact_mod_cast this
  rw [NbRd, le_div_iff₀ h1', ← e]
  exact mul_le_mul_of_nonneg_right hx hA'.le

end Compression

/-- The clauses left to evidence. -/
def evidenceClauses : List RuleRef :=
  [clause "5.5", clause "6.3.1.2(2), Table 6.2", clause "6.3.1.4"]

/-- **EN 1993-1-1:2005, uniform members of class 1 to 3 in axial compression.** -/
noncomputable def compressionRule : Rule Compression where
  requirements := [
    ⟨clause "5.5", fun _ => True, fun c => c.ClassAtMost3⟩,
    ⟨clause "6.2.4(1)", fun _ => True, fun c => (c.NEd : ℝ) ≤ c.NcRd⟩,
    ⟨clause "6.3.1.1(1)", fun _ => True, fun c => (c.NEd : ℝ) ≤ c.NbRd⟩,
    ⟨clause "6.3.1.2(2), Table 6.2", fun _ => True, fun c => c.CurveFromTable62⟩,
    ⟨clause "6.3.1.4", fun _ => True, fun c => c.TorsionNotGoverning⟩]

/-- **Exact checks give compliance with the computed clauses**; the clauses of
`evidenceClauses` remain to be established by evidence. -/
theorem Compression.compliesGiven (c : Compression) {piSq m : ℚ} (h : c.Check piSq m) :
    compressionRule.CompliesGiven evidenceClauses c := by
  intro r hr he _
  simp only [compressionRule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp [evidenceClauses] at he
  · exact c.NEd_le_NcRd h
  · exact c.NEd_le_NbRd h
  · simp [evidenceClauses] at he
  · simp [evidenceClauses] at he

/-- With the evidence, the member complies with the transcribed clauses. -/
theorem Compression.complies (c : Compression) {piSq m : ℚ} (h : c.Check piSq m)
    (h1 : c.ClassAtMost3) (h2 : c.CurveFromTable62) (h3 : c.TorsionNotGoverning) :
    compressionRule.Complies c := by
  refine (c.compliesGiven h).complies fun r hr he _ => ?_
  simp only [compressionRule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact c.NEd_le_NcRd h
  · exact c.NEd_le_NbRd h
  · exact h2
  · exact h3

end EN1993

end EngFacts
