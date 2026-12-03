/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Validity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat exchangers with two streams

A hot stream gives heat to a cold one through a wall, both flowing the same way (parallel) or
opposite ways (counterflow).

## Main definitions

* `Thermal.Exchange`: temperatures of the streams along the wall.
* `Thermal.Exchanger`, `Thermal.Exchanger.Check`: enough heat, **inside the range of the tests**.

## Main statements

* `Thermal.Exchange.balance`: what one stream loses, the other gains.
* `Thermal.Exchange.gap_eq`: the temperature difference follows an exponential.
* `Thermal.Exchange.heat_eq_lmtd`: **logarithmic mean temperature difference**.
* `Thermal.Exchange.sq_le`: the heat is at least the one of the geometric mean.
* `Thermal.Exchanger.needed_le_heat`: **the exact check proves the heat**, also when the real
  wall conducts better than stated.
* `Thermal.exists_exchange`: such temperatures exist.

## Implementation notes

Steady state, constant properties, no loss, no boiling. Position `s` goes from 0 (inlet of the
hot stream) to 1. Equations are written on the whole line; only `[0, 1]` is used. Fouling:
state the conductance of the dirty wall. Crossflow and several passes are not covered.

## Tags

heat exchanger, counterflow, logarithmic mean temperature difference, range of validity
-/

namespace Englib

namespace Thermal

/-- How the cold stream flows. -/
inductive Arrangement where
  /-- Same way as the hot stream. -/
  | parallel
  /-- Opposite way. -/
  | counter
  deriving DecidableEq, Repr

namespace Arrangement

/-- Direction of the cold stream. -/
def sign : Arrangement → ℚ
  | parallel => 1
  | counter => -1

/-- Where the cold stream enters. -/
def inlet : Arrangement → ℚ
  | parallel => 0
  | counter => 1

end Arrangement

/-- Temperatures `h`, `c` of the hot and cold streams, with heat capacity flows `H` and `C`,
through a wall of conductance `G`. -/
structure Exchange (a : Arrangement) (H C G : ℝ) (h c : ℝ → ℝ) : Prop where
  /-- The hot stream loses heat. -/
  hot : ∀ s, HasDerivAt h (-(G / H * (h s - c s))) s
  /-- The cold stream gains it. -/
  cold : ∀ s, HasDerivAt c (a.sign * (G / C * (h s - c s))) s

namespace Exchange

variable {a : Arrangement} {H C G : ℝ} {h c : ℝ → ℝ}

/-- Balance of the two streams. -/
theorem balance (e : Exchange a H C G h c) (hH : 0 < H) (hC : 0 < C) (s : ℝ) :
    C * (c s - c 0) = a.sign * (H * (h 0 - h s)) := by
  have hd : ∀ x, HasDerivAt (fun x => C * c x + a.sign * (H * h x)) 0 x := fun x =>
    (((e.cold x).const_mul C).add (((e.hot x).const_mul H).const_mul (a.sign : ℝ))).congr_deriv
      (by field_simp; ring)
  have k : C * c s + a.sign * (H * h s) = C * c 0 + a.sign * (H * h 0) :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
  linear_combination k

/-- The temperature difference follows an exponential. -/
theorem gap_eq (e : Exchange a H C G h c) (s : ℝ) :
    h s - c s = (h 0 - c 0) * Real.exp (-(G * (1 / H + a.sign / C) * s)) := by
  set x := G * (1 / H + a.sign / C)
  have hl : ∀ t, HasDerivAt (fun t => x * t) x t := fun t => by
    simpa using (hasDerivAt_id t).const_mul x
  have hd : ∀ t, HasDerivAt (fun t => (h t - c t) * Real.exp (x * t)) 0 t := fun t =>
    (((e.hot t).sub (e.cold t)).mul (hl t).exp).congr_deriv (by
      simp only [x, Pi.sub_apply]
      ring)
  have k : (h s - c s) * Real.exp (x * s) = (h 0 - c 0) * Real.exp (x * 0) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  rw [mul_zero, Real.exp_zero, mul_one] at k
  rw [← k, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The difference at the two ends, from the heat. -/
theorem gap_sub (e : Exchange a H C G h c) (hH : 0 < H) (hC : 0 < C) :
    (h 0 - c 0) - (h 1 - c 1) = (1 / H + a.sign / C) * (H * (h 0 - h 1)) := by
  have b := e.balance hH hC 1
  have b' : c 1 - c 0 = a.sign * (H * (h 0 - h 1)) / C := by
    rw [eq_div_iff hC.ne']
    linarith
  have k : (1 / H + a.sign / C) * (H * (h 0 - h 1)) =
      (h 0 - h 1) + a.sign * (H * (h 0 - h 1)) / C := by
    field_simp
  rw [k, ← b']
  ring

/-- With equal differences at both ends, the heat is simply conductance times difference. -/
theorem heat_eq_of_zero (e : Exchange a H C G h c) (hH : 0 < H)
    (h0 : 1 / H + (a.sign : ℝ) / C = 0) : H * (h 0 - h 1) = G * (h 0 - c 0) := by
  have hg : ∀ s, h s - c s = h 0 - c 0 := fun s => by
    rw [e.gap_eq s, h0]
    simp
  have hd : ∀ s, HasDerivAt (fun s => h s + G / H * (h 0 - c 0) * s) 0 s := fun s =>
    ((e.hot s).add ((hasDerivAt_id s).const_mul (G / H * (h 0 - c 0)))).congr_deriv (by
      rw [hg s]
      ring)
  have k : h 1 + G / H * (h 0 - c 0) * 1 = h 0 + G / H * (h 0 - c 0) * 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have k' : h 0 - h 1 = G / H * (h 0 - c 0) := by linarith
  rw [k']
  field_simp

/-- **Logarithmic mean temperature difference.** -/
theorem heat_eq_lmtd (e : Exchange a H C G h c) (hH : 0 < H) (hC : 0 < C)
    (h0 : 0 < h 0 - c 0) (hne : h 0 - c 0 ≠ h 1 - c 1) :
    H * (h 0 - h 1) =
      G * (((h 0 - c 0) - (h 1 - c 1)) / Real.log ((h 0 - c 0) / (h 1 - c 1))) := by
  have g := e.gap_eq 1
  have s := e.gap_sub hH hC
  set k : ℝ := 1 / H + a.sign / C
  set q := H * (h 0 - h 1)
  set D := h 0 - c 0
  have hl : Real.log (D / (h 1 - c 1)) = G * k := by
    rw [g, div_mul_cancel_left₀ h0.ne', Real.exp_neg, inv_inv, Real.log_exp, mul_one]
  have hk : k ≠ 0 := fun hk => hne (by rw [hk, zero_mul] at s; linarith)
  have hG : G ≠ 0 := fun hG => hne (by rw [g, hG]; simp)
  rw [hl, s]
  field_simp

/-- **Geometric mean**: the heat is at least conductance times the geometric mean of the two
end differences. -/
theorem sq_le (e : Exchange a H C G h c) (hH : 0 < H) (hC : 0 < C) :
    G ^ 2 * ((h 0 - c 0) * (h 1 - c 1)) ≤ (H * (h 0 - h 1)) ^ 2 := by
  have g := e.gap_eq 1
  have s := e.gap_sub hH hC
  by_cases hk : 1 / H + (a.sign : ℝ) / C = 0
  · rw [e.heat_eq_of_zero hH hk, g, hk]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_of_eq (by ring)
  set k : ℝ := 1 / H + a.sign / C
  set q := H * (h 0 - h 1)
  set D := h 0 - c 0
  set y := G * k / 2
  have e1 : Real.exp (-(G * k * 1)) = Real.exp (-y) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [y]
    push_cast
    ring
  have e2 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [g, e1] at s ⊢
  have hs : y ^ 2 ≤ Real.sinh y ^ 2 := by
    rcases le_total 0 y with h' | h'
    · exact pow_le_pow_left₀ h' (Real.self_le_sinh_iff.mpr h') 2
    · have := Real.sinh_le_self_iff.mpr h'
      nlinarith
  rw [Real.sinh_eq] at hs
  have key : (k * q) ^ 2 =
      4 * (D * Real.exp (-y)) ^ 2 * ((Real.exp y - Real.exp (-y)) / 2) ^ 2 := by
    rw [← s]
    linear_combination (-D ^ 2 * (Real.exp y * Real.exp (-y) + 1 - 2 * Real.exp (-y) ^ 2)) * e2
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 4 * (D * Real.exp (-y)) ^ 2 by positivity)
  rw [← key] at hm
  have hk2 : 0 < k ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hk2
  calc k ^ 2 * (G ^ 2 * (D * (D * Real.exp (-y) ^ 2)))
      = 4 * (D * Real.exp (-y)) ^ 2 * y ^ 2 := by simp only [y]; ring
    _ ≤ (k * q) ^ 2 := hm
    _ = k ^ 2 * q ^ 2 := by ring

/-- If the hot stream is hotter at the start, it is hotter everywhere and gives heat. -/
theorem heat_nonneg (e : Exchange a H C G h c) (hH : 0 < H) (hG : 0 ≤ G) (h0 : 0 < h 0 - c 0) :
    0 ≤ H * (h 0 - h 1) := by
  have hg : ∀ s, 0 < h s - c s := fun s => by
    rw [e.gap_eq s]
    exact mul_pos h0 (Real.exp_pos _)
  have ha : Antitone h := antitone_of_deriv_nonpos (fun s => (e.hot s).differentiableAt)
    fun s => by
      rw [(e.hot s).deriv]
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg hG hH.le) (hg s).le)
  exact mul_nonneg hH.le (sub_nonneg.mpr (ha zero_le_one))

end Exchange

/-- A heat exchanger. Consistent units. -/
structure Exchanger where
  /-- How the cold stream flows. -/
  arrangement : Arrangement
  /-- Heat capacity flow of the hot stream (mass flow times heat capacity). -/
  hotFlow : ℚ
  /-- Heat capacity flow of the cold stream. -/
  coldFlow : ℚ
  /-- Conductance of the wall, dirt included. -/
  conductance : ℚ
  /-- Inlet temperature of the hot stream. -/
  hot : ℚ
  /-- Inlet temperature of the cold stream. -/
  cold : ℚ

namespace Exchanger

variable (x : Exchanger)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < x.hotFlow ∧ 0 < x.coldFlow ∧ 0 < x.conductance ∧ x.cold < x.hot

instance decidableSound : Decidable x.Sound := by unfold Sound; infer_instance

/-- Difference at the inlet of the hot stream, for the heat `q`. -/
def first (q : ℚ) : ℚ :=
  match x.arrangement with
  | .parallel => x.hot - x.cold
  | .counter => x.hot - x.cold - q / x.coldFlow

/-- Difference at the other end. -/
def last (q : ℚ) : ℚ :=
  match x.arrangement with
  | .parallel => x.hot - x.cold - (q / x.hotFlow + q / x.coldFlow)
  | .counter => x.hot - x.cold - q / x.hotFlow

/-- Enough heat: exact, without logarithm. -/
def Enough (needed : ℚ) : Prop :=
  0 ≤ needed ∧ 0 < x.first needed ∧ 0 < x.last needed ∧
    needed ^ 2 ≤ x.conductance ^ 2 * (x.first needed * x.last needed)

instance decidableEnough (needed : ℚ) : Decidable (x.Enough needed) := by
  unfold Enough; infer_instance

/-- **Exact check**: in the range of the tests, and enough heat. -/
def Check (tests : List Validity.Point) (use : Validity.Point) (needed : ℚ) : Prop :=
  Validity.InHull tests use ∧ x.Sound ∧ x.Enough needed

instance decidableCheck (tests : List Validity.Point) (use : Validity.Point) (needed : ℚ) :
    Decidable (x.Check tests use needed) := by unfold Check; infer_instance

variable {x}

/-- **The check proves the heat**, for every conductance `G` at least the stated one. -/
theorem needed_le_heat {tests : List Validity.Point} {use : Validity.Point} {needed : ℚ}
    (hc : x.Check tests use needed) {G : ℝ} (hG : x.conductance ≤ G) {h c : ℝ → ℝ}
    (e : Exchange x.arrangement x.hotFlow x.coldFlow G h c) (hh : h 0 = x.hot)
    (hk : c x.arrangement.inlet = x.cold) : needed ≤ x.hotFlow * (h 0 - h 1) := by
  obtain ⟨-, ⟨sH, sC, sG, -⟩, n0, f0, l0, ne⟩ := hc
  have hH : (0 : ℝ) < x.hotFlow := by exact_mod_cast sH
  have hC : (0 : ℝ) < x.coldFlow := by exact_mod_cast sC
  have hG0 : (0 : ℝ) < x.conductance := by exact_mod_cast sG
  have f0' : (0 : ℝ) < x.first needed := by exact_mod_cast f0
  have l0' : (0 : ℝ) < x.last needed := by exact_mod_cast l0
  have n0' : (0 : ℝ) ≤ needed := by exact_mod_cast n0
  have ne' : (needed : ℝ) ^ 2 ≤ (x.conductance : ℝ) ^ 2 * (x.first needed * x.last needed) := by
    exact_mod_cast ne
  by_contra hlt
  have hlt := not_le.mp hlt
  have b := e.balance hH hC 1
  set q := (x.hotFlow : ℝ) * (h 0 - h 1) with hq
  have qH : q / x.hotFlow = h 0 - h 1 := by rw [hq]; field_simp
  have m1 : q / x.hotFlow ≤ needed / x.hotFlow := div_le_div_of_nonneg_right hlt.le hH.le
  have m2 : q / x.coldFlow ≤ needed / x.coldFlow := div_le_div_of_nonneg_right hlt.le hC.le
  have ends : (x.first needed : ℝ) ≤ h 0 - c 0 ∧ (x.last needed : ℝ) ≤ h 1 - c 1 := by
    unfold first last
    cases ha : x.arrangement <;> rw [ha] at b hk <;>
      simp only [Arrangement.sign, Arrangement.inlet] at b hk ⊢ <;> push_cast at b hk ⊢
    · have b' : c 1 - c 0 = q / x.coldFlow := by rw [eq_div_iff hC.ne']; linarith
      constructor <;> linarith
    · have b' : c 0 - c 1 = q / x.coldFlow := by rw [eq_div_iff hC.ne']; linarith
      constructor <;> linarith
  have q0 : 0 ≤ q := e.heat_nonneg hH (hG0.le.trans hG) (f0'.trans_le ends.1)
  have h1 := e.sq_le hH hC
  have h2 : (x.first needed : ℝ) * x.last needed ≤ (h 0 - c 0) * (h 1 - c 1) :=
    mul_le_mul ends.1 ends.2 l0'.le (f0'.le.trans ends.1)
  have h3 : (x.conductance : ℝ) ^ 2 * (x.first needed * x.last needed) ≤
      G ^ 2 * ((h 0 - c 0) * (h 1 - c 1)) :=
    mul_le_mul (pow_le_pow_left₀ hG0.le hG 2) h2 (mul_pos f0' l0').le (sq_nonneg G)
  have h4 : q ^ 2 < (needed : ℝ) ^ 2 := pow_lt_pow_left₀ hlt q0 two_ne_zero
  linarith

/-- **Outside the tests: refused.** -/
theorem not_check_of_not_inHull {tests : List Validity.Point} {use : Validity.Point} {needed : ℚ}
    (h : ¬ Validity.InHull tests use) : ¬ x.Check tests use needed := fun hc => h hc.1

end Exchanger

/-- Function with `g' = 1 - k g`, zero at the start and positive at the end. -/
private theorem exists_relax (k : ℝ) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ 0 < g 1 ∧ ∀ s, HasDerivAt g (1 - k * g s) s := by
  by_cases hk : k = 0
  · exact ⟨fun s => s, rfl, one_pos, fun s =>
      (hasDerivAt_id' s).congr_deriv (by rw [hk]; ring)⟩
  refine ⟨fun s => (1 - Real.exp (-k * s)) / k, by simp, ?_, fun s => ?_⟩
  · beta_reduce
    rw [mul_one]
    rcases lt_or_gt_of_ne hk with h | h
    · exact div_pos_of_neg_of_neg (by
        have := Real.one_lt_exp_iff.mpr (neg_pos.mpr h)
        linarith) h
    · exact div_pos (by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
        linarith) h
  · have hl : HasDerivAt (fun s => -k * s) (-k) s := by
      simpa using (hasDerivAt_id s).const_mul (-k)
    exact ((hl.exp.const_sub 1).div_const k).congr_deriv (by field_simp; ring)

/-- **Such temperatures exist**, for any inlet temperatures. -/
theorem exists_exchange (a : Arrangement) {H C G : ℝ} (hC : 0 < C) (hG : 0 < G) (hot cold : ℝ) :
    ∃ h c : ℝ → ℝ, Exchange a H C G h c ∧ h 0 = hot ∧ c a.inlet = cold := by
  obtain ⟨g, g0, g1, hg⟩ := exists_relax (G * (1 / H + a.sign / C))
  have key : ∀ D c₀ : ℝ, hot - c₀ = D → Exchange a H C G (fun s => hot - G / H * D * g s)
      (fun s => c₀ + a.sign * (G / C * D) * g s) := fun D c₀ hD =>
    ⟨fun s => (((hg s).const_mul (G / H * D)).const_sub hot).congr_deriv (by rw [← hD]; ring),
      fun s => (((hg s).const_mul (a.sign * (G / C * D))).const_add c₀).congr_deriv (by
        rw [← hD]; ring)⟩
  cases a with
  | parallel =>
    exact ⟨_, _, key (hot - cold) cold rfl, by simp [g0], by simp [Arrangement.inlet, g0]⟩
  | counter =>
    have hd : 1 + G / C * g 1 ≠ 0 := by positivity
    refine ⟨_, _, key ((hot - cold) / (1 + G / C * g 1))
      (hot - (hot - cold) / (1 + G / C * g 1)) (by ring), by simp [g0], ?_⟩
    simp only [Arrangement.inlet, Arrangement.sign]
    push_cast
    have : (hot - cold) / (1 + G / C * g 1) * (1 + G / C * g 1) = hot - cold :=
      div_mul_cancel₀ _ hd
    linear_combination -this

end Thermal

end Englib
