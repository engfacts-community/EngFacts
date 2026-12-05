/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ODE
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Trajectories measured as one length

`Englib.Core.ODE` measures the error of a trajectory by its largest component. In a system that
swings (a spring, a control loop with overshoot), energy moves back and forth between the
components, so no single component settles on its own: errors measured that way grow.

Here the error is measured as one length, `√(g₁² + … + gₙ²)` (Pythagoras). If the equation pulls
any two nearby states together at rate `μ` in that length,
`∑ᵢ (zᵢ − yᵢ)(Fᵢ(z) − Fᵢ(y)) ≤ μ ‖z − y‖²`, errors grow at most like `e^{μ t}`, and shrink when
`μ < 0`. With well chosen coordinates (see `Englib.Core.ODECoord`), a damped spring has `μ < 0`.

## Main definitions

* `ODE.en v`: the length `√(∑ vᵢ²)` of a vector.

## Main statements

* `ODE.tube_bound_en`: **every true solution stays within the Grönwall bound with rate `μ` of the
  solver's line, measured as one length**.

## Tags

ordinary differential equation, Euclidean norm, logarithmic norm, damped oscillator, Grönwall
-/

open Set Filter Topology

namespace Englib

namespace ODE

variable {n : ℕ}

/-- The length `√(v₁² + … + vₙ²)` of a vector (its Euclidean norm). -/
noncomputable def en (v : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

lemma en_nonneg (v : Fin n → ℝ) : 0 ≤ en v := norm_nonneg _

lemma en_sq (v : Fin n → ℝ) : en v ^ 2 = ∑ i, v i ^ 2 := by
  unfold en; rw [EuclideanSpace.real_norm_sq_eq]

lemma en_eq_sqrt (v : Fin n → ℝ) : en v = √(∑ i, v i ^ 2) := by
  rw [← en_sq, Real.sqrt_sq (en_nonneg v)]

/-- The length of a difference is at least the difference of the lengths. -/
lemma en_sub_le (a b : Fin n → ℝ) : en a - en b ≤ en (a - b) := by
  unfold en; rw [WithLp.toLp_sub]; exact norm_sub_norm_le _ _

lemma en_smul (c : ℝ) (v : Fin n → ℝ) : en (c • v) = |c| * en v := by
  unfold en; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Each component is at most the length. -/
lemma abs_le_en (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ en v := by
  rw [en_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- The length is at most the sum of the sizes of the components. -/
lemma en_le_sum (v : Fin n → ℝ) : en v ≤ ∑ i, |v i| := by
  rw [en_eq_sqrt]
  have h : ∑ i, v i ^ 2 ≤ (∑ i, |v i|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
      (fun i _ => abs_nonneg _)
    simpa [sq_abs] using this
  calc √(∑ i, v i ^ 2) ≤ √((∑ i, |v i|) ^ 2) := Real.sqrt_le_sqrt h
    _ = ∑ i, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- Cauchy–Schwarz: `∑ aᵢ bᵢ ≤ ‖a‖ ‖b‖`. -/
lemma sum_mul_le_en (a b : Fin n → ℝ) : ∑ i, a i * b i ≤ en a * en b := by
  have := real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 b)
  simpa [PiLp.inner_apply, en, mul_comm] using this

lemma continuous_en : Continuous (en (n := n)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- The slope of the length is at most the length of the slope. -/
lemma slope_en_le (g : ℝ → Fin n → ℝ) {x z : ℝ} (hz : x < z) :
    slope (fun t => en (g t)) x z ≤ en (slope g x z) := by
  have hp : 0 < z - x := sub_pos.2 hz
  rw [slope_def_field, slope_def_module, en_smul, abs_inv, abs_of_pos hp, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (en_sub_le _ _) (inv_nonneg.2 hp.le)

/-- **Every true solution stays within the Grönwall bound with rate `μ` of the solver's line,
measured as one length.** On a step from `a` to `b` with the solver's line `y`, suppose

* the line nearly solves the equation: `‖F(t, y(t)) − d‖ ≤ ε`;
* within `R` of the line, the equation pulls states together at rate `μ`:
  `∑ᵢ (zᵢ − yᵢ)(Fᵢ(t, z) − Fᵢ(t, y)) ≤ μ ‖z − y‖²` (`μ < 0` when the system damps errors);
* the true solution starts within `δ > 0` of the line, and the bound stays at most `R' < R`.

Then the true solution stays within `gronwallBound δ μ ε (t − a)` of the line. All lengths are
`en`. -/
theorem tube_bound_en {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    {y0 d : Fin n → ℝ} {a b δ μ ε R R' : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdef : ∀ t ∈ Icc a b, en (F t (line y0 d a t) - d) ≤ ε)
    (hone : ∀ t ∈ Icc a b, ∀ z, en (z - line y0 d a t) ≤ R →
      ∑ i, (z i - line y0 d a t i) * (F t z i - F t (line y0 d a t) i) ≤
        μ * en (z - line y0 d a t) ^ 2)
    (hR' : ∀ t ∈ Icc a b, gronwallBound δ μ ε (t - a) ≤ R') (hRR : R' < R)
    (hc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (h0 : en (x a - y0) ≤ δ) :
    ∀ t ∈ Icc a b, en (x t - line y0 d a t) ≤ gronwallBound δ μ ε (t - a) := by
  set g : ℝ → Fin n → ℝ := fun t => x t - line y0 d a t with hg
  set φ : ℝ → ℝ := fun t => en (g t) with hφ
  have hgc : ContinuousOn g (Icc a b) := hc.sub (continuous_line y0 d a).continuousOn
  have hga : en (g a) ≤ δ := by simpa [hg, line] using h0
  have hgd : ∀ t ∈ Ico a b, HasDerivWithinAt g (F t (x t) - d) (Ici t) t := fun t ht =>
    (hx t ht).sub (hasDerivWithinAt_line y0 d a t _)
  set C := gronwallBound 0 μ 1 (b - a)
  have hC : 0 ≤ C := gronwallBound_zero_one_nonneg μ (by linarith)
  have main : ∀ η, 0 < η → η * (C + 1) < R - R' →
      ∀ t ∈ Icc a b, φ t ≤ gronwallBound δ μ (ε + η) (t - a) := by
    intro η hη hηR
    set B : ℝ → ℝ := fun t => gronwallBound δ μ (ε + η) (t - a) with hB
    have hBsplit : ∀ t, B t = gronwallBound δ μ ε (t - a) + η * gronwallBound 0 μ 1 (t - a) := by
      intro t
      change gronwallBound δ μ (ε + η) (t - a) = _
      rw [gronwallBound_split δ μ (ε + η), gronwallBound_split δ μ ε]; ring
    have hBpos : ∀ t ∈ Icc a b, 0 < B t := by
      intro t ht
      change 0 < gronwallBound δ μ (ε + η) (t - a)
      rw [gronwallBound_split]
      have := gronwallBound_zero_one_nonneg μ (by linarith [ht.1] : 0 ≤ t - a)
      have := Real.exp_pos (μ * (t - a))
      have : 0 ≤ ε + η := by linarith
      positivity
    have hBR : ∀ t ∈ Icc a b, B t ≤ R := by
      intro t ht
      rw [hBsplit]
      have h1 := hR' t ht
      have h2 : gronwallBound 0 μ 1 (t - a) ≤ C :=
        gronwallBound_zero_one_mono μ (by linarith [ht.2])
      nlinarith
    have hBd : ∀ t, HasDerivAt B (μ * B t + (ε + η)) t := by
      intro t
      have := (hasDerivAt_gronwallBound δ μ (ε + η) (t - a)).comp t ((hasDerivAt_id t).sub_const a)
      simp only [mul_one] at this
      exact this
    set f' : ℝ → ℝ := fun t => if φ t = B t then μ * B t + ε else en (F t (x t) - d) with hf'
    have hφc : ContinuousOn φ (Icc a b) := continuous_en.comp_continuousOn hgc
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := φ) (f' := f') hφc ?_ ?_
      (fun t _ => (hBd t).continuousAt.continuousWithinAt) (fun t _ => (hBd t).hasDerivWithinAt) ?_
    · intro t ht r hr
      have hgt := hgd t ht
      by_cases hcon : φ t = B t
      · simp only [hf', hcon, ite_true] at hr
        have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
        have hpos : 0 < φ t := hcon ▸ hBpos t htI
        -- `φ = √u` with `u = ∑ gᵢ²`, differentiable where `u > 0`.
        set u : ℝ → ℝ := fun z => ∑ i, g z i ^ 2 with hu
        have hφu : φ = fun z => √(u z) := by funext z; simp only [hφ, hu, en_eq_sqrt]
        have hgi : ∀ i, HasDerivWithinAt (fun z => g z i) ((F t (x t) - d) i) (Ici t) t :=
          fun i => (hasDerivWithinAt_pi.1 hgt) i
        have hud : HasDerivWithinAt u (∑ i, 2 * g t i * (F t (x t) - d) i) (Ici t) t := by
          have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (hgi i).pow 2)
          simpa [mul_comm, mul_left_comm] using this
        have hut : u t ≠ 0 := by
          have : √(u t) = φ t := by rw [hφu]
          intro h0'; rw [h0', Real.sqrt_zero] at this; linarith
        have hsq : √(u t) = φ t := by rw [hφu]
        have hφd := hud.sqrt hut
        rw [← hφu, hsq] at hφd
        -- The derivative is at most `μ φ + ε`.
        have hz : en (x t - line y0 d a t) ≤ R := by
          have := hBR t htI
          rw [← hcon] at this
          exact this
        have hO := hone t htI (x t) hz
        have hCS := sum_mul_le_en (g t) (F t (line y0 d a t) - d)
        have hD := hdef t htI
        have hsum : ∑ i, 2 * g t i * (F t (x t) - d) i =
            2 * (∑ i, (x t i - line y0 d a t i) * (F t (x t) i - F t (line y0 d a t) i) +
              ∑ i, g t i * (F t (line y0 d a t) - d) i) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hg, Pi.sub_apply]; ring
        have hle : (∑ i, 2 * g t i * (F t (x t) - d) i) / (2 * φ t) ≤ μ * B t + ε := by
          rw [div_le_iff₀ (by positivity), hsum]
          have e1 : en (x t - line y0 d a t) = φ t := rfl
          rw [e1] at hO
          have e2 : en (g t) = φ t := rfl
          rw [e2] at hCS
          have : φ t * en (F t (line y0 d a t) - d) ≤ φ t * ε :=
            mul_le_mul_of_nonneg_left hD hpos.le
          rw [← hcon]
          nlinarith
        exact hφd.liminf_right_slope_le (hle.trans_lt hr)
      · simp only [hf', hcon, ite_false] at hr
        have hd := hgt.Ioi_of_Ici
        rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
        have hn := (continuous_en.tendsto _).comp hd
        refine Filter.Eventually.frequently ?_
        filter_upwards [hn.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz hzt
        exact (slope_en_le g hzt).trans_lt hz
    · simp only [hφ, sub_self, gronwallBound_x0]; exact hga
    · intro t _ hcon
      have e : f' t = μ * B t + ε := by
        simp only [hf']; rw [ite_eq_left_iff.2 (fun h => absurd hcon h)]
      rw [e]
      linarith
  -- Let `η` go to `0`.
  intro t ht
  refine le_of_forall_pos_lt_add fun ε' hε' => ?_
  have hCt : 0 ≤ gronwallBound 0 μ 1 (t - a) :=
    gronwallBound_zero_one_nonneg μ (by linarith [ht.1])
  set η := min ((R - R') / (2 * (C + 1))) (ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)))
  have hRR' : 0 < R - R' := by linarith
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η * (C + 1) < R - R' := by
    have : η ≤ (R - R') / (2 * (C + 1)) := min_le_left _ _
    calc η * (C + 1) ≤ (R - R') / (2 * (C + 1)) * (C + 1) := by gcongr
      _ = (R - R') / 2 := by field_simp
      _ < R - R' := by linarith
  have hη2 : η * gronwallBound 0 μ 1 (t - a) < ε' := by
    have : η ≤ ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)) := min_le_right _ _
    calc η * gronwallBound 0 μ 1 (t - a)
        ≤ ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)) * gronwallBound 0 μ 1 (t - a) := by gcongr
      _ < ε' := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have := main η hη hη1 t ht
  rw [gronwallBound_split δ μ (ε + η), add_mul, ← add_assoc, ← gronwallBound_split] at this
  simp only [hφ, hg] at this
  linarith


/-- The same for any path `y` with derivative `y'` (not only the solver's lines). -/
theorem tube_bound_en_path {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    {y y' : ℝ → Fin n → ℝ} {a b δ μ ε R R' : ℝ} (hab : a ≤ b)
    (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdef : ∀ t ∈ Icc a b, en (F t (y t) - y' t) ≤ ε)
    (hone : ∀ t ∈ Icc a b, ∀ z, en (z - y t) ≤ R →
      ∑ i, (z i - y t i) * (F t z i - F t (y t) i) ≤
        μ * en (z - y t) ^ 2)
    (hR' : ∀ t ∈ Icc a b, gronwallBound δ μ ε (t - a) ≤ R') (hRR : R' < R)
    (hc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (h0 : en (x a - y a) ≤ δ) :
    ∀ t ∈ Icc a b, en (x t - y t) ≤ gronwallBound δ μ ε (t - a) := by
  set g : ℝ → Fin n → ℝ := fun t => x t - y t with hg
  set φ : ℝ → ℝ := fun t => en (g t) with hφ
  have hgc : ContinuousOn g (Icc a b) := hc.sub hyc
  have hga : en (g a) ≤ δ := by simpa [hg] using h0
  have hgd : ∀ t ∈ Ico a b, HasDerivWithinAt g (F t (x t) - y' t) (Ici t) t := fun t ht =>
    (hx t ht).sub (hy t ht)
  set C := gronwallBound 0 μ 1 (b - a)
  have hC : 0 ≤ C := gronwallBound_zero_one_nonneg μ (by linarith)
  have main : ∀ η, 0 < η → η * (C + 1) < R - R' →
      ∀ t ∈ Icc a b, φ t ≤ gronwallBound δ μ (ε + η) (t - a) := by
    intro η hη hηR
    set B : ℝ → ℝ := fun t => gronwallBound δ μ (ε + η) (t - a) with hB
    have hBsplit : ∀ t, B t = gronwallBound δ μ ε (t - a) + η * gronwallBound 0 μ 1 (t - a) := by
      intro t
      change gronwallBound δ μ (ε + η) (t - a) = _
      rw [gronwallBound_split δ μ (ε + η), gronwallBound_split δ μ ε]; ring
    have hBpos : ∀ t ∈ Icc a b, 0 < B t := by
      intro t ht
      change 0 < gronwallBound δ μ (ε + η) (t - a)
      rw [gronwallBound_split]
      have := gronwallBound_zero_one_nonneg μ (by linarith [ht.1] : 0 ≤ t - a)
      have := Real.exp_pos (μ * (t - a))
      have : 0 ≤ ε + η := by linarith
      positivity
    have hBR : ∀ t ∈ Icc a b, B t ≤ R := by
      intro t ht
      rw [hBsplit]
      have h1 := hR' t ht
      have h2 : gronwallBound 0 μ 1 (t - a) ≤ C :=
        gronwallBound_zero_one_mono μ (by linarith [ht.2])
      nlinarith
    have hBd : ∀ t, HasDerivAt B (μ * B t + (ε + η)) t := by
      intro t
      have := (hasDerivAt_gronwallBound δ μ (ε + η) (t - a)).comp t ((hasDerivAt_id t).sub_const a)
      simp only [mul_one] at this
      exact this
    set f' : ℝ → ℝ := fun t => if φ t = B t then μ * B t + ε else en (F t (x t) - y' t) with hf'
    have hφc : ContinuousOn φ (Icc a b) := continuous_en.comp_continuousOn hgc
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := φ) (f' := f') hφc ?_ ?_
      (fun t _ => (hBd t).continuousAt.continuousWithinAt) (fun t _ => (hBd t).hasDerivWithinAt) ?_
    · intro t ht r hr
      have hgt := hgd t ht
      by_cases hcon : φ t = B t
      · simp only [hf', hcon, ite_true] at hr
        have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
        have hpos : 0 < φ t := hcon ▸ hBpos t htI
        -- `φ = √u` with `u = ∑ gᵢ²`, differentiable where `u > 0`.
        set u : ℝ → ℝ := fun z => ∑ i, g z i ^ 2 with hu
        have hφu : φ = fun z => √(u z) := by funext z; simp only [hφ, hu, en_eq_sqrt]
        have hgi : ∀ i, HasDerivWithinAt (fun z => g z i) ((F t (x t) - y' t) i) (Ici t) t :=
          fun i => (hasDerivWithinAt_pi.1 hgt) i
        have hud : HasDerivWithinAt u (∑ i, 2 * g t i * (F t (x t) - y' t) i) (Ici t) t := by
          have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (hgi i).pow 2)
          simpa [mul_comm, mul_left_comm] using this
        have hut : u t ≠ 0 := by
          have : √(u t) = φ t := by rw [hφu]
          intro h0'; rw [h0', Real.sqrt_zero] at this; linarith
        have hsq : √(u t) = φ t := by rw [hφu]
        have hφd := hud.sqrt hut
        rw [← hφu, hsq] at hφd
        -- The derivative is at most `μ φ + ε`.
        have hz : en (x t - y t) ≤ R := by
          have := hBR t htI
          rw [← hcon] at this
          exact this
        have hO := hone t htI (x t) hz
        have hCS := sum_mul_le_en (g t) (F t (y t) - y' t)
        have hD := hdef t htI
        have hsum : ∑ i, 2 * g t i * (F t (x t) - y' t) i =
            2 * (∑ i, (x t i - y t i) * (F t (x t) i - F t (y t) i) +
              ∑ i, g t i * (F t (y t) - y' t) i) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hg, Pi.sub_apply]; ring
        have hle : (∑ i, 2 * g t i * (F t (x t) - y' t) i) / (2 * φ t) ≤ μ * B t + ε := by
          rw [div_le_iff₀ (by positivity), hsum]
          have e1 : en (x t - y t) = φ t := rfl
          rw [e1] at hO
          have e2 : en (g t) = φ t := rfl
          rw [e2] at hCS
          have : φ t * en (F t (y t) - y' t) ≤ φ t * ε :=
            mul_le_mul_of_nonneg_left hD hpos.le
          rw [← hcon]
          nlinarith
        exact hφd.liminf_right_slope_le (hle.trans_lt hr)
      · simp only [hf', hcon, ite_false] at hr
        have hd := hgt.Ioi_of_Ici
        rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
        have hn := (continuous_en.tendsto _).comp hd
        refine Filter.Eventually.frequently ?_
        filter_upwards [hn.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz hzt
        exact (slope_en_le g hzt).trans_lt hz
    · simp only [hφ, sub_self, gronwallBound_x0]; exact hga
    · intro t _ hcon
      have e : f' t = μ * B t + ε := by
        simp only [hf']; rw [ite_eq_left_iff.2 (fun h => absurd hcon h)]
      rw [e]
      linarith
  -- Let `η` go to `0`.
  intro t ht
  refine le_of_forall_pos_lt_add fun ε' hε' => ?_
  have hCt : 0 ≤ gronwallBound 0 μ 1 (t - a) :=
    gronwallBound_zero_one_nonneg μ (by linarith [ht.1])
  set η := min ((R - R') / (2 * (C + 1))) (ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)))
  have hRR' : 0 < R - R' := by linarith
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η * (C + 1) < R - R' := by
    have : η ≤ (R - R') / (2 * (C + 1)) := min_le_left _ _
    calc η * (C + 1) ≤ (R - R') / (2 * (C + 1)) * (C + 1) := by gcongr
      _ = (R - R') / 2 := by field_simp
      _ < R - R' := by linarith
  have hη2 : η * gronwallBound 0 μ 1 (t - a) < ε' := by
    have : η ≤ ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)) := min_le_right _ _
    calc η * gronwallBound 0 μ 1 (t - a)
        ≤ ε' / (2 * (gronwallBound 0 μ 1 (t - a) + 1)) * gronwallBound 0 μ 1 (t - a) := by gcongr
      _ < ε' := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have := main η hη hη1 t ht
  rw [gronwallBound_split δ μ (ε + η), add_mul, ← add_assoc, ← gronwallBound_split] at this
  simp only [hφ, hg] at this
  linarith

end ODE

end Englib
