/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Checked trajectories of differential equations

A solver computes the trajectory of a system `x' = F(t, x)` (a tank draining, a reactor heating, a
control loop settling) as points joined by straight lines. This file bounds how far *every* true
solution can be from such a line, on one time step, without trusting the solver.

On a step from `a` to `b` the solver's line is `y(t) = y₀ + (t − a) d`. If

* the line nearly solves the equation: `‖F(t, y(t)) − d‖ ≤ ε` (the *defect*),
* `F` changes by at most `K` times the change of `x` within a distance `R` of the line,
* the true solution starts within `δ` of `y₀`,

then the true solution stays within the Grönwall bound `δ e^{K s} + ε (e^{K s} − 1) / K`
(`s = t − a`) of the line, as long as this bound stays below `R` up to `b`.

## Main statements

* `ODE.tube_bound`: **every true solution stays within the Grönwall bound of the line on the
  step**.

## Implementation notes

The proof is Mathlib's Grönwall inequality plus a "continuous induction": the set of times where
the bound holds is closed, and it always reaches a little further, because while the solution is
within `R` of the line the Lipschitz bound applies. Any norm works; checkers use the largest
component (`Fin n → ℝ`).

## Tags

ordinary differential equation, Grönwall, validated integration, a posteriori error, trajectory
-/

open Set Filter Topology

namespace Englib

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The solver's line on a step: `y₀ + (t − a) d`. -/
def line (y0 d : E) (a t : ℝ) : E := y0 + (t - a) • d

lemma hasDerivWithinAt_line (y0 d : E) (a t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (line y0 d a) d s t := by
  have h := ((hasDerivAt_id t).sub_const a).smul_const d
  simp only [one_smul] at h
  exact (h.const_add y0).hasDerivWithinAt

lemma continuous_line (y0 d : E) (a : ℝ) : Continuous (line y0 d a) := by
  unfold line; fun_prop

/-- **Every true solution stays within the Grönwall bound of the solver's line on the step.** -/
theorem tube_bound {F : ℝ → E → E} {x : ℝ → E} {y0 d : E} {a b δ K ε R : ℝ} (hab : a ≤ b)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hdef : ∀ t ∈ Icc a b, ‖F t (line y0 d a t) - d‖ ≤ ε)
    (hlip : ∀ t ∈ Icc a b, ∀ z, ‖z - line y0 d a t‖ ≤ R →
      ‖F t z - F t (line y0 d a t)‖ ≤ K * ‖z - line y0 d a t‖)
    (hend : gronwallBound δ K ε (b - a) < R)
    (hc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (h0 : ‖x a - y0‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - line y0 d a t‖ ≤ gronwallBound δ K ε (t - a) := by
  set g : ℝ → E := fun t => x t - line y0 d a t with hg
  have hgc : ContinuousOn g (Icc a b) := hc.sub (continuous_line y0 d a).continuousOn
  have hga : ‖g a‖ ≤ δ := by simpa [hg, line] using h0
  have mono := gronwallBound_mono hδ hε hK
  -- Grönwall on `[a, t]` while the solution stays within `R` of the line.
  have gron : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ‖g u‖ ≤ R) →
      ∀ u ∈ Icc a t, ‖g u‖ ≤ gronwallBound δ K ε (u - a) := by
    intro t ht hP
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun u => F u (x u) - d)
      (hgc.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => ?_) hga (fun u hu => ?_)
    · exact (hx u ⟨hu.1, hu.2.trans_le ht.2⟩).sub (hasDerivWithinAt_line y0 d a u _)
    · have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.le.trans ht.2⟩
      have h1 := hlip u hu' (x u) (hP u ⟨hu.1, hu.2.le⟩)
      have h2 := hdef u hu'
      calc ‖F u (x u) - d‖
          ≤ ‖F u (x u) - F u (line y0 d a u)‖ + ‖F u (line y0 d a u) - d‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * ‖g u‖ + ε := add_le_add h1 h2
  set R' := gronwallBound δ K ε (b - a) with hR'def
  have hR' : ∀ u ∈ Icc a b, gronwallBound δ K ε (u - a) ≤ R' := fun u hu =>
    mono (by linarith [hu.2])
  -- Continuous induction on `s = {t | ‖g t‖ ≤ R'}`.
  have hs : IsClosed ({t | ‖g t‖ ≤ R'} ∩ Icc a b) := by
    have := (continuous_norm.comp_continuousOn hgc).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := R'))
    rw [Set.inter_comm]
    exact this
  have key : Icc a b ⊆ {t | ‖g t‖ ≤ R'} := by
    refine hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ ?_
    · change ‖g a‖ ≤ R'
      have := hR' a ⟨le_rfl, hab⟩
      rw [sub_self, gronwallBound_x0] at this
      exact hga.trans this
    · intro t ht hsub
      have htb : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      have hgt : ‖g t‖ < R := lt_of_le_of_lt (hsub ⟨ht.1, le_rfl⟩) hend
      -- `‖g‖ < R` a little beyond `t`.
      have hcw : ContinuousWithinAt (fun u => ‖g u‖) (Icc a b) t := (hgc t htb).norm
      have hW : {u | ‖g u‖ < R} ∈ 𝓝[Icc a b] t :=
        hcw.preimage_mem_nhdsWithin (Iio_mem_nhds hgt)
      have hW' : {u | ‖g u‖ < R} ∈ 𝓝[>] t := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
        exact nhdsWithin_mono t (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hW
      obtain ⟨u, hu, hsubu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1
        (Filter.inter_mem hW' (Ioo_mem_nhdsGT ht.2)))
      refine mem_of_superset (Ioo_mem_nhdsGT hu) fun v hv => ?_
      have hvb : v ∈ Icc a b := ⟨ht.1.trans hv.1.le, (hsubu hv).2.2.le⟩
      have hP : ∀ w ∈ Icc a v, ‖g w‖ ≤ R := by
        intro w hw
        rcases le_or_gt w t with hwt | hwt
        · exact (hsub ⟨hw.1, hwt⟩).trans hend.le
        · exact ((hsubu ⟨hwt, hw.2.trans_lt hv.2⟩).1).le
      exact (gron v hvb hP v ⟨hvb.1, le_rfl⟩).trans (hR' v hvb)
  intro t ht
  exact gron t ht (fun u hu => (key ⟨hu.1, hu.2.trans ht.2⟩).trans hend.le) t ⟨ht.1, le_rfl⟩

/-! ### Errors that shrink: the one-sided bound -/

/-- The growth part of the Grönwall bound: `(e^{K x} − 1) / K` (`x` when `K = 0`). -/
lemma gronwallBound_split (δ K ε x : ℝ) :
    gronwallBound δ K ε x = δ * Real.exp (K * x) + ε * gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

lemma one_add_mul_gronwallBound (K x : ℝ) :
    1 + K * gronwallBound 0 K 1 x = Real.exp (K * x) := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK]; field_simp; ring

/-- The growth part is increasing in time, for any sign of `K`. -/
lemma gronwallBound_zero_one_mono (K : ℝ) : Monotone (gronwallBound 0 K 1) := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_gronwallBound 0 K 1 x).differentiableAt)
    fun x => ?_
  rw [(hasDerivAt_gronwallBound 0 K 1 x).deriv]
  have := one_add_mul_gronwallBound K x
  have := Real.exp_pos (K * x)
  linarith

lemma gronwallBound_zero_one_nonneg (K : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gronwallBound 0 K 1 x := by
  have := gronwallBound_zero_one_mono K hx
  rwa [gronwallBound_x0] at this

/-- On `[0, h]` the Grönwall bound lies between its two end values, for any sign of `K`. -/
lemma gronwallBound_le_max {δ K ε x h : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ h) :
    gronwallBound δ K ε x ≤ max δ (gronwallBound δ K ε h) := by
  have e : ∀ y, gronwallBound δ K ε y = δ + (K * δ + ε) * gronwallBound 0 K 1 y := by
    intro y
    rw [gronwallBound_split, ← one_add_mul_gronwallBound]; ring
  have c0 := gronwallBound_zero_one_nonneg K hx0
  have c1 := gronwallBound_zero_one_mono K hxh
  rw [e, e]
  rcases le_total 0 (K * δ + ε) with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- The slope of the norm is at most the norm of the slope. -/
lemma slope_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) {x z : ℝ}
    (hz : x < z) : slope (fun t => ‖g t‖) x z ≤ ‖slope g x z‖ := by
  have hp : 0 < z - x := sub_pos.2 hz
  rw [slope_def_field, slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hp, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.2 hp.le)

/-- **Errors that shrink.** On a step from `a` to `b` with the solver's line `y`, suppose

* the line nearly solves the equation: `‖F(t, y(t)) − d‖ ≤ ε`;
* within `R` of the line, along any largest component `i` of `z − y`, the equation pulls back
  with rate `μ`: `(zᵢ − yᵢ)(Fᵢ(t, z) − Fᵢ(t, y)) ≤ μ ‖z − y‖²` (`μ < 0` when the system damps
  errors; this is a *logarithmic norm* bound for the largest-component norm);
* the true solution starts within `δ > 0` of the line, and the Grönwall bound with rate `μ`
  stays at most `R' < R` on the step.

Then **the true solution stays within `gronwallBound δ μ ε (t − a)` of the line**, which shrinks
over time when `μ < 0`. -/
theorem tube_bound_max {n : ℕ} {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    {y0 d : Fin n → ℝ} {a b δ μ ε R R' : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdef : ∀ t ∈ Icc a b, ‖F t (line y0 d a t) - d‖ ≤ ε)
    (hone : ∀ t ∈ Icc a b, ∀ z, ‖z - line y0 d a t‖ ≤ R → ∀ i,
      |z i - line y0 d a t i| = ‖z - line y0 d a t‖ →
      (z i - line y0 d a t i) * (F t z i - F t (line y0 d a t) i) ≤
        μ * ‖z - line y0 d a t‖ ^ 2)
    (hR' : ∀ t ∈ Icc a b, gronwallBound δ μ ε (t - a) ≤ R') (hRR : R' < R)
    (hc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (h0 : ‖x a - y0‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - line y0 d a t‖ ≤ gronwallBound δ μ ε (t - a) := by
  set g : ℝ → Fin n → ℝ := fun t => x t - line y0 d a t with hg
  set φ : ℝ → ℝ := fun t => ‖g t‖ with hφ
  have hgc : ContinuousOn g (Icc a b) := hc.sub (continuous_line y0 d a).continuousOn
  have hga : ‖g a‖ ≤ δ := by simpa [hg, line] using h0
  have hgd : ∀ t ∈ Ico a b, HasDerivWithinAt g (F t (x t) - d) (Ici t) t := fun t ht =>
    (hx t ht).sub (hasDerivWithinAt_line y0 d a t _)
  set C := gronwallBound 0 μ 1 (b - a)
  have hC : 0 ≤ C := gronwallBound_zero_one_nonneg μ (by linarith)
  -- For each `η > 0`: `φ ≤ B_η`, with `B_η = gronwallBound δ μ (ε + η)`.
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
    set f' : ℝ → ℝ := fun t => if φ t = B t then μ * B t + ε else ‖F t (x t) - d‖ with hf'
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := φ) (f' := f')
      (continuous_norm.comp_continuousOn hgc : ContinuousOn φ (Icc a b)) ?_ ?_
      (fun t _ => (hBd t).continuousAt.continuousWithinAt) (fun t _ => (hBd t).hasDerivWithinAt) ?_
    · intro t ht r hr
      have hgt := hgd t ht
      by_cases hcon : φ t = B t
      · simp only [hf', hcon, ite_true] at hr
        have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
        have hpos : 0 < φ t := hcon ▸ hBpos t htI
        refine Filter.Eventually.frequently ?_
        -- Each component stays below `φ t + r (z − t)` just after `t`.
        have comp : ∀ i, ∀ᶠ z in 𝓝[>] t, |g z i| < φ t + r * (z - t) := by
          intro i
          have hgi : HasDerivWithinAt (fun z => g z i) ((F t (x t) - d) i) (Ici t) t :=
            (hasDerivWithinAt_pi.1 hgt) i
          have hlin : Tendsto (fun z => φ t + r * (z - t)) (𝓝[>] t) (𝓝 (φ t + r * (t - t))) :=
            (tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).const_mul r)).mono_left
              nhdsWithin_le_nhds
          have hcont : Tendsto (fun z => φ t + r * (z - t) + g z i) (𝓝[>] t)
              (𝓝 (φ t + r * (t - t) + g t i)) :=
            hlin.add hgi.Ioi_of_Ici.continuousWithinAt.tendsto
          have hcont' : Tendsto (fun z => φ t + r * (z - t) - g z i) (𝓝[>] t)
              (𝓝 (φ t + r * (t - t) - g t i)) :=
            hlin.sub hgi.Ioi_of_Ici.continuousWithinAt.tendsto
          simp only [sub_self, mul_zero, add_zero] at hcont hcont'
          have hle : |g t i| ≤ φ t := by
            have := norm_le_pi_norm (g t) i
            rwa [Real.norm_eq_abs] at this
          rcases lt_or_eq_of_le hle with hlt | heq
          · -- an inactive component: by continuity
            have e1 := hcont.eventually (lt_mem_nhds (by linarith [neg_abs_le (g t i)] :
              (0 : ℝ) < φ t + g t i))
            have e2 := hcont'.eventually (lt_mem_nhds (by linarith [le_abs_self (g t i)] :
              (0 : ℝ) < φ t - g t i))
            filter_upwards [e1, e2] with z h1 h2
            rw [abs_lt]; constructor <;> linarith
          · -- an active component: the one-sided bound
            have hz : ‖x t - line y0 d a t‖ ≤ R := by
              have := hBR t htI
              rw [← hcon] at this
              exact this
            have hO := hone t htI (x t) hz i heq
            have hD := hdef t htI
            have hDi : |F t (line y0 d a t) i - d i| ≤ ε := by
              have := norm_le_pi_norm (F t (line y0 d a t) - d) i
              rw [Real.norm_eq_abs, Pi.sub_apply] at this
              exact this.trans hD
            set s := g t i with hs
            have hs0 : s ≠ 0 := by
              intro h0'; rw [h0', abs_zero] at heq; linarith
            -- `sign(s) · g'ᵢ ≤ μ φ + ε`
            have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * s = φ t →
                σ * (F t (x t) - d) i ≤ μ * B t + ε := by
              intro σ hσ hσs
              have e : σ * (F t (x t) - d) i = σ * (F t (x t) i - F t (line y0 d a t) i) +
                  σ * (F t (line y0 d a t) i - d i) := by simp only [Pi.sub_apply]; ring
              have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
              have p2 : σ * (F t (line y0 d a t) i - d i) ≤ ε := by
                have := le_abs_self (σ * (F t (line y0 d a t) i - d i))
                rw [abs_mul, hσ1, one_mul] at this
                linarith
              have p1 : σ * (F t (x t) i - F t (line y0 d a t) i) ≤ μ * φ t := by
                have hsφ : s = σ * φ t := by
                  rcases hσ with h | h <;> subst h <;> linarith
                have hO' : s * (F t (x t) i - F t (line y0 d a t) i) ≤ μ * φ t ^ 2 := hO
                rw [hsφ] at hO'
                have : φ t * (σ * (F t (x t) i - F t (line y0 d a t) i)) ≤ φ t * (μ * φ t) := by
                  nlinarith
                exact le_of_mul_le_mul_left this hpos
              rw [e, ← hcon]
              linarith
            have one_side : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * s = φ t →
                ∀ᶠ z in 𝓝[>] t, σ * g z i < φ t + r * (z - t) := by
              intro σ hσ hσs
              have hd := (hgi.const_mul σ).Ioi_of_Ici.limsup_slope_le' (lt_irrefl t)
                ((key σ hσ hσs).trans_lt hr)
              filter_upwards [hd, self_mem_nhdsWithin] with z hz hzt
              have hzt' : 0 < z - t := sub_pos.2 hzt
              rw [slope_def_field, div_lt_iff₀ hzt'] at hz
              linarith
            have hsσ : (s = φ t ∧ (1 : ℝ) * s = φ t) ∨ (-s = φ t ∧ (-1 : ℝ) * s = φ t) := by
              rcases abs_choice s with h | h
              · left; rw [← h, heq]; simp
              · right
                have h2 : -s = φ t := by rw [← h]; exact heq
                exact ⟨h2, by rw [neg_one_mul]; exact h2⟩
            rcases hsσ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
            · have A := one_side 1 (Or.inl rfl) h1'
              have e2 := hcont.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < φ t + g t i))
              filter_upwards [A, e2] with z hA hB2
              rw [abs_lt]; constructor <;> linarith
            · have A := one_side (-1) (Or.inr rfl) h1'
              have e2 := hcont'.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < φ t - g t i))
              filter_upwards [A, e2] with z hA hB2
              rw [abs_lt]; constructor <;> linarith
        have hall := Filter.eventually_all.2 comp
        have hposr : ∀ᶠ z in 𝓝[>] t, 0 < φ t + r * (z - t) := by
          have : Tendsto (fun z => φ t + r * (z - t)) (𝓝[>] t) (𝓝 (φ t + r * (t - t))) :=
            (tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).const_mul r)).mono_left
              nhdsWithin_le_nhds
          simp only [sub_self, mul_zero, add_zero] at this
          exact this.eventually (lt_mem_nhds hpos)
        filter_upwards [hall, hposr, self_mem_nhdsWithin] with z hz hzp hzt
        have hzt' : 0 < z - t := sub_pos.2 hzt
        have hn : φ z < φ t + r * (z - t) :=
          (pi_norm_lt_iff hzp).2 fun i => by rw [Real.norm_eq_abs]; exact hz i
        rw [slope_def_field, div_lt_iff₀ hzt']
        linarith
      · simp only [hf', hcon, ite_false] at hr
        have hd := hgt.Ioi_of_Ici
        rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
        have hn := (continuous_norm.tendsto _).comp hd
        refine Filter.Eventually.frequently ?_
        filter_upwards [hn.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz hzt
        exact (slope_norm_le g hzt).trans_lt hz
    · simp only [hφ, sub_self, gronwallBound_x0]; exact hga
    · intro t _ hcon
      have e : f' t = μ * B t + ε := by
        simp only [hf']; rw [ite_eq_left_iff.2 (fun h => absurd hcon h)]
      rw [e]
      linarith
  -- Let `η` go to `0`.
  intro t ht
  have hCt : 0 ≤ gronwallBound 0 μ 1 (t - a) := gronwallBound_zero_one_nonneg μ (by linarith [ht.1])
  refine le_of_forall_pos_lt_add fun ε' hε' => ?_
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
  linarith


/-- The same for any path `y` with derivative `y'` (not only the solver's lines). -/
theorem tube_bound_max_path {n : ℕ} {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    {y y' : ℝ → Fin n → ℝ} {a b δ μ ε R R' : ℝ} (hab : a ≤ b)
    (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdef : ∀ t ∈ Icc a b, ‖F t (y t) - y' t‖ ≤ ε)
    (hone : ∀ t ∈ Icc a b, ∀ z, ‖z - y t‖ ≤ R → ∀ i,
      |z i - y t i| = ‖z - y t‖ →
      (z i - y t i) * (F t z i - F t (y t) i) ≤
        μ * ‖z - y t‖ ^ 2)
    (hR' : ∀ t ∈ Icc a b, gronwallBound δ μ ε (t - a) ≤ R') (hRR : R' < R)
    (hc : ContinuousOn x (Icc a b)) (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (h0 : ‖x a - y a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound δ μ ε (t - a) := by
  set g : ℝ → Fin n → ℝ := fun t => x t - y t with hg
  set φ : ℝ → ℝ := fun t => ‖g t‖ with hφ
  have hgc : ContinuousOn g (Icc a b) := hc.sub hyc
  have hga : ‖g a‖ ≤ δ := by simpa [hg] using h0
  have hgd : ∀ t ∈ Ico a b, HasDerivWithinAt g (F t (x t) - y' t) (Ici t) t := fun t ht =>
    (hx t ht).sub (hy t ht)
  set C := gronwallBound 0 μ 1 (b - a)
  have hC : 0 ≤ C := gronwallBound_zero_one_nonneg μ (by linarith)
  -- For each `η > 0`: `φ ≤ B_η`, with `B_η = gronwallBound δ μ (ε + η)`.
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
    set f' : ℝ → ℝ := fun t => if φ t = B t then μ * B t + ε else ‖F t (x t) - y' t‖ with hf'
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := φ) (f' := f')
      (continuous_norm.comp_continuousOn hgc : ContinuousOn φ (Icc a b)) ?_ ?_
      (fun t _ => (hBd t).continuousAt.continuousWithinAt) (fun t _ => (hBd t).hasDerivWithinAt) ?_
    · intro t ht r hr
      have hgt := hgd t ht
      by_cases hcon : φ t = B t
      · simp only [hf', hcon, ite_true] at hr
        have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
        have hpos : 0 < φ t := hcon ▸ hBpos t htI
        refine Filter.Eventually.frequently ?_
        -- Each component stays below `φ t + r (z − t)` just after `t`.
        have comp : ∀ i, ∀ᶠ z in 𝓝[>] t, |g z i| < φ t + r * (z - t) := by
          intro i
          have hgi : HasDerivWithinAt (fun z => g z i) ((F t (x t) - y' t) i) (Ici t) t :=
            (hasDerivWithinAt_pi.1 hgt) i
          have hlin : Tendsto (fun z => φ t + r * (z - t)) (𝓝[>] t) (𝓝 (φ t + r * (t - t))) :=
            (tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).const_mul r)).mono_left
              nhdsWithin_le_nhds
          have hcont : Tendsto (fun z => φ t + r * (z - t) + g z i) (𝓝[>] t)
              (𝓝 (φ t + r * (t - t) + g t i)) :=
            hlin.add hgi.Ioi_of_Ici.continuousWithinAt.tendsto
          have hcont' : Tendsto (fun z => φ t + r * (z - t) - g z i) (𝓝[>] t)
              (𝓝 (φ t + r * (t - t) - g t i)) :=
            hlin.sub hgi.Ioi_of_Ici.continuousWithinAt.tendsto
          simp only [sub_self, mul_zero, add_zero] at hcont hcont'
          have hle : |g t i| ≤ φ t := by
            have := norm_le_pi_norm (g t) i
            rwa [Real.norm_eq_abs] at this
          rcases lt_or_eq_of_le hle with hlt | heq
          · -- an inactive component: by continuity
            have e1 := hcont.eventually (lt_mem_nhds (by linarith [neg_abs_le (g t i)] :
              (0 : ℝ) < φ t + g t i))
            have e2 := hcont'.eventually (lt_mem_nhds (by linarith [le_abs_self (g t i)] :
              (0 : ℝ) < φ t - g t i))
            filter_upwards [e1, e2] with z h1 h2
            rw [abs_lt]; constructor <;> linarith
          · -- an active component: the one-sided bound
            have hz : ‖x t - y t‖ ≤ R := by
              have := hBR t htI
              rw [← hcon] at this
              exact this
            have hO := hone t htI (x t) hz i heq
            have hD := hdef t htI
            have hDi : |F t (y t) i - y' t i| ≤ ε := by
              have := norm_le_pi_norm (F t (y t) - y' t) i
              rw [Real.norm_eq_abs, Pi.sub_apply] at this
              exact this.trans hD
            set s := g t i with hs
            have hs0 : s ≠ 0 := by
              intro h0'; rw [h0', abs_zero] at heq; linarith
            -- `sign(s) · g'ᵢ ≤ μ φ + ε`
            have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * s = φ t →
                σ * (F t (x t) - y' t) i ≤ μ * B t + ε := by
              intro σ hσ hσs
              have e : σ * (F t (x t) - y' t) i = σ * (F t (x t) i - F t (y t) i) +
                  σ * (F t (y t) i - y' t i) := by simp only [Pi.sub_apply]; ring
              have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
              have p2 : σ * (F t (y t) i - y' t i) ≤ ε := by
                have := le_abs_self (σ * (F t (y t) i - y' t i))
                rw [abs_mul, hσ1, one_mul] at this
                linarith
              have p1 : σ * (F t (x t) i - F t (y t) i) ≤ μ * φ t := by
                have hsφ : s = σ * φ t := by
                  rcases hσ with h | h <;> subst h <;> linarith
                have hO' : s * (F t (x t) i - F t (y t) i) ≤ μ * φ t ^ 2 := hO
                rw [hsφ] at hO'
                have : φ t * (σ * (F t (x t) i - F t (y t) i)) ≤ φ t * (μ * φ t) := by
                  nlinarith
                exact le_of_mul_le_mul_left this hpos
              rw [e, ← hcon]
              linarith
            have one_side : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * s = φ t →
                ∀ᶠ z in 𝓝[>] t, σ * g z i < φ t + r * (z - t) := by
              intro σ hσ hσs
              have hd := (hgi.const_mul σ).Ioi_of_Ici.limsup_slope_le' (lt_irrefl t)
                ((key σ hσ hσs).trans_lt hr)
              filter_upwards [hd, self_mem_nhdsWithin] with z hz hzt
              have hzt' : 0 < z - t := sub_pos.2 hzt
              rw [slope_def_field, div_lt_iff₀ hzt'] at hz
              linarith
            have hsσ : (s = φ t ∧ (1 : ℝ) * s = φ t) ∨ (-s = φ t ∧ (-1 : ℝ) * s = φ t) := by
              rcases abs_choice s with h | h
              · left; rw [← h, heq]; simp
              · right
                have h2 : -s = φ t := by rw [← h]; exact heq
                exact ⟨h2, by rw [neg_one_mul]; exact h2⟩
            rcases hsσ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
            · have A := one_side 1 (Or.inl rfl) h1'
              have e2 := hcont.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < φ t + g t i))
              filter_upwards [A, e2] with z hA hB2
              rw [abs_lt]; constructor <;> linarith
            · have A := one_side (-1) (Or.inr rfl) h1'
              have e2 := hcont'.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < φ t - g t i))
              filter_upwards [A, e2] with z hA hB2
              rw [abs_lt]; constructor <;> linarith
        have hall := Filter.eventually_all.2 comp
        have hposr : ∀ᶠ z in 𝓝[>] t, 0 < φ t + r * (z - t) := by
          have : Tendsto (fun z => φ t + r * (z - t)) (𝓝[>] t) (𝓝 (φ t + r * (t - t))) :=
            (tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).const_mul r)).mono_left
              nhdsWithin_le_nhds
          simp only [sub_self, mul_zero, add_zero] at this
          exact this.eventually (lt_mem_nhds hpos)
        filter_upwards [hall, hposr, self_mem_nhdsWithin] with z hz hzp hzt
        have hzt' : 0 < z - t := sub_pos.2 hzt
        have hn : φ z < φ t + r * (z - t) :=
          (pi_norm_lt_iff hzp).2 fun i => by rw [Real.norm_eq_abs]; exact hz i
        rw [slope_def_field, div_lt_iff₀ hzt']
        linarith
      · simp only [hf', hcon, ite_false] at hr
        have hd := hgt.Ioi_of_Ici
        rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)] at hd
        have hn := (continuous_norm.tendsto _).comp hd
        refine Filter.Eventually.frequently ?_
        filter_upwards [hn.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz hzt
        exact (slope_norm_le g hzt).trans_lt hz
    · simp only [hφ, sub_self, gronwallBound_x0]; exact hga
    · intro t _ hcon
      have e : f' t = μ * B t + ε := by
        simp only [hf']; rw [ite_eq_left_iff.2 (fun h => absurd hcon h)]
      rw [e]
      linarith
  -- Let `η` go to `0`.
  intro t ht
  have hCt : 0 ≤ gronwallBound 0 μ 1 (t - a) := gronwallBound_zero_one_nonneg μ (by linarith [ht.1])
  refine le_of_forall_pos_lt_add fun ε' hε' => ?_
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
  linarith

end ODE

end Englib
