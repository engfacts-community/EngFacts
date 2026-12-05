/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Ring.Lemmas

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

end ODE

end Englib
