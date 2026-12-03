/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Electrical.Circuits.Network
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# From phasors to voltages and currents in time

A phasor `(a, b)` at the angular frequency `ω` stands for `a cos (ω t) - b sin (ω t)`.

## Main definitions

* `Circuit.wave`: the value in time.

## Main statements

* `Circuit.Solves.wave_node`: Kirchhoff's current law **at every moment**.
* `Circuit.Solves.wave_ohm`: each branch obeys `v = R i + L di/dt` at every moment.
* `Circuit.wave_capacitor`: a negative reactance `-1 / (ω c)` is a capacitor, `c dv/dt = i`.
* `Circuit.abs_wave_le`: the value never exceeds the size of the phasor.
* `Circuit.Check.abs_current_le`: the current limit holds at every moment.

## Implementation notes

Steady state only: switching on is in `Electrical.Circuits.Transient`.

## Tags

phasor, alternating current, waveform, inductor, capacitor
-/

open Finset

namespace Englib

namespace Circuit

/-- Value in time of the phasor `(a, b)`. -/
noncomputable def wave (ω a b t : ℝ) : ℝ := a * Real.cos (ω * t) - b * Real.sin (ω * t)

/-- Rate of change: multiply the phasor by `ω` and turn it by a quarter. -/
theorem hasDerivAt_wave (ω a b t : ℝ) :
    HasDerivAt (wave ω a b) (wave ω (-(ω * b)) (ω * a) t) t := by
  have hl : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact ((hl.cos.const_mul a).sub (hl.sin.const_mul b)).congr_deriv (by unfold wave; ring)

/-- The value never exceeds the size of the phasor. -/
theorem abs_wave_le {ω a b m : ℝ} (hm : 0 ≤ m) (h : a ^ 2 + b ^ 2 ≤ m ^ 2) (t : ℝ) :
    |wave ω a b t| ≤ m := by
  refine abs_le_of_sq_le_sq ?_ hm
  have e := Real.sin_sq_add_cos_sq (ω * t)
  have k : wave ω a b t ^ 2 + (a * Real.sin (ω * t) + b * Real.cos (ω * t)) ^ 2 =
      a ^ 2 + b ^ 2 := by
    unfold wave
    linear_combination (a ^ 2 + b ^ 2) * e
  have := sq_nonneg (a * Real.sin (ω * t) + b * Real.cos (ω * t))
  linarith

/-- **Capacitor**: current `(a, b)` through the reactance `-1 / (ω c)`, whose voltage is
`(b, -a) / (ω c)`. -/
theorem wave_capacitor {ω c : ℝ} (hω : ω ≠ 0) (hc : c ≠ 0) (a b t : ℝ) :
    HasDerivAt (wave ω (b / (ω * c)) (-a / (ω * c))) (wave ω a b t / c) t :=
  (hasDerivAt_wave ω _ _ t).congr_deriv (by unfold wave; field_simp)

variable {n : ℕ} {C : Circuit n ℝ} {s : C.State}

/-- **Kirchhoff's current law at every moment.** -/
theorem Solves.wave_node (h : C.Solves s) (ω t : ℝ) :
    C.graph.Conserves (fun j => wave ω (s.iRe j) (s.iIm j) t)
      (fun i => wave ω (C.injRe i) (C.injIm i) t) := by
  intro i
  simp only [wave]
  rw [← h.nodeRe i, ← h.nodeIm i]
  unfold FinGraph.netOutflow
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **A branch at every moment**: the voltage across it is `R i + L di/dt`, where the reactance
is `ω L`. -/
theorem Solves.wave_ohm (h : C.Solves s) {ω L : ℝ} (j : Fin C.graph.numEdges)
    (hL : C.reac j = ω * L) (t : ℝ) :
    ∃ i' : ℝ, HasDerivAt (wave ω (s.iRe j) (s.iIm j)) i' t ∧
      wave ω (s.vRe (C.graph.edge j).u) (s.vIm (C.graph.edge j).u) t -
        wave ω (s.vRe (C.graph.edge j).v) (s.vIm (C.graph.edge j).v) t +
        wave ω (C.srcRe j) (C.srcIm j) t =
      C.res j * wave ω (s.iRe j) (s.iIm j) t + L * i' := by
  refine ⟨_, hasDerivAt_wave ω _ _ t, ?_⟩
  have h1 := h.ohmRe j
  have h2 := h.ohmIm j
  rw [hL] at h1 h2
  unfold wave
  linear_combination Real.cos (ω * t) * h1 - Real.sin (ω * t) * h2

/-- **The current limit holds at every moment.** -/
theorem Check.abs_current_le {C : Circuit n ℚ} {g : Fin n} {s : C.State} {l : C.Limits}
    {t : C.toReal.State} (h : C.Check g s l) (ht : C.toReal.Solves t)
    (j : Fin C.graph.numEdges) (ω x : ℝ) : |wave ω (t.iRe j) (t.iIm j) x| ≤ l.current j :=
  abs_wave_le (by exact_mod_cast (h.current j).1) (h.current_le ht j) x

end Circuit

end Englib
