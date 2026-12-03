/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.FlowNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electric circuits: direct and alternating current

Each branch has a resistance, a reactance (coils and capacitors) and a voltage source in series.
Voltages and currents are pairs of numbers (real and imaginary part of a phasor). In direct
current the imaginary parts and the reactances are zero.

## Main definitions

* `Circuit`, `Circuit.State`; `Circuit.Solves`: Kirchhoff's and Ohm's laws.
* `Circuit.Check`: the laws, and limits on currents and voltages. Decidable over `ℚ`.

## Main statements

* `Circuit.Solves.active_power`, `reactive_power`: **power balance**.
* `Circuit.Solves.current_unique`, `voltage_unique`: **a circuit with positive resistances has
  only one answer**.
* `Circuit.Check.current_le`, `voltage_le`: every real answer is within the limits.

## Implementation notes

Linear parts, one frequency, steady state. Every branch needs a positive resistance: without it
the answer may not be unique (resonance). Transformers, diodes and transistors are not covered.

## Tags

circuit, Kirchhoff, Ohm, phasor, alternating current, power balance
-/

open Finset

namespace Englib

/-- A linear circuit with `n` nodes over `K`. -/
structure Circuit (n : ℕ) (K : Type) where
  /-- Branches, each from `u` to `v`. -/
  graph : FinGraph n
  /-- Resistance of each branch. -/
  res : Fin graph.numEdges → K
  /-- Reactance: positive for a coil, negative for a capacitor. -/
  reac : Fin graph.numEdges → K
  /-- Voltage source, pushing current from `u` to `v`: real part. -/
  srcRe : Fin graph.numEdges → K
  /-- Voltage source: imaginary part. -/
  srcIm : Fin graph.numEdges → K
  /-- Current fed into each node from outside: real part. -/
  injRe : Fin n → K
  /-- Current fed into each node: imaginary part. -/
  injIm : Fin n → K

namespace Circuit

variable {n : ℕ} {K : Type}

/-- Voltages of the nodes and currents of the branches. -/
structure State (C : Circuit n K) where
  /-- Voltage of each node: real part. -/
  vRe : Fin n → K
  /-- Voltage: imaginary part. -/
  vIm : Fin n → K
  /-- Current of each branch, from `u` to `v`: real part. -/
  iRe : Fin C.graph.numEdges → K
  /-- Current: imaginary part. -/
  iIm : Fin C.graph.numEdges → K

section Laws

variable [Field K] (C : Circuit n K)

/-- Kirchhoff's and Ohm's laws. -/
structure Solves (s : C.State) : Prop where
  /-- Kirchhoff's current law, real part. -/
  nodeRe : C.graph.Conserves s.iRe C.injRe
  /-- Kirchhoff's current law, imaginary part. -/
  nodeIm : C.graph.Conserves s.iIm C.injIm
  /-- Ohm's law, real part. -/
  ohmRe : ∀ j, s.vRe (C.graph.edge j).u - s.vRe (C.graph.edge j).v + C.srcRe j =
    C.res j * s.iRe j - C.reac j * s.iIm j
  /-- Ohm's law, imaginary part. -/
  ohmIm : ∀ j, s.vIm (C.graph.edge j).u - s.vIm (C.graph.edge j).v + C.srcIm j =
    C.res j * s.iIm j + C.reac j * s.iRe j

/-- The laws are checked exactly. -/
instance decidableSolves [DecidableEq K] (s : C.State) : Decidable (C.Solves s) :=
  decidable_of_iff (C.graph.Conserves s.iRe C.injRe ∧ C.graph.Conserves s.iIm C.injIm ∧
      (∀ j, s.vRe (C.graph.edge j).u - s.vRe (C.graph.edge j).v + C.srcRe j =
        C.res j * s.iRe j - C.reac j * s.iIm j) ∧
      ∀ j, s.vIm (C.graph.edge j).u - s.vIm (C.graph.edge j).v + C.srcIm j =
        C.res j * s.iIm j + C.reac j * s.iRe j)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

variable {C} {s t : C.State}

/-- **Active power**: what the resistances turn into heat is what the sources give. -/
theorem Solves.active_power (h : C.Solves s) :
    ∑ j, C.res j * (s.iRe j ^ 2 + s.iIm j ^ 2) =
      ∑ j, (C.srcRe j * s.iRe j + C.srcIm j * s.iIm j) +
        ∑ i, (s.vRe i * C.injRe i + s.vIm i * C.injIm i) := by
  rw [sum_add_distrib (f := fun i => s.vRe i * C.injRe i), ← h.nodeRe.tellegen s.vRe,
    ← h.nodeIm.tellegen s.vIm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination -(s.iRe j) * h.ohmRe j - s.iIm j * h.ohmIm j

/-- **Reactive power** balances too. -/
theorem Solves.reactive_power (h : C.Solves s) :
    ∑ j, C.reac j * (s.iRe j ^ 2 + s.iIm j ^ 2) =
      ∑ j, (C.srcIm j * s.iRe j - C.srcRe j * s.iIm j) +
        ∑ i, (s.vIm i * C.injRe i - s.vRe i * C.injIm i) := by
  rw [sum_sub_distrib (f := fun i => s.vIm i * C.injRe i), ← h.nodeRe.tellegen s.vIm,
    ← h.nodeIm.tellegen s.vRe, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination -(s.iRe j) * h.ohmIm j + s.iIm j * h.ohmRe j

private theorem tellegen_sub {q₁ q₂ : Fin C.graph.numEdges → K} {f : Fin n → K}
    (h1 : C.graph.Conserves q₁ f) (h2 : C.graph.Conserves q₂ f) (p : Fin n → K) :
    ∑ j, (q₁ j - q₂ j) * (p (C.graph.edge j).u - p (C.graph.edge j).v) = 0 := by
  simp only [sub_mul (q₁ _), sum_sub_distrib]
  rw [h1.tellegen p, h2.tellegen p, sub_self]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Only one answer**: the currents are determined. -/
theorem Solves.current_unique (hs : C.Solves s) (ht : C.Solves t) (hR : ∀ j, 0 < C.res j)
    (j : Fin C.graph.numEdges) : s.iRe j = t.iRe j ∧ s.iIm j = t.iIm j := by
  have e : ∑ j, C.res j * ((s.iRe j - t.iRe j) ^ 2 + (s.iIm j - t.iIm j) ^ 2) = 0 := by
    have k1 := tellegen_sub hs.nodeRe ht.nodeRe (fun i => s.vRe i - t.vRe i)
    have k2 := tellegen_sub hs.nodeIm ht.nodeIm (fun i => s.vIm i - t.vIm i)
    have k := congrArg₂ (· + ·) k1 k2
    simp only [← sum_add_distrib, add_zero] at k
    refine Eq.trans (sum_congr rfl fun j _ => ?_) k
    linear_combination
      (s.iRe j - t.iRe j) * (ht.ohmRe j - hs.ohmRe j) +
        (s.iIm j - t.iIm j) * (ht.ohmIm j - hs.ohmIm j)
  have hn : ∀ j ∈ univ, 0 ≤ C.res j * ((s.iRe j - t.iRe j) ^ 2 + (s.iIm j - t.iIm j) ^ 2) :=
    fun j _ => mul_nonneg (hR j).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h0 := (sum_eq_zero_iff_of_nonneg hn).mp e j (mem_univ j)
  have h1 := (mul_eq_zero.mp h0).resolve_left (hR j).ne'
  have a := sq_nonneg (s.iRe j - t.iRe j)
  have b := sq_nonneg (s.iIm j - t.iIm j)
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)),
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))⟩

/-- **Only one answer**: the voltages are determined too, in a connected circuit where one node
has a given voltage. -/
theorem Solves.voltage_unique (hs : C.Solves s) (ht : C.Solves t) (hR : ∀ j, 0 < C.res j)
    {g : Fin n} (hc : C.graph.ConnectedFrom g) (h1 : s.vRe g = t.vRe g)
    (h2 : s.vIm g = t.vIm g) (i : Fin n) : s.vRe i = t.vRe i ∧ s.vIm i = t.vIm i := by
  have edge : ∀ j, s.vRe (C.graph.edge j).u - s.vRe (C.graph.edge j).v =
        t.vRe (C.graph.edge j).u - t.vRe (C.graph.edge j).v ∧
      s.vIm (C.graph.edge j).u - s.vIm (C.graph.edge j).v =
        t.vIm (C.graph.edge j).u - t.vIm (C.graph.edge j).v := fun j => by
    obtain ⟨a, b⟩ := hs.current_unique ht hR j
    have k1 := hs.ohmRe j
    have k2 := hs.ohmIm j
    rw [a, b] at k1 k2
    exact ⟨by linear_combination k1 - ht.ohmRe j, by linear_combination k2 - ht.ohmIm j⟩
  have hr := hc i
  induction hr with
  | refl => exact ⟨h1, h2⟩
  | tail _ hadj ih =>
    obtain ⟨e, he, hv⟩ := hadj
    obtain ⟨j, hj⟩ := List.get_of_mem he
    obtain ⟨k1, k2⟩ := edge j
    have hj' : C.graph.edge j = e := hj
    rw [hj'] at k1 k2
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linear_combination ih.1 - k1, by linear_combination ih.2 - k2⟩
    · exact ⟨by linear_combination ih.1 + k1, by linear_combination ih.2 + k2⟩

end Laws

/-- Largest size of each current and voltage (peak values). -/
structure Limits (C : Circuit n ℚ) where
  /-- Limit of each branch current. -/
  current : Fin C.graph.numEdges → ℚ
  /-- Limit of each node voltage. -/
  voltage : Fin n → ℚ

/-- **Exact check**: the laws hold, node `g` has voltage zero and reaches every node,
resistances are positive, limits are respected. -/
structure Check (C : Circuit n ℚ) (g : Fin n) (s : C.State) (l : C.Limits) : Prop where
  /-- The laws. -/
  solves : C.Solves s
  /-- Positive resistances. -/
  res_pos : ∀ j, 0 < C.res j
  /-- Connected. -/
  connected : C.graph.ConnectedFrom g
  /-- Zero voltage at the reference node. -/
  ground : s.vRe g = 0 ∧ s.vIm g = 0
  /-- Currents within the limits. -/
  current : ∀ j, 0 ≤ l.current j ∧ s.iRe j ^ 2 + s.iIm j ^ 2 ≤ l.current j ^ 2
  /-- Voltages within the limits. -/
  voltage : ∀ i, 0 ≤ l.voltage i ∧ s.vRe i ^ 2 + s.vIm i ^ 2 ≤ l.voltage i ^ 2

/-- The same circuit over the real numbers. -/
def toReal (C : Circuit n ℚ) : Circuit n ℝ where
  graph := C.graph
  res j := C.res j
  reac j := C.reac j
  srcRe j := C.srcRe j
  srcIm j := C.srcIm j
  injRe i := C.injRe i
  injIm i := C.injIm i

/-- The same state over the real numbers. -/
def State.toReal {C : Circuit n ℚ} (s : C.State) : C.toReal.State where
  vRe i := s.vRe i
  vIm i := s.vIm i
  iRe j := s.iRe j
  iIm j := s.iIm j

private theorem conserves_toReal (g : FinGraph n) {q : Fin g.numEdges → ℚ} {f : Fin n → ℚ}
    (h : g.Conserves q f) : g.Conserves (fun j => (q j : ℝ)) (fun i => (f i : ℝ)) := by
  intro i
  beta_reduce
  rw [← h i]
  unfold FinGraph.netOutflow
  push_cast
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The laws hold over the real numbers. -/
theorem Solves.toReal {C : Circuit n ℚ} {s : C.State} (h : C.Solves s) :
    C.toReal.Solves s.toReal where
  nodeRe := conserves_toReal C.graph h.nodeRe
  nodeIm := conserves_toReal C.graph h.nodeIm
  ohmRe j := by
    have := h.ohmRe j
    simp only [Circuit.toReal, State.toReal]
    exact_mod_cast this
  ohmIm j := by
    have := h.ohmIm j
    simp only [Circuit.toReal, State.toReal]
    exact_mod_cast this

namespace Check

variable {C : Circuit n ℚ} {g : Fin n} {s : C.State} {l : C.Limits} {t : C.toReal.State}

/-- **Every real answer has its currents within the limits.** -/
theorem current_le (h : C.Check g s l) (ht : C.toReal.Solves t) (j : Fin C.graph.numEdges) :
    t.iRe j ^ 2 + t.iIm j ^ 2 ≤ (l.current j : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := h.solves.toReal.current_unique ht
    (fun j => by simpa [Circuit.toReal] using h.res_pos j) j
  have k : ((s.iRe j : ℝ)) ^ 2 + (s.iIm j : ℝ) ^ 2 ≤ (l.current j : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr (h.current j).2
    simp only [pow_two] at this ⊢
    push_cast at this
    exact this
  rw [← a, ← b]
  exact k

/-- **Every real answer has its voltages within the limits.** -/
theorem voltage_le (h : C.Check g s l) (ht : C.toReal.Solves t) (h1 : t.vRe g = 0)
    (h2 : t.vIm g = 0) (i : Fin n) :
    t.vRe i ^ 2 + t.vIm i ^ 2 ≤ (l.voltage i : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := h.solves.toReal.voltage_unique ht
    (fun j => by simpa [Circuit.toReal] using h.res_pos j) h.connected
    (by simp [State.toReal, h.ground.1, h1]) (by simp [State.toReal, h.ground.2, h2]) i
  have k : ((s.vRe i : ℝ)) ^ 2 + (s.vIm i : ℝ) ^ 2 ≤ (l.voltage i : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr (h.voltage i).2
    simp only [pow_two] at this ⊢
    push_cast at this
    exact this
  rw [← a, ← b]
  exact k

end Check

end Circuit

end Englib
