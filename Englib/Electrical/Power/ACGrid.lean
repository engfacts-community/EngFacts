/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.FlowNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grids in alternating current

## Main definitions

* `ACGrid`: buses joined by lines; `ACGrid.State`: voltages; currents and powers follow.
* `ACGrid.Case`, `ACGrid.Case.Check`: exact check of powers, voltages and currents.

## Main statements

* `ACGrid.ohm`: the currents obey Ohm's law.
* `ACGrid.sum_active`, `sum_reactive`: **powers add up to what the lines take**.
* `ACGrid.loss_nonneg`: a grid never gives power by itself.
* `ACGrid.Case.ok`: what the check proves.

## Implementation notes

Steady state, balanced phases (one is enough), complex numbers as pairs. Lines have no capacitance.
The voltages of a solver are rounded, so powers are checked within a tolerance: the state is an
exact solution for powers that close to the ones asked. Stability is not checked.

## Tags

power flow, alternating current, grid
-/

open Finset

namespace Englib

/-- Grid in alternating current: buses `0 .. n-1`, lines with resistance and reactance. -/
structure ACGrid (n : ℕ) (K : Type) where
  /-- Buses and lines. -/
  graph : FinGraph n
  /-- Resistance of each line. -/
  res : Fin graph.numEdges → K
  /-- Reactance of each line. -/
  rea : Fin graph.numEdges → K

namespace ACGrid

variable {n : ℕ} {K : Type} [Field K]

/-- Voltages of the buses: real and imaginary parts. -/
structure State (n : ℕ) (K : Type) where
  /-- Real part. -/
  re : Fin n → K
  /-- Imaginary part. -/
  im : Fin n → K

variable (g : ACGrid n K) (s : State n K)

/-- Difference of real parts along a line. -/
def dropRe (j : Fin g.graph.numEdges) : K := s.re (g.graph.edge j).u - s.re (g.graph.edge j).v

/-- Difference of imaginary parts along a line. -/
def dropIm (j : Fin g.graph.numEdges) : K := s.im (g.graph.edge j).u - s.im (g.graph.edge j).v

/-- Squared impedance. -/
def impSq (j : Fin g.graph.numEdges) : K := g.res j ^ 2 + g.rea j ^ 2

/-- Current, real part. -/
def curRe (j : Fin g.graph.numEdges) : K :=
  (g.res j * g.dropRe s j + g.rea j * g.dropIm s j) / g.impSq j

/-- Current, imaginary part. -/
def curIm (j : Fin g.graph.numEdges) : K :=
  (g.res j * g.dropIm s j - g.rea j * g.dropRe s j) / g.impSq j

/-- **Ohm's law.** -/
theorem ohm {j : Fin g.graph.numEdges} (h : g.impSq j ≠ 0) :
    g.dropRe s j = g.res j * g.curRe s j - g.rea j * g.curIm s j ∧
      g.dropIm s j = g.res j * g.curIm s j + g.rea j * g.curRe s j := by
  unfold curRe curIm
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← sub_div, eq_div_iff h, impSq]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff h, impSq]
    ring

/-- Active power a bus sends into the grid. -/
def active (i : Fin n) : K :=
  s.re i * g.graph.netOutflow (g.curRe s) i + s.im i * g.graph.netOutflow (g.curIm s) i

/-- Reactive power a bus sends into the grid. -/
def reactive (i : Fin n) : K :=
  s.im i * g.graph.netOutflow (g.curRe s) i - s.re i * g.graph.netOutflow (g.curIm s) i

/-- Squared current. -/
def curSq (j : Fin g.graph.numEdges) : K := g.curRe s j ^ 2 + g.curIm s j ^ 2

/-- **Active powers add up to the losses** of the lines. -/
theorem sum_active (h : ∀ j, g.impSq j ≠ 0) :
    ∑ i, g.active s i = ∑ j, g.res j * g.curSq s j := by
  unfold active
  rw [sum_add_distrib, g.graph.sum_mul_netOutflow, g.graph.sum_mul_netOutflow, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a, b⟩ := g.ohm s (h j)
  unfold dropRe at a
  unfold dropIm at b
  rw [a, b, curSq]
  ring

/-- **Reactive powers add up** to what the lines take. -/
theorem sum_reactive (h : ∀ j, g.impSq j ≠ 0) :
    ∑ i, g.reactive s i = ∑ j, g.rea j * g.curSq s j := by
  unfold reactive
  rw [sum_sub_distrib, g.graph.sum_mul_netOutflow, g.graph.sum_mul_netOutflow, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a, b⟩ := g.ohm s (h j)
  unfold dropRe at a
  unfold dropIm at b
  rw [a, b, curSq]
  ring

/-- **A grid never gives power by itself.** -/
theorem loss_nonneg [LinearOrder K] [IsStrictOrderedRing K] (h : ∀ j, g.impSq j ≠ 0)
    (hr : ∀ j, 0 ≤ g.res j) : 0 ≤ ∑ i, g.active s i := by
  rw [g.sum_active s h]
  exact sum_nonneg fun j _ => mul_nonneg (hr j) (by unfold curSq; positivity)

/-- What is asked of a grid, and its state. -/
structure Case (n : ℕ) where
  /-- The grid. -/
  grid : ACGrid n ℚ
  /-- Voltages. -/
  state : State n ℚ
  /-- Active power asked at each bus (sent is positive). -/
  active : Fin n → ℚ
  /-- Reactive power asked at each bus. -/
  reactive : Fin n → ℚ
  /-- Buses whose power is free (the others must match). -/
  free : Fin n → Bool
  /-- Largest error of a power. -/
  tolerance : ℚ
  /-- Lowest voltage. -/
  low : ℚ
  /-- Highest voltage. -/
  high : ℚ
  /-- Largest current of each line. -/
  limit : Fin grid.graph.numEdges → ℚ

namespace Case

variable (c : Case n)

/-- The powers of a bus are the ones asked. -/
def Matches (i : Fin n) : Prop :=
  c.free i = true ∨ (|c.grid.active c.state i - c.active i| ≤ c.tolerance ∧
    |c.grid.reactive c.state i - c.reactive i| ≤ c.tolerance)

instance decidableMatches (i : Fin n) : Decidable (c.Matches i) := by
  unfold Matches; infer_instance

/-- The voltage of a bus is within its limits. -/
def VoltageOk (i : Fin n) : Prop :=
  c.low ^ 2 ≤ c.state.re i ^ 2 + c.state.im i ^ 2 ∧
    c.state.re i ^ 2 + c.state.im i ^ 2 ≤ c.high ^ 2

instance decidableVoltageOk (i : Fin n) : Decidable (c.VoltageOk i) := by
  unfold VoltageOk; infer_instance

/-- The current of a line is within its limit. -/
def CurrentOk (j : Fin c.grid.graph.numEdges) : Prop :=
  0 ≤ c.limit j ∧ c.grid.curSq c.state j ≤ c.limit j ^ 2

instance decidableCurrentOk (j : Fin c.grid.graph.numEdges) : Decidable (c.CurrentOk j) := by
  unfold CurrentOk; infer_instance

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 ≤ c.tolerance ∧ 0 ≤ c.low ∧ 0 ≤ c.high ∧ ∀ j, 0 ≤ c.grid.res j ∧ c.grid.impSq j ≠ 0

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ (∀ i, c.Matches i) ∧ (∀ i, c.VoltageOk i) ∧ ∀ j, c.CurrentOk j

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **There are powers close to the ones asked that the state serves exactly**, with Ohm's law,
voltages and currents within their limits. -/
theorem ok (h : c.Check) :
    (∃ p q : Fin n → ℚ, (∀ i, c.free i = false →
        |p i - c.active i| ≤ c.tolerance ∧ |q i - c.reactive i| ≤ c.tolerance) ∧
      (∀ i, c.grid.active c.state i = p i ∧ c.grid.reactive c.state i = q i) ∧
      ∑ i, p i = ∑ j, c.grid.res j * c.grid.curSq c.state j) ∧
    (∀ i, c.VoltageOk i) ∧ ∀ j, c.CurrentOk j := by
  refine ⟨⟨c.grid.active c.state, c.grid.reactive c.state, fun i hi => ?_, fun i => ⟨rfl, rfl⟩,
    c.grid.sum_active c.state fun j => (h.1.2.2.2 j).2⟩, h.2.2.1, h.2.2.2⟩
  rcases h.2.1 i with hf | hm
  · simp [hi] at hf
  · exact hm

end Case

end ACGrid

end Englib
