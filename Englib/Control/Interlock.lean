/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A guard interlock on a machine

A controller reads a start button, a stop button and a guard switch at each scan and decides whether
the motor runs. The rule: run only with the guard closed, stop wins over start, and keep running
once started.

## Main definitions

* `Interlock.State`, `Interlock.Input`, `Interlock.step`: the controller.
* `Interlock.Safe`: running implies the guard is closed.

## Main statements

* `Interlock.step_safe`: **after any scan, the state is safe**, whatever the inputs.
* `Interlock.run_safe`: the same for any sequence of scans.
* `Interlock.stop_wins`: pressing stop always stops the motor.
* `Interlock.start_runs`: with the guard closed and no stop, start runs the motor.

## Implementation notes

A model of the logic only: the safety of a real machine also depends on the hardware, the wiring
and the standards that apply (for example ISO 13849 or IEC 62061); Englib does not claim it.

## Tags

interlock, PLC, machine safety, invariant
-/

namespace Englib

namespace Interlock



/-- What the controller remembers. -/
structure State where
  /-- The motor runs. -/
  running : Bool
  /-- The guard was closed at the last scan. -/
  guardClosed : Bool

/-- What the controller reads at a scan. -/
structure Input where
  /-- Start button pressed. -/
  start : Bool
  /-- Stop button pressed. -/
  stop : Bool
  /-- Guard switch closed. -/
  guardClosed : Bool

/-- One scan of the controller. -/
def step (s : State) (i : Input) : State :=
  { running := i.guardClosed && !i.stop && (s.running || i.start), guardClosed := i.guardClosed }

/-- Safe: running implies the guard is closed. -/
def Safe (s : State) : Prop := s.running = true → s.guardClosed = true

/-- **After any scan, the state is safe.** -/
theorem step_safe (s : State) (i : Input) : Safe (step s i) := by
  intro h
  simp only [step, Bool.and_eq_true] at h ⊢
  exact h.1.1

/-- The same for any sequence of scans. -/
theorem run_safe (s : State) (hs : Safe s) (l : List Input) : Safe (l.foldl step s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih => exact ih (step s i) (step_safe s i)

/-- Pressing stop always stops the motor. -/
theorem stop_wins (s : State) (i : Input) (h : i.stop = true) : (step s i).running = false := by
  simp [step, h]

/-- With the guard closed and no stop, start runs the motor. -/
theorem start_runs (s : State) (i : Input) (hg : i.guardClosed = true) (hs : i.stop = false)
    (h : i.start = true) : (step s i).running = true := by
  simp [step, hg, hs, h]

end Interlock

end Englib
