/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solar power and batteries

## Main definitions

* `Storage.panel`: power of solar panels.
* `Storage.Hour`: what happens during one step; `Storage.Plant`: panels, battery and consumers.
* `Storage.Plant.Check`: exact check of a whole schedule.

## Main statements

* `Storage.panel_mono`: more light or more panels, more power.
* `Storage.level_eq`: stored energy after a schedule.
* `Storage.round_trip`: **a battery that returns to its level gives back at most what it took,
  times both efficiencies**.
* `Storage.Plant.supplied`: the demand is met at every step.
* `Storage.Plant.level_mem`: **the battery is never empty below its reserve, nor overfull**.

## Implementation notes

Energies per step. Efficiencies are constant; ageing, temperature and self-discharge are not
covered, and nothing is claimed inside a step. The forecasts of sun and demand are evidence.

## Tags

solar power, photovoltaic, battery, storage, schedule
-/

namespace Englib

namespace Storage

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Power of panels: area, light per unit area, efficiency. -/
def panel (A G e : K) : K := A * G * e

/-- **More light or more panels, more power.** -/
theorem panel_mono {A A' G G' e : K} (hA : 0 ≤ A) (hG : 0 ≤ G) (he : 0 ≤ e) (h : A ≤ A')
    (h' : G ≤ G') : panel A G e ≤ panel A' G' e :=
  mul_le_mul_of_nonneg_right (mul_le_mul h h' hG (hA.trans h)) he

end Field

/-- One step of a schedule (energies). -/
structure Hour where
  /-- Solar energy available, at least. -/
  solar : ℚ
  /-- Demand, at most. -/
  demand : ℚ
  /-- Energy bought. -/
  bought : ℚ
  /-- Energy sent to the battery. -/
  charge : ℚ
  /-- Energy taken from the battery. -/
  discharge : ℚ

/-- Stored energy after one step: efficiencies `a` (in) and `b` (out). -/
def next (a b level : ℚ) (h : Hour) : ℚ := level + a * h.charge - h.discharge / b

/-- Stored energy after a schedule. -/
def level (a b start : ℚ) (l : List Hour) : ℚ := l.foldl (next a b) start

/-- Stored energy after a schedule, in one formula. -/
theorem level_eq (a b start : ℚ) (l : List Hour) :
    level a b start l =
      start + a * (l.map Hour.charge).sum - (l.map Hour.discharge).sum / b := by
  induction l generalizing start with
  | nil => simp [level]
  | cons h t ih =>
    change level a b (next a b start h) t = _
    rw [ih]
    simp only [next, List.map_cons, List.sum_cons]
    ring

/-- **Round trip**: if the battery ends at least as full as it started, it gave back at most what
it took, times both efficiencies. -/
theorem round_trip {a b start : ℚ} (hb : 0 < b) {l : List Hour} (h : start ≤ level a b start l) :
    (l.map Hour.discharge).sum ≤ a * b * (l.map Hour.charge).sum := by
  rw [level_eq] at h
  have h1 : (l.map Hour.discharge).sum / b ≤ a * (l.map Hour.charge).sum := by linarith
  rw [div_le_iff₀ hb] at h1
  linarith

/-- Panels, a battery and consumers, with a schedule. -/
structure Plant where
  /-- Efficiency into the battery. -/
  into : ℚ
  /-- Efficiency out of the battery. -/
  out : ℚ
  /-- Energy at the start. -/
  start : ℚ
  /-- Reserve: lowest allowed energy. -/
  reserve : ℚ
  /-- Capacity: highest allowed energy. -/
  capacity : ℚ
  /-- Largest energy into the battery in a step. -/
  maxCharge : ℚ
  /-- Largest energy out of the battery in a step. -/
  maxDischarge : ℚ
  /-- Largest energy bought in a step. -/
  maxBought : ℚ
  /-- The schedule. -/
  hours : List Hour

namespace Plant

variable (p : Plant)

/-- A step is possible and meets the demand. -/
def StepOk (h : Hour) : Prop :=
  0 ≤ h.solar ∧ 0 ≤ h.demand ∧ 0 ≤ h.bought ∧ 0 ≤ h.charge ∧ 0 ≤ h.discharge ∧
    h.bought ≤ p.maxBought ∧ h.charge ≤ p.maxCharge ∧ h.discharge ≤ p.maxDischarge ∧
    h.demand + h.charge ≤ h.solar + h.bought + h.discharge

instance decidableStepOk (h : Hour) : Decidable (p.StepOk h) := by unfold StepOk; infer_instance

/-- The energy after the first `m` steps. -/
def after (m : ℕ) : ℚ := level p.into p.out p.start (p.hours.take m)

/-- Physically meaningful data. -/
def Sound : Prop := 0 < p.into ∧ p.into ≤ 1 ∧ 0 < p.out ∧ p.out ≤ 1 ∧ 0 ≤ p.reserve

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- **Exact check** of the schedule. The battery ends at least as full as it started. -/
def Check : Prop :=
  p.Sound ∧ (∀ h ∈ p.hours, p.StepOk h) ∧
    (∀ m < p.hours.length + 1, p.reserve ≤ p.after m ∧ p.after m ≤ p.capacity) ∧
    p.start ≤ p.after p.hours.length

instance decidableCheck : Decidable p.Check := by unfold Check; infer_instance

variable {p}

/-- **The demand is met at every step**, if there is at least as much sun and at most as much
demand as forecast. -/
theorem supplied (c : p.Check) {h : Hour} (hm : h ∈ p.hours) {sun need : ℚ}
    (hs : h.solar ≤ sun) (hn : need ≤ h.demand) :
    need + h.charge ≤ sun + h.bought + h.discharge := by
  have := (c.2.1 h hm).2.2.2.2.2.2.2.2
  linarith

/-- **Never below the reserve, never overfull.** -/
theorem level_mem (c : p.Check) (m : ℕ) : p.reserve ≤ p.after m ∧ p.after m ≤ p.capacity := by
  rcases Nat.lt_or_ge m (p.hours.length + 1) with h | h
  · exact c.2.2.1 m h
  · have e : p.after m = p.after p.hours.length := by
      unfold after
      rw [List.take_of_length_le (by omega), List.take_length]
    rw [e]
    exact c.2.2.1 _ (Nat.lt_succ_self _)

/-- The battery gives back at most what it took. -/
theorem discharge_le (c : p.Check) :
    (p.hours.map Hour.discharge).sum ≤ p.into * p.out * (p.hours.map Hour.charge).sum := by
  have h := c.2.2.2
  unfold after at h
  rw [List.take_length] at h
  exact round_trip c.1.2.2.1 h

end Plant

end Storage

end Englib
