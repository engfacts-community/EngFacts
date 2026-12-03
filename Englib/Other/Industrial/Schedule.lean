/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Project planning

## Main definitions

* `Industrial.Project`, `Industrial.Project.Feasible`.
* `Industrial.Project.Check`: a plan and a chain of tasks that shows it is the shortest.

## Main statements

* `Industrial.Project.chain_le`: **no plan is shorter than a chain of dependent tasks**.
* `Industrial.Project.shortest`: a checked plan is the shortest.
* `Industrial.order_cost`: best size of an order (economic order quantity).

## Implementation notes

Known durations, enough workers and machines for everything that overlaps.

## Tags

critical path, schedule, inventory
-/

namespace Englib

namespace Industrial

/-- Tasks with durations; `(i, j)` in `before` means that `i` ends before `j` starts. -/
structure Project (n : ℕ) where
  /-- Durations. -/
  duration : Fin n → ℚ
  /-- Dependencies. -/
  before : List (Fin n × Fin n)

namespace Project

variable {n : ℕ} (p : Project n)

/-- The starts respect the dependencies and everything ends by `finish`. -/
def Feasible (start : Fin n → ℚ) (finish : ℚ) : Prop :=
  (∀ i, 0 ≤ start i) ∧ (∀ i, start i + p.duration i ≤ finish) ∧
    ∀ e ∈ p.before, start e.1 + p.duration e.1 ≤ start e.2

instance decidableFeasible (start : Fin n → ℚ) (finish : ℚ) :
    Decidable (p.Feasible start finish) := by unfold Feasible; infer_instance

/-- Consecutive tasks depend on each other. -/
def Path : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (a, b) ∈ p.before ∧ Path (b :: t)

/-- `Path` can be decided. -/
def decPath : (l : List (Fin n)) → Decidable (p.Path l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: t =>
    have := decPath (b :: t)
    inferInstanceAs (Decidable ((a, b) ∈ p.before ∧ p.Path (b :: t)))

instance decidablePath (l : List (Fin n)) : Decidable (p.Path l) := p.decPath l

/-- Duration of a chain. -/
def chain (l : List (Fin n)) : ℚ := (l.map p.duration).sum

variable {p}

theorem start_add_chain_le {start : Fin n → ℚ} {finish : ℚ} (h : p.Feasible start finish)
    (a : Fin n) (t : List (Fin n)) (hp : p.Path (a :: t)) :
    start a + p.chain (a :: t) ≤ finish := by
  induction t generalizing a with
  | nil => simpa [chain] using h.2.1 a
  | cons b t ih =>
    have h1 := ih b hp.2
    have h2 := h.2.2 _ hp.1
    have e : p.chain (a :: b :: t) = p.duration a + p.chain (b :: t) := by simp [chain]
    rw [e]
    simp only at h2
    linarith

/-- **No plan is shorter than a chain of dependent tasks.** -/
theorem chain_le {start : Fin n → ℚ} {finish : ℚ} (h : p.Feasible start finish) (hf : 0 ≤ finish)
    {l : List (Fin n)} (hp : p.Path l) : p.chain l ≤ finish := by
  cases l with
  | nil => simpa [chain] using hf
  | cons a t => linarith [start_add_chain_le h a t hp, h.1 a]

variable (p)

/-- **Exact check**: the plan is possible and a chain takes as long. -/
def Check (start : Fin n → ℚ) (finish : ℚ) (critical : List (Fin n)) : Prop :=
  critical ≠ [] ∧ (∀ i, 0 ≤ p.duration i) ∧ p.Feasible start finish ∧ p.Path critical ∧
    p.chain critical = finish

instance decidableCheck (start : Fin n → ℚ) (finish : ℚ) (critical : List (Fin n)) :
    Decidable (p.Check start finish critical) := by unfold Check; infer_instance

variable {p}

/-- **The plan is the shortest.** -/
theorem shortest {start : Fin n → ℚ} {finish : ℚ} {critical : List (Fin n)}
    (h : p.Check start finish critical) {s : Fin n → ℚ} {f : ℚ} (hs : p.Feasible s f) :
    finish ≤ f := by
  obtain ⟨hne, hd, -, hp, e⟩ := h
  obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil critical hne
  rw [← e]
  exact chain_le hs (by linarith [hs.1 a, hs.2.1 a, hd a]) hp

end Project

/-- **Best size of an order** `q`: cost `k` per order, demand `d`, storage cost `h` per item. The
cost `k d / q + h q / 2` never squares below `2 k d h`, which is reached when `h q² = 2 k d`. -/
theorem order_cost {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k d h q : K}
    (hq : 0 < q) : 2 * k * d * h ≤ (k * d / q + h * q / 2) ^ 2 := by
  have e : (k * d / q + h * q / 2) ^ 2 - 2 * k * d * h = (k * d / q - h * q / 2) ^ 2 := by
    field_simp
    ring
  linarith [sq_nonneg (k * d / q - h * q / 2)]

end Industrial

end Englib
