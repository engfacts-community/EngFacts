/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest routes

## Main definitions

* `Routing.Network`: one-way links with a length; `Routing.Network.Check`: exact check.

## Main statements

* `Routing.Network.le_length`: prices bound every route; `shortest`: **no route is shorter**.

## Implementation notes

Lengths are fixed (delay, cost, distance) and add up. Links that fail or fill up are not modelled.

## Tags

network, routing, shortest path
-/

namespace Englib

namespace Routing

/-- One-way links `(from, to, length)`. -/
structure Network where
  /-- The links. -/
  links : List (ℕ × ℕ × ℚ)

namespace Network

variable (g : Network)

/-- A route: links in a row, from one place to another. -/
def IsRoute : List (ℕ × ℕ × ℚ) → ℕ → ℕ → Prop
  | [], s, t => s = t
  | l :: r, s, t => l ∈ g.links ∧ l.1 = s ∧ IsRoute r l.2.1 t

/-- Decidability of `IsRoute`. -/
def decIsRoute : (r : List (ℕ × ℕ × ℚ)) → (s t : ℕ) → Decidable (g.IsRoute r s t)
  | [], s, t => inferInstanceAs (Decidable (s = t))
  | l :: r, _, t =>
    have := decIsRoute r l.2.1 t
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableIsRoute (r : List (ℕ × ℕ × ℚ)) (s t : ℕ) : Decidable (g.IsRoute r s t) :=
  g.decIsRoute r s t

/-- Length of a route. -/
def length (r : List (ℕ × ℕ × ℚ)) : ℚ := (r.map fun l => l.2.2).sum

/-- Prices: no link is shorter than the difference of the prices of its ends. -/
def Priced (p : ℕ → ℚ) : Prop := ∀ l ∈ g.links, p l.2.1 - p l.1 ≤ l.2.2

instance decidablePriced (p : ℕ → ℚ) : Decidable (g.Priced p) := by
  unfold Priced; infer_instance

/-- **Exact check** of a route, with prices as a proof. -/
def Check (r : List (ℕ × ℕ × ℚ)) (s t : ℕ) (p : ℕ → ℚ) : Prop :=
  g.IsRoute r s t ∧ g.Priced p ∧ length r = p t - p s

instance decidableCheck (r : List (ℕ × ℕ × ℚ)) (s t : ℕ) (p : ℕ → ℚ) :
    Decidable (g.Check r s t p) := by
  unfold Check; infer_instance

variable {g}

/-- **Prices bound every route.** -/
theorem le_length {p : ℕ → ℚ} (hp : g.Priced p) {r : List (ℕ × ℕ × ℚ)} {s t : ℕ}
    (h : g.IsRoute r s t) : p t - p s ≤ length r := by
  induction r generalizing s with
  | nil =>
    have e : s = t := h
    simp [length, e]
  | cons l r ih =>
    obtain ⟨hl, rfl, hr⟩ := h
    have a := hp l hl
    have b := ih hr
    simp only [length, List.map_cons, List.sum_cons] at b ⊢
    linarith

/-- **No route is shorter.** -/
theorem shortest {r r' : List (ℕ × ℕ × ℚ)} {s t : ℕ} {p : ℕ → ℚ} (h : g.Check r s t p)
    (h' : g.IsRoute r' s t) : length r ≤ length r' := by
  rw [h.2.2]
  exact le_length h.2.1 h'

end Network

end Routing

end Englib
