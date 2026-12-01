/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import EngFacts.Core.Graph

/-!
# Flows on networks: conservation and Tellegen's theorem

Many engineering networks carry a conserved quantity along their edges:
water in pipe networks, current in electrical circuits and power grids, heat
in thermal networks. Orient every edge `e = (u, v)` from `u` to `v` and let
`q e` be its flow (negative when it runs from `v` to `u`). The **net outflow**
at a vertex is what leaves it through the edges; a flow **conserves** the
injections `s` when the net outflow at every vertex equals its injection
(positive for a source, negative for a sink). This is Kirchhoff's current law
or the continuity equation.

## Main definitions

* `FinGraph.numEdges`, `FinGraph.edge`: edges indexed by `Fin m`.
* `FinGraph.netOutflow q i`: flow leaving vertex `i`.
* `FinGraph.Conserves q s`: continuity at every vertex (decidable).
* `FinGraph.IsWalk a b js`: the edges `js`, traversed from `u` to `v`, form a
  directed walk from `a` to `b` (decidable).

## Main statements

* `FinGraph.sum_netOutflow`: the net outflows sum to zero.
* `FinGraph.Conserves.sum_eq_zero`: **global balance**, total injection is
  zero (sources supply exactly what sinks take).
* `FinGraph.IsWalk.conserves`: the edge counts of a directed walk from `a`
  to `b` are a flow conserving a unit injection at `a` and withdrawal at `b`;
  hence potentials telescope along it (`FinGraph.IsWalk.telescope`), and if
  every edge cost is at most the potential drop along it, the cost of the
  walk is at most `π a − π b` (`FinGraph.IsWalk.cost_le`): the weak-duality
  argument behind flow-based bounds such as implicit path enumeration (IPET)
  in worst-case execution time analysis.
* `FinGraph.sum_mul_netOutflow`, `FinGraph.Conserves.tellegen`:
  **Tellegen's theorem**, for any potentials `p` (heads, voltages,
  temperatures), `Σₑ q e · (p u − p v) = Σᵢ p i · s i`: the power
  transported by the edges equals the power injected at the vertices.

## Implementation notes

Everything holds over any commutative ring and is purely algebraic: no
constitutive law (head loss, Ohm's law) is assumed, so these results apply
to every network model built on them, including approximate solutions.

## References

* [B. D. H. Tellegen, *A general network theorem, with applications*][tellegen1952]

## Tags

network, flow, conservation, Kirchhoff's current law, continuity, Tellegen
-/

open Finset

namespace EngFacts

namespace FinGraph

variable {n : ℕ} (g : FinGraph n) {R : Type} [CommRing R]

/-- Number of edges. -/
abbrev numEdges : ℕ := g.edges.length

/-- The `j`-th edge. -/
abbrev edge (j : Fin g.numEdges) : Edge n := g.edges.get j

/-- Net flow leaving vertex `i` through the edges, for edge flows `q`
oriented from `u` to `v`. -/
def netOutflow (q : Fin g.numEdges → R) (i : Fin n) : R :=
  ∑ j, ((if (g.edge j).u = i then q j else 0) - (if (g.edge j).v = i then q j else 0))

/-- The flow `q` conserves the injections `s`: at every vertex, the net
outflow equals the injection (continuity, Kirchhoff's current law). -/
def Conserves (q : Fin g.numEdges → R) (s : Fin n → R) : Prop :=
  ∀ i, g.netOutflow q i = s i

instance [DecidableEq R] (q : Fin g.numEdges → R) (s : Fin n → R) :
    Decidable (g.Conserves q s) := by
  unfold Conserves; infer_instance

/-- **Tellegen's identity**: for any potentials `p`,
`Σᵢ p i · netOutflow q i = Σₑ q e · (p u − p v)`. -/
theorem sum_mul_netOutflow (q : Fin g.numEdges → R) (p : Fin n → R) :
    ∑ i, p i * g.netOutflow q i = ∑ j, q j * (p (g.edge j).u - p (g.edge j).v) := by
  simp only [netOutflow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The net outflows sum to zero: every edge leaves one vertex and enters
another. -/
theorem sum_netOutflow (q : Fin g.numEdges → R) : ∑ i, g.netOutflow q i = 0 := by
  have h := g.sum_mul_netOutflow q (fun _ => 1)
  simp only [one_mul, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

variable {g}

/-- **Global balance**: if `q` conserves `s`, the injections sum to zero. -/
theorem Conserves.sum_eq_zero {q : Fin g.numEdges → R} {s : Fin n → R} (h : g.Conserves q s) :
    ∑ i, s i = 0 := by
  rw [← g.sum_netOutflow q]
  exact Finset.sum_congr rfl fun i _ => (h i).symm

/-- **Tellegen's theorem**: if `q` conserves `s`, then for any potentials `p`,
`Σₑ q e · (p u − p v) = Σᵢ p i · s i`. -/
theorem Conserves.tellegen {q : Fin g.numEdges → R} {s : Fin n → R} (h : g.Conserves q s)
    (p : Fin n → R) :
    ∑ j, q j * (p (g.edge j).u - p (g.edge j).v) = ∑ i, p i * s i := by
  rw [← g.sum_mul_netOutflow q p]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-! ### Directed walks are unit flows -/

variable (g)

/-- The edges `js`, each traversed from its `u` to its `v`, form a directed
walk from `a` to `b`. -/
def IsWalk : Fin n → Fin n → List (Fin g.numEdges) → Prop
  | a, b, [] => a = b
  | a, b, j :: js => (g.edge j).u = a ∧ IsWalk (g.edge j).v b js

instance decIsWalk : ∀ (a b : Fin n) (js : List (Fin g.numEdges)), Decidable (g.IsWalk a b js)
  | a, b, [] => inferInstanceAs (Decidable (a = b))
  | _, b, j :: js =>
    have := decIsWalk (g.edge j).v b js
    inferInstanceAs (Decidable (_ ∧ _))

theorem netOutflow_add (q₁ q₂ : Fin g.numEdges → R) (i : Fin n) :
    g.netOutflow (q₁ + q₂) i = g.netOutflow q₁ i + g.netOutflow q₂ i := by
  simp only [netOutflow, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- A unit flow on edge `j` leaves `u` and enters `v`. -/
theorem netOutflow_single (j : Fin g.numEdges) (i : Fin n) :
    g.netOutflow (fun k => if k = j then (1 : R) else 0) i =
      (if (g.edge j).u = i then 1 else 0) - (if (g.edge j).v = i then 1 else 0) := by
  simp only [netOutflow, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp
  · intro k _ hk; simp [hk]
  · simp

variable {g}

/-- **A walk is a unit flow**: the edge counts of a directed walk from `a` to
`b` conserve the injections `[a] − [b]`. -/
theorem IsWalk.conserves {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js) :
    g.Conserves (fun j => (js.count j : R))
      (fun i => (if a = i then 1 else 0) - (if b = i then 1 else 0)) := by
  induction js generalizing a with
  | nil =>
    intro i
    simp only [IsWalk] at h
    subst h
    simp [netOutflow]
  | cons j js ih =>
    obtain ⟨hu, hw⟩ := h
    intro i
    have hsplit : (fun k => ((j :: js).count k : R)) =
        (fun k => if k = j then (1 : R) else 0) + fun k => (js.count k : R) := by
      funext k
      simp only [List.count_cons, Pi.add_apply, beq_iff_eq]
      split_ifs with h1 h2 h2
      · subst h1; push_cast; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · push_cast; ring
    rw [hsplit, netOutflow_add, netOutflow_single, ih hw i, hu]
    ring

/-- **Potentials telescope along a walk**: `Σ_j x_j (π u − π v) = π a − π b`
for the edge counts `x` of a walk from `a` to `b`. -/
theorem IsWalk.telescope {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js)
    (π : Fin n → R) :
    ∑ j, (js.count j : R) * (π (g.edge j).u - π (g.edge j).v) = π a - π b := by
  rw [h.conserves.tellegen π]
  simp [mul_sub, Finset.sum_sub_distrib]

/-- **Weak duality along a walk**: if every edge cost is at most the potential
drop along the edge, the cost of a walk from `a` to `b` is at most
`π a − π b`. -/
theorem IsWalk.cost_le {K : Type} [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {a b : Fin n} {js : List (Fin g.numEdges)} (h : g.IsWalk a b js) (w : Fin g.numEdges → K)
    (π : Fin n → K) (hw : ∀ j, w j ≤ π (g.edge j).u - π (g.edge j).v) :
    (js.map w).sum ≤ π a - π b := by
  induction js generalizing a with
  | nil =>
    simp only [IsWalk] at h
    simp [h]
  | cons j js ih =>
    obtain ⟨hu, hw'⟩ := h
    simp only [List.map_cons, List.sum_cons]
    have := add_le_add (hw j) (ih hw')
    rw [hu] at this
    calc w j + (js.map w).sum ≤ π a - π (g.edge j).v + (π (g.edge j).v - π b) := this
      _ = π a - π b := by abel

end FinGraph

end EngFacts
