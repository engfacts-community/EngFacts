/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
/-!
# Finite indexed graphs

Shared discrete foundation for structural meshes (nodes are joints, edges
are members) and control block diagrams. Vertices are `Fin n`, so an edge
can never reference a non-existent vertex, and every edge carries a proof
that its endpoints are distinct (no self-loops, hence no zero-length
members).

## Main definitions

* `Edge n`, with the checked constructor `Edge.mk?`; `FinGraph n`.
* `FinGraph.Adj`, `FinGraph.Attached`.
* `FinGraph.Reach`, `FinGraph.ConnectedFrom`, `FinGraph.Connected`:
  connectivity as propositions.
* `FinGraph.reachClosure`, `FinGraph.connectedFromB`: a computable
  connectivity checker.

## Main statements

* `FinGraph.connectedFromB_sound`: a `true` answer of the checker implies
  `ConnectedFrom` (via `expand_sound`, `reachClosureAux_sound`,
  `reachClosure_sound`).
* `FinGraph.Reach.trans`, `FinGraph.Reach.symm`,
  `FinGraph.connected_of_connectedFrom`.

## Implementation notes

Only Lean core (`Init`) is imported. Completeness of the checker
(`Connected → connectedFromB = true`) is on the roadmap.

## Tags

graph, connectivity, decision procedure
-/

namespace EngFacts

/-- An edge between two *distinct* vertices of `Fin n`. -/
structure Edge (n : Nat) where
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Non-degeneracy: an edge never joins a vertex to itself. -/
  ne : u ≠ v
  deriving DecidableEq, Repr

namespace Edge

variable {n : Nat}

/-- Vertex `i` is an endpoint of edge `e`. -/
def Incident (e : Edge n) (i : Fin n) : Prop := e.u = i ∨ e.v = i

instance (e : Edge n) (i : Fin n) : Decidable (e.Incident i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Build an edge from raw indices when the distinctness check succeeds. -/
def mk? (u v : Fin n) : Option (Edge n) :=
  if h : u = v then none else some ⟨u, v, h⟩

end Edge

/-- A finite undirected (multi)graph on vertices `Fin n`. -/
structure FinGraph (n : Nat) where
  /-- The edge list (order irrelevant; repeated edges allowed). -/
  edges : List (Edge n)
  deriving Repr

namespace FinGraph

variable {n : Nat} (g : FinGraph n)

/-- `i` and `j` are adjacent: some edge joins them (in either orientation). -/
def Adj (i j : Fin n) : Prop :=
  ∃ e ∈ g.edges, (e.u = i ∧ e.v = j) ∨ (e.v = i ∧ e.u = j)

/-- Adjacency is symmetric. -/
theorem Adj.symm {g : FinGraph n} {i j : Fin n} (h : g.Adj i j) : g.Adj j i := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.elim (fun ⟨a, b⟩ => .inr ⟨b, a⟩) (fun ⟨a, b⟩ => .inl ⟨b, a⟩)⟩

/-- Vertex `i` touches at least one edge. -/
def Attached (i : Fin n) : Prop := ∃ e ∈ g.edges, e.Incident i

instance (i : Fin n) : Decidable (g.Attached i) :=
  decidable_of_iff (g.edges.any fun e => decide (e.Incident i)) (by simp [Attached])

/-- Reflexive-transitive closure of adjacency, starting from `s`. -/
inductive Reach (s : Fin n) : Fin n → Prop
  /-- Every vertex reaches itself. -/
  | refl : Reach s s
  /-- Extend a path by one adjacent step. -/
  | tail {i j : Fin n} : Reach s i → g.Adj i j → Reach s j

/-- Every vertex is reachable from `s`. -/
def ConnectedFrom (s : Fin n) : Prop := ∀ v, g.Reach s v

/-- The graph is connected (vacuously true for `n = 0`). -/
def Connected : Prop := ∀ s t : Fin n, g.Reach s t

/-! ### Computable connectivity checker -/

/-- One relaxation step: mark every vertex adjacent to an already-marked one. -/
def expand (m : Fin n → Bool) : Fin n → Bool := fun v =>
  m v || g.edges.any fun e => (m e.u && decide (e.v = v)) || (m e.v && decide (e.u = v))

/-- `k` rounds of `expand` starting from the singleton `{s}`. -/
def reachClosureAux (s : Fin n) : Nat → Fin n → Bool
  | 0 => fun v => decide (v = s)
  | k + 1 => g.expand (reachClosureAux s k)

/-- Vertices reachable from `s` (`n` rounds always suffice for `n` vertices). -/
def reachClosure (s : Fin n) : Fin n → Bool := g.reachClosureAux s n

/-- Bool checker: every vertex is marked reachable from `s`. -/
def connectedFromB (s : Fin n) : Bool :=
  (List.finRange n).all fun v => g.reachClosure s v

/-- `expand` preserves the invariant "every marked vertex is reachable". -/
theorem expand_sound (s : Fin n) (m : Fin n → Bool)
    (hm : ∀ v, m v = true → g.Reach s v) : ∀ v, g.expand m v = true → g.Reach s v := by
  intro v hv
  simp only [expand, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  rcases hv with h | ⟨e, he, ⟨hu, rfl⟩ | ⟨hv', rfl⟩⟩
  · exact hm v h
  · exact .tail (hm _ hu) ⟨e, he, .inl ⟨rfl, rfl⟩⟩
  · exact .tail (hm _ hv') ⟨e, he, .inr ⟨rfl, rfl⟩⟩

/-- Every vertex marked after `k` rounds is reachable from `s`. -/
theorem reachClosureAux_sound (s : Fin n) :
    ∀ k v, g.reachClosureAux s k v = true → g.Reach s v
  | 0, v, h => by
    simp only [reachClosureAux, decide_eq_true_eq] at h
    subst h; exact .refl
  | k + 1, v, h => g.expand_sound s _ (reachClosureAux_sound s k) v h

/-- **Soundness** of the reachability checker. -/
theorem reachClosure_sound (s v : Fin n) (h : g.reachClosure s v = true) : g.Reach s v :=
  g.reachClosureAux_sound s n v h

/-- **Soundness** of the connectivity checker: `true` implies `ConnectedFrom s`. -/
theorem connectedFromB_sound (s : Fin n) (h : g.connectedFromB s = true) :
    g.ConnectedFrom s := by
  intro v
  simp only [connectedFromB, List.all_eq_true] at h
  exact g.reachClosure_sound s v (h v (List.mem_finRange v))

/-- Reachability is transitive. -/
theorem Reach.trans {g : FinGraph n} {a b c : Fin n}
    (h₁ : g.Reach a b) (h₂ : g.Reach b c) : g.Reach a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hadj ih => exact .tail ih hadj

/-- Reachability is symmetric (the graph is undirected). -/
theorem Reach.symm {g : FinGraph n} {a b : Fin n} (h : g.Reach a b) : g.Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact Reach.trans (.tail .refl hadj.symm) ih

/-- Connectivity from one vertex implies full connectivity. -/
theorem connected_of_connectedFrom {s : Fin n} (h : g.ConnectedFrom s) : g.Connected :=
  fun a b => Reach.trans (h a).symm (h b)

end FinGraph

end EngFacts
