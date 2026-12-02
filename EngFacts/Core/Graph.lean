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
* `FinGraph.connectedFromB_iff`, `FinGraph.connected_iff`: the checker is also
  complete, so `Reach`, `ConnectedFrom` and `Connected` are decidable.
* `FinGraph.Reach.trans`, `FinGraph.Reach.symm`,
  `FinGraph.connected_of_connectedFrom`.

## Implementation notes

Only Lean core (`Init`) is imported. Completeness is a counting argument:
every round either marks a new vertex or changes nothing from then on, and
there are only `n` vertices to mark.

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

/-! ### Completeness: connectivity is decidable -/

/-- Marking more elements, with at least one new one, strictly raises the count. -/
private theorem countP_lt {α : Type} {p q : α → Bool} (hpq : ∀ a, p a = true → q a = true)
    {x : α} (hp : p x = false) (hq : q x = true) :
    ∀ {l : List α}, x ∈ l → l.countP p < l.countP q
  | [], h => by cases h
  | a :: l, h => by
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun b _ => hpq b
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [hp, hq]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      omega
    · have ih := countP_lt hpq hp hq h
      have hpa := hpq a
      cases ha : p a <;> cases hb : q a <;> simp_all <;> omega

/-- `expand` never unmarks a vertex. -/
theorem le_expand (m : Fin n → Bool) (v : Fin n) (h : m v = true) : g.expand m v = true := by
  simp [expand, h]

/-- After `k` rounds, either the marking is stable or more than `k` vertices are marked. -/
private theorem stable_or_lt_count (s : Fin n) : ∀ k,
    g.expand (g.reachClosureAux s k) = g.reachClosureAux s k ∨
      k < (List.finRange n).countP (g.reachClosureAux s k)
  | 0 => .inr (List.countP_pos_iff.mpr ⟨s, List.mem_finRange s, by simp [reachClosureAux]⟩)
  | k + 1 => by
    rcases stable_or_lt_count s k with h | h
    · left
      show g.expand (g.expand _) = g.expand _
      rw [h, h]
    · by_cases hs : ∀ v, g.expand (g.reachClosureAux s k) v = true →
          g.reachClosureAux s k v = true
      · left
        have e : g.expand (g.reachClosureAux s k) = g.reachClosureAux s k :=
          funext fun v => Bool.eq_iff_iff.mpr ⟨hs v, g.le_expand _ v⟩
        show g.expand (g.expand _) = g.expand _
        rw [e, e]
      · right
        obtain ⟨v, hv⟩ := Classical.not_forall.mp hs
        obtain ⟨hq, hp⟩ := Classical.not_imp.mp hv
        have hlt := countP_lt (g.le_expand (g.reachClosureAux s k))
          (Bool.eq_false_iff.mpr hp) hq (List.mem_finRange v)
        exact Nat.lt_of_le_of_lt h hlt

/-- After `n` rounds the marking is stable. -/
theorem expand_reachClosure (s : Fin n) :
    g.expand (g.reachClosure s) = g.reachClosure s := by
  rcases g.stable_or_lt_count s n with h | h
  · exact h
  · have hle := List.countP_le_length (p := g.reachClosureAux s n) (l := List.finRange n)
    rw [List.length_finRange] at hle
    omega

/-- Vertices stay marked in every later round. -/
theorem reachClosureAux_self (s : Fin n) : ∀ k, g.reachClosureAux s k s = true
  | 0 => by simp [reachClosureAux]
  | k + 1 => g.le_expand _ s (reachClosureAux_self s k)

/-- **Completeness** of the reachability checker: it marks every reachable vertex. -/
theorem reachClosure_complete {s v : Fin n} (h : g.Reach s v) : g.reachClosure s v = true := by
  induction h with
  | refl => exact g.reachClosureAux_self s n
  | tail _ hadj ih =>
    obtain ⟨e, he, hej⟩ := hadj
    rw [← g.expand_reachClosure s]
    simp only [expand, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    rcases hej with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · exact ⟨e, he, .inl ⟨ih, hv⟩⟩
    · exact ⟨e, he, .inr ⟨ih, hu⟩⟩

/-- The reachability checker answers `true` exactly for the reachable vertices. -/
theorem reachClosure_iff {s v : Fin n} : g.reachClosure s v = true ↔ g.Reach s v :=
  ⟨g.reachClosure_sound s v, g.reachClosure_complete⟩

/-- The connectivity checker answers `true` exactly when every vertex is reachable. -/
theorem connectedFromB_iff {s : Fin n} : g.connectedFromB s = true ↔ g.ConnectedFrom s :=
  ⟨g.connectedFromB_sound s, fun h =>
    List.all_eq_true.mpr fun v _ => g.reachClosure_complete (h v)⟩

/-- An undirected graph is connected exactly when one given vertex reaches all others. -/
theorem connected_iff (s : Fin n) : g.Connected ↔ g.ConnectedFrom s :=
  ⟨fun h => h s, g.connected_of_connectedFrom⟩

instance (s v : Fin n) : Decidable (g.Reach s v) := decidable_of_iff _ g.reachClosure_iff

instance (s : Fin n) : Decidable (g.ConnectedFrom s) :=
  decidable_of_iff _ g.connectedFromB_iff

/-- Connectivity is decidable (checked from vertex `0`; trivial without vertices). -/
instance decidableConnected : {n : Nat} → (g : FinGraph n) → Decidable g.Connected
  | 0, _ => isTrue fun s => s.elim0
  | _ + 1, g => decidable_of_iff _ (g.connected_iff 0).symm

end FinGraph

end EngFacts
