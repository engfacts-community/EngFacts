/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Cert.Core.LinearSystem

/-!
# Potential network certificates (JSON)

Many systems are networks of nodes joined by conductances: resistors (current flows from high to
low voltage), walls and air layers (heat flows from hot to cold), soil (water flows from high to
low head). The flow in a branch of conductance `g` between nodes `a` and `b` is `g (Pₐ − P_b)`,
and at every free node the flows out add up to the source there. Some nodes have a fixed
potential (ground, outdoor air, a lake level).

A `potential-network` certificate gives the network, the potentials `v` of the free nodes found
by a solver in floating point, and limits. The checker builds the matrix of the network itself,
bounds the error of `v` (as for `linear-system`) and checks the limits with the error added.

```json
{ "kind": "potential-network", "free": 3, "fixed": [],
  "branches": [{"a": 0, "b": 3, "g": {}, "limit": {}}], "sources": [], "v": [],
  "R": [[]], "nodeLimit": [] }
```

Nodes `0 … free − 1` are free; nodes `free, free + 1, …` have the potentials `fixed`. `limit` (on a
branch) bounds the size of its flow; `nodeLimit` (optional) bounds each free potential from above
(for example the highest temperature). Without `R` the checker uses the inverse of the diagonal.

## Main definitions

* `Cert.PotentialNetworkLit`, `Cert.VerifiedPotentialNetwork`, `Cert.verifyPotentialNetworkJson`.
* `Cert.pot`: the potential of any node, free or fixed.

## Main statements

* `Cert.VerifiedPotentialNetwork.exact`: **the exact potentials exist; every free potential is
  within the error bound of `v` and below its limit, and every branch flow is within its limit**.

## Tags

certificate, JSON, network, nodal analysis, thermal network, Kirchhoff, error bound
-/

open Lean Matrix

namespace Englib.Cert

/-- A branch of the network. -/
structure NetBranchLit where
  /-- First node. -/
  a : Nat
  /-- Second node. -/
  b : Nat
  /-- Conductance. -/
  g : RatLit
  /-- Largest flow allowed, either way (optional). -/
  limit : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure PotentialNetworkLit where
  /-- Must be `"potential-network"`. -/
  kind : String
  /-- Number of free nodes. -/
  free : Nat
  /-- Potentials of the fixed nodes. -/
  fixed : Array RatLit
  /-- Branches. -/
  branches : Array NetBranchLit
  /-- Source at each free node (flow into the node). -/
  sources : Array RatLit
  /-- Potentials of the free nodes found by the solver. -/
  v : Array RatLit
  /-- Matrix close to the inverse of the network matrix (optional). -/
  R : Option (Array (Array RatLit)) := none
  /-- Highest potential allowed at each free node (optional). -/
  nodeLimit : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- Potential of node `k`: free nodes from `x`, the others from `fixed`. -/
def pot {n : ℕ} (x : Fin n → ℚ) (fixed : ℕ → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then x ⟨k, h⟩ else fixed (k - n)

/-- If every free potential is within `ε` of `y`, so is every potential. -/
lemma abs_pot_sub_le {n : ℕ} {x y : Fin n → ℚ} {fixed : ℕ → ℚ} {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ i, |x i - y i| ≤ ε) (k : ℕ) : |pot x fixed k - pot y fixed k| ≤ ε := by
  unfold pot
  split_ifs
  · exact h _
  · simpa using hε

/-- The flow of a branch is within `|g| (|flow of v| / |g| + 2 ε)`: the bound used by the
checker. -/
lemma abs_flow_le {n : ℕ} {x y : Fin n → ℚ} {fixed : ℕ → ℚ} {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ i, |x i - y i| ≤ ε) (a b : ℕ) (g : ℚ) :
    |g * (pot x fixed a - pot x fixed b)| ≤
      |g| * (|pot y fixed a - pot y fixed b| + 2 * ε) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
  have ha := abs_pot_sub_le (fixed := fixed) hε h a
  have hb := abs_pot_sub_le (fixed := fixed) hε h b
  calc |pot x fixed a - pot x fixed b|
      = |(pot x fixed a - pot y fixed a) - (pot x fixed b - pot y fixed b) +
          (pot y fixed a - pot y fixed b)| := by ring_nf
    _ ≤ |pot x fixed a - pot y fixed a| + |pot x fixed b - pot y fixed b| +
          |pot y fixed a - pot y fixed b| := by
        refine (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _) |>.trans_eq ?_
        ring
    _ ≤ |pot y fixed a - pot y fixed b| + 2 * ε := by linarith

/-- A verified potential network certificate. -/
structure VerifiedPotentialNetwork where
  /-- Free nodes. -/
  n : ℕ
  /-- Number of branches. -/
  B : ℕ
  /-- Fixed potentials. -/
  fixed : ℕ → ℚ
  /-- Branches: nodes, conductance and flow limit. -/
  br : Fin B → ℕ × ℕ × ℚ × ℚ
  /-- Network matrix (built by the checker). -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Right-hand side (built by the checker). -/
  f : Fin n → ℚ
  /-- Solver potentials. -/
  v : Fin n → ℚ
  /-- Approximate inverse. -/
  R : Matrix (Fin n) (Fin n) ℚ
  /-- Row sum bound. -/
  q : ℚ
  /-- Residual bound. -/
  ρ : ℚ
  /-- Node limits. -/
  lim : Fin n → ℚ
  /-- **Proof** of the check. -/
  ok : VerifiedSolve.RowSumLe (1 - R * K) q ∧ q < 1 ∧ (∀ i, |(R *ᵥ (f - K *ᵥ v)) i| ≤ ρ) ∧
    0 ≤ ρ ∧ (∀ i, v i + ρ / (1 - q) ≤ lim i) ∧
    ∀ k, |(br k).2.2.1| * (|pot v fixed (br k).1 - pot v fixed (br k).2.1| + 2 * (ρ / (1 - q)))
      ≤ (br k).2.2.2

/-- **The exact potentials exist; every free potential is within the error bound of `v` and below
its limit, and every branch flow is within its limit.** -/
theorem VerifiedPotentialNetwork.exact (V : VerifiedPotentialNetwork) :
    ∃ u, V.K *ᵥ u = V.f ∧ (∀ i, |u i - V.v i| ≤ V.ρ / (1 - V.q) ∧ u i ≤ V.lim i) ∧
      ∀ k, |(V.br k).2.2.1 * (pot u V.fixed (V.br k).1 - pot u V.fixed (V.br k).2.1)| ≤
        (V.br k).2.2.2 := by
  obtain ⟨hG, hq, hρ, h0, hlim, hbr⟩ := V.ok
  obtain ⟨u, hu, hb⟩ := VerifiedSolve.exists_solution hG hq hρ
  have hε : 0 ≤ V.ρ / (1 - V.q) := div_nonneg h0 (by linarith)
  refine ⟨u, hu, fun i => ⟨hb i, ?_⟩, fun k => (abs_flow_le hε hb _ _ _).trans (hbr k)⟩
  have := (abs_le.mp (hb i)).2
  linarith [hlim i]

/-- Validate a raw `potential-network` certificate. -/
def verifyPotentialNetwork (c : PotentialNetworkLit) :
    Except String VerifiedPotentialNetwork := do
  unless c.kind = "potential-network" do
    throw s!"kind: expected \"potential-network\", got \"{c.kind}\""
  let n := c.free
  if n = 0 then throw "free: no free node"
  let total := n + c.fixed.size
  checkVector "fixed" c.fixed c.fixed.size
  checkVector "sources" c.sources n
  checkVector "v" c.v n
  let fixed : ℕ → ℚ := fun k => vecEntry c.fixed k
  let mut Karr : Array (Array ℚ) := Array.replicate n (Array.replicate n 0)
  let mut farr : Array ℚ := (List.range n).toArray.map fun i => vecEntry c.sources i
  let mut brs : Array (ℕ × ℕ × ℚ × ℚ) := #[]
  for br in c.branches, idx in [0:c.branches.size] do
    if br.g.den = 0 then throw s!"branches[{idx}]: zero denominator"
    unless br.a < total ∧ br.b < total ∧ br.a ≠ br.b do
      throw s!"branches[{idx}]: nodes must be different and below {total}"
    let g := br.g.toRat
    let lim ← match br.limit with
      | some l => do
        if l.den = 0 then throw s!"branches[{idx}]: zero denominator"
        pure l.toRat
      | none => pure 0
    brs := brs.push (br.a, br.b, g, lim)
    for (p, o) in [(br.a, br.b), (br.b, br.a)] do
      if p < n then
        Karr := Karr.modify p fun row => row.modify p (· + g)
        if o < n then Karr := Karr.modify p fun row => row.modify o (· - g)
        else farr := farr.modify p (· + g * fixed (o - n))
  let Kf := Karr
  let ff := farr
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (Kf.getD i #[]).getD j 0
  let f : Fin n → ℚ := fun i => ff.getD i 0
  let v : Fin n → ℚ := fun i => vecEntry c.v i
  let R : Matrix (Fin n) (Fin n) ℚ ← match c.R with
    | some r => do
      checkMatrix "R" r n n
      pure (Matrix.of fun i j => entry r i j)
    | none => do
      for i in List.finRange n do
        if K i i = 0 then throw s!"node {i.val}: no branch; send a matrix R"
      pure (Matrix.diagonal fun i => (K i i)⁻¹)
  let G := 1 - R * K
  let q := listMax ((List.finRange n).map fun i => ∑ j, |G i j|)
  let r := R *ᵥ (f - K *ᵥ v)
  let ρ := listMax ((List.finRange n).map fun i => |r i|)
  unless decide (q < 1) do
    throw s!"R is not close enough to the inverse of the network matrix: a row of |1 − R K| {
      ""}adds up to {showDecUp q 4}; it must be below 1. Send a better R"
  let ε := ρ / (1 - q)
  let lim : Fin n → ℚ ← match c.nodeLimit with
    | some l => do
      checkVector "nodeLimit" l n
      pure fun i => vecEntry l i
    | none => pure fun i => v i + ε
  let B := brs.size
  let bf : Fin B → ℕ × ℕ × ℚ × ℚ := fun k => brs[k]
  -- branches without a limit get the computed bound as their limit
  let bfl : Fin B → ℕ × ℕ × ℚ × ℚ := fun k =>
    let (a, b, g, l) := bf k
    if (c.branches.getD k.val default).limit.isSome then (a, b, g, l)
    else (a, b, g, |g| * (|pot v fixed a - pot v fixed b| + 2 * ε))
  if h : VerifiedSolve.RowSumLe G q ∧ q < 1 ∧ (∀ i, |r i| ≤ ρ) ∧ 0 ≤ ρ ∧
      (∀ i, v i + ε ≤ lim i) ∧
      ∀ k, |(bfl k).2.2.1| * (|pot v fixed (bfl k).1 - pot v fixed (bfl k).2.1| + 2 * ε)
        ≤ (bfl k).2.2.2 then
    pure ⟨n, B, fixed, bfl, K, f, v, R, q, ρ, lim, h⟩
  else
    for i in List.finRange n do
      unless decide (v i + ε ≤ lim i) do
        throw s!"node {i.val}: the potential can reach {showDecUp (v i + ε) 6}; the limit is {
          showDec (lim i) 6}"
    for k in List.finRange B do
      let (a, b, g, l) := bfl k
      let w := |g| * (|pot v fixed a - pot v fixed b| + 2 * ε)
      unless decide (w ≤ l) do
        throw s!"branch {k.val} ({a}–{b}): the flow can reach {showDecUp w 6}; the limit is {
          showDec l 6}"
    throw "the check failed"

/-- Parse a JSON string and `verifyPotentialNetwork` it. -/
def verifyPotentialNetworkJson (s : String) : Except String VerifiedPotentialNetwork := do
  let j ← Json.parse s
  let c ← fromJson? (α := PotentialNetworkLit) j
  verifyPotentialNetwork c

end Englib.Cert
