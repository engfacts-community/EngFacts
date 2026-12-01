/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean.Data.Json
import EngFacts.Civil.Equilibrium

/-!
# External certificates

An external (imperative, possibly floating-point) solver emits a
**certificate**: plain JSON with exact rationals. Lean then *checks* it
instead of re-solving:

1. `TrussCert` is the raw, untrusted schema (derives `FromJson`/`ToJson`).
2. `verify` validates shapes and indices, builds the typed objects
   (`Mesh`, `Boundary`, `TrussSolution`) and decides validity.
3. On success it returns a `VerifiedTruss`, which **carries a proof** of
   `Valid`. Every theorem about valid solutions (e.g. global force balance)
   then applies to it.

Soundness here is by construction: a `VerifiedTruss` value cannot exist
without a proof of its `valid` field.

What is trusted: the parsing code maps JSON fields to the typed objects
(e.g. element `j` gets force density `elements[j].q`). The checked statement
is about the parsed objects, which `VerifiedTruss` exposes for inspection.
-/

open Lean

namespace EngFacts.Cert

/-- An exact rational `num / den` (`den` must be nonzero). -/
structure RatLit where
  /-- Numerator. -/
  num : Int
  /-- Denominator (nonzero). -/
  den : Nat
  deriving FromJson, ToJson, Repr, Inhabited, DecidableEq

/-- Interpret a literal as a rational (`den = 0` is rejected by `verify`). -/
def RatLit.toRat (r : RatLit) : ℚ := mkRat r.num r.den

/-- An element: endpoints and force density (tension positive). -/
structure ElementLit where
  /-- First node index. -/
  u : Nat
  /-- Second node index. -/
  v : Nat
  /-- Force density (axial force / length). -/
  q : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A support: node index and per-DOF restraint flags. -/
structure SupportLit where
  /-- Supported node index. -/
  node : Nat
  /-- One flag per spatial dimension. -/
  restrained : Array Bool
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) truss equilibrium certificate. -/
structure TrussCert where
  /-- Spatial dimension `d`. -/
  dim : Nat
  /-- Node coordinates, `n` rows of length `d`. -/
  coords : Array (Array RatLit)
  /-- Elements with force densities. -/
  elements : Array ElementLit
  /-- Applied loads, `n` rows of length `d`. -/
  loads : Array (Array RatLit)
  /-- Supports. -/
  supports : Array SupportLit
  /-- Reactions, `n` rows of length `d`. -/
  reactions : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A certificate that passed `verify`: typed data plus a proof of validity. -/
structure VerifiedTruss where
  /-- Number of nodes. -/
  n : ℕ
  /-- Spatial dimension. -/
  d : ℕ
  /-- The mesh (non-degeneracy proved). -/
  mesh : Mesh n d ℚ
  /-- Boundary conditions (non-empty, attached supports proved). -/
  bc : Boundary mesh
  /-- Claimed equilibrium state. -/
  sol : TrussSolution bc
  /-- **Proof** that the claimed state is valid. -/
  valid : sol.Valid

/-- Loads plus reactions of any verified certificate sum to zero. -/
theorem VerifiedTruss.force_balance (V : VerifiedTruss) :
    ∑ i, (V.sol.P i + V.sol.r i) = 0 :=
  V.valid.1.force_balance

section Parse

/-- Fetch an entry of a matrix-shaped array (shape is validated separately). -/
def entry (a : Array (Array RatLit)) (i k : Nat) : ℚ :=
  ((a.getD i #[]).getD k default).toRat

/-- Check that `a` is a `rows × cols` array with nonzero denominators. -/
def checkMatrix (name : String) (a : Array (Array RatLit)) (rows cols : Nat) :
    Except String Unit := do
  unless a.size = rows do throw s!"{name}: expected {rows} rows, got {a.size}"
  for row in a, idx in [0:rows] do
    unless row.size = cols do throw s!"{name}[{idx}]: expected {cols} entries, got {row.size}"
    if row.any (·.den == 0) then throw s!"{name}[{idx}]: zero denominator"

/-- Validate the endpoints `u`, `v` of element `j`. -/
def parseEdgeUV (n : Nat) (j u v : Nat) : Except String (Edge n) := do
  if hu : u < n then
    if hv : v < n then
      match Edge.mk? ⟨u, hu⟩ ⟨v, hv⟩ with
      | some e => pure e
      | none => throw s!"elements[{j}]: endpoints coincide ({u})"
    else throw s!"elements[{j}]: node {v} out of range (n = {n})"
  else throw s!"elements[{j}]: node {u} out of range (n = {n})"

private def parseEdge (n : Nat) (j : Nat) (el : ElementLit) : Except String (Edge n) := do
  if el.q.den = 0 then throw s!"elements[{j}].q: zero denominator"
  parseEdgeUV n j el.u el.v

/-- Validate support `j`. -/
def parseSupport (n d : Nat) (j : Nat) (s : SupportLit) :
    Except String (Support n d) := do
  if hn : s.node < n then
    if s.restrained.size ≠ d then
      throw s!"supports[{j}]: expected {d} restraint flags, got {s.restrained.size}"
    let f : Fin d → Bool := fun k => s.restrained.getD k.val false
    if h : ∃ k, f k = true then pure ⟨⟨s.node, hn⟩, f, h⟩
    else throw s!"supports[{j}]: restrains no DOF"
  else throw s!"supports[{j}]: node {s.node} out of range (n = {n})"

/-- Validate a raw certificate and, on success, return it with a validity proof. -/
def verify (c : TrussCert) : Except String VerifiedTruss := do
  let n := c.coords.size
  let d := c.dim
  checkMatrix "coords" c.coords n d
  checkMatrix "loads" c.loads n d
  checkMatrix "reactions" c.reactions n d
  let edges ← (c.elements.toList.zip (List.range c.elements.size)).mapM
    fun (el, j) => parseEdge n j el
  let coords : Fin n → Fin d → ℚ := fun i k => entry c.coords i k
  let some mesh := Mesh.mk? coords edges
    | throw "mesh: some element has coincident endpoint coordinates"
  let supports ← (c.supports.toList.zip (List.range c.supports.size)).mapM
    fun (s, j) => parseSupport n d j s
  let some bc := Boundary.mk? mesh supports
    | throw "boundary: no supports, or a supported node belongs to no element"
  let sol : TrussSolution bc :=
    { q := fun j => (c.elements.getD j.val default).q.toRat
      P := fun i k => entry c.loads i k
      r := fun i k => entry c.reactions i k }
  unless decide (bc.Admissible sol.r) do throw "reactions act on unrestrained DOFs"
  if h : sol.Valid then pure ⟨n, d, mesh, bc, sol, h⟩
  else throw "nodal equilibrium fails"

/-- Parse a JSON string and `verify` it. -/
def verifyJson (s : String) : Except String VerifiedTruss := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrussCert) j
  verify c

/-- Bool checker. -/
def checkJson (s : String) : Bool := (verifyJson s).toBool

/-- **Soundness**: if the checker accepts, a proof-carrying `VerifiedTruss`
was produced from the input. -/
theorem checkJson_sound (s : String) (h : checkJson s = true) :
    ∃ V : VerifiedTruss, verifyJson s = .ok V := by
  unfold checkJson at h
  cases hv : verifyJson s with
  | error e => simp [hv, Except.toBool] at h
  | ok V => exact ⟨V, rfl⟩

end Parse

end EngFacts.Cert
