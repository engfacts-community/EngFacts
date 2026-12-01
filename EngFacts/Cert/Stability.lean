/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Schema
import EngFacts.Civil.Assembly

/-!
# Stability and mechanism certificates

A `truss-stability` certificate describes a supported truss (geometry,
elements, supports; no loads) and **one** of:

* `rightInverse`: a rational matrix `G` with `m + r` rows and `d·n` columns,
  claimed to satisfy `[A | E] · G = I`. If it does, the truss can carry every
  nodal load (`Boundary.loadCarrying_of_submatrix`). If moreover
  `m + r = d · n`, the truss is statically determinate
  (`Boundary.determinate_of_loadCarrying_of_count`).
* `mechanism`: a rational displacement field `u` (`n` rows of length `d`),
  claimed to be a nonzero infinitesimal mechanism. If it is, some load cannot
  be carried (`Boundary.not_loadCarrying_of_mechanism`).
* `assembly`: an assembly sequence, one step per node in placement order,
  each step naming the `d` constraints that hold the node: members to nodes
  placed earlier (`{"element": j}`) or restrained directions of the node
  (`{"direction": k}`). The checker computes the `d × d` left inverses itself
  and checks them (`Boundary.Assembly.Valid`); a valid sequence proves
  load-carrying (`Boundary.Assembly.Valid.loadCarrying`). This certificate is
  linear in the size of the truss, but not every stable truss has one.

Row and column order of `G`:
* rows `0 … m−1` are the elements, in certificate order; rows `m … m+r−1`
  are the restrained DOFs sorted by `node · d + direction`;
* column `node · d + direction` is that DOF of the load vector.

As for equilibrium certificates, soundness is by construction: the
`VerifiedStable` / `VerifiedMechanism` values carry proofs. The row order only
affects whether a correct `G` is *accepted*, never what an accepted `G` proves.

**Completeness.** Over `ℚ`, every truss has exactly one of the two
certificates (`Boundary.loadCarrying_iff_no_mechanism`).

**Performance.** `S` is evaluated once into arrays (`S'`), the copy is checked
entry by entry against `S`, and the product `S' · G = I` then runs on arrays
with columns indexed by `Fin m ⊕ Fin r`, avoiding repeated enumeration of the
restrained DOFs. The product is **sparse**: each row of `S` has nonzeros only
in the columns of the elements at that node and its reaction; the checker
records these columns, verifies that all other entries vanish, and sums over
them only (`mul_eq_sum_support`).
-/

open Lean

namespace EngFacts.Cert

/-- An element given by its endpoints only. -/
structure EdgeLit where
  /-- First node index. -/
  u : Nat
  /-- Second node index. -/
  v : Nat
  deriving FromJson, ToJson, Repr, Inhabited

/-- One constraint of an assembly step: give exactly one of the two fields. -/
structure ConstraintLit where
  /-- A member joining the node to a node placed earlier. -/
  element : Option Nat := none
  /-- A restrained direction of the node. -/
  direction : Option Nat := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- One assembly step: the node placed and the `d` constraints holding it. -/
structure StepLit where
  /-- The node placed at this step. -/
  node : Nat
  /-- Exactly `d` constraints. -/
  constraints : Array ConstraintLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A base direction `(node, direction)`. -/
structure BaseLit where
  /-- Node index. -/
  node : Nat
  /-- Direction index. -/
  direction : Option Nat := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) stability certificate. -/
structure StabilityCert where
  /-- Must be `"truss-stability"`. -/
  kind : String
  /-- Spatial dimension `d`. -/
  dim : Nat
  /-- Node coordinates, `n` rows of length `d`. -/
  coords : Array (Array RatLit)
  /-- Elements (endpoints only). -/
  elements : Array EdgeLit
  /-- Supports. -/
  supports : Array SupportLit
  /-- Claimed right inverse of the statics matrix (`m + r` rows, `d·n` columns). -/
  rightInverse : Option (Array (Array RatLit)) := none
  /-- Claimed mechanism (`n` rows of length `d`). -/
  mechanism : Option (Array (Array RatLit)) := none
  /-- Claimed assembly sequence (one step per node, in placement order). -/
  assembly : Option (Array StepLit) := none
  /-- Base directions for an assembly relative to the rigid motions
  (`d(d+1)/2` entries `{"node": i, "direction": k}`); absent: from the ground. -/
  base : Option (Array BaseLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified stability certificate: the truss carries every load. -/
structure VerifiedStable where
  /-- Number of nodes. -/
  n : ℕ
  /-- Spatial dimension. -/
  d : ℕ
  /-- The mesh. -/
  mesh : Mesh n d ℚ
  /-- Boundary conditions. -/
  bc : Boundary mesh
  /-- **Proof** that the truss carries every load (from the checked right inverse). -/
  loadCarrying : bc.LoadCarrying
  /-- Whether the truss was also shown to be statically determinate. -/
  determinate : Bool
  /-- **Proof** of determinacy when `determinate = true`. -/
  determinate_spec : determinate = true → bc.Determinate

/-- A verified-determinate truss is statically determinate. -/
theorem VerifiedStable.isDeterminate (V : VerifiedStable) (h : V.determinate = true) :
    V.bc.Determinate :=
  V.determinate_spec h

/-- A verified mechanism certificate: the truss cannot carry every load. -/
structure VerifiedMechanism where
  /-- Number of nodes. -/
  n : ℕ
  /-- Spatial dimension. -/
  d : ℕ
  /-- The mesh. -/
  mesh : Mesh n d ℚ
  /-- Boundary conditions. -/
  bc : Boundary mesh
  /-- The mechanism mode. -/
  u : Fin n → Fin d → ℚ
  /-- **Proof** that `u` is a mechanism. -/
  isMechanism : bc.IsMechanism u
  /-- **Proof** that `u` is nonzero. -/
  nonzero : u ≠ 0

/-- A verified mechanism shows that some load cannot be carried. -/
theorem VerifiedMechanism.not_loadCarrying (V : VerifiedMechanism) : ¬ V.bc.LoadCarrying :=
  V.bc.not_loadCarrying_of_mechanism V.isMechanism V.nonzero

/-- Outcome of a verified stability certificate. -/
inductive VerifiedStability where
  | stable (V : VerifiedStable)
  | mechanism (V : VerifiedMechanism)

/-- **Sparse products.** If row `i` of `X` vanishes outside `supp i`, the
product `X * Y` only needs the columns in `supp i`. -/
theorem mul_eq_sum_support {ι κ ν R : Type} [Fintype κ] [NonUnitalNonAssocSemiring R]
    (X : Matrix ι κ R) (Y : Matrix κ ν R) (supp : ι → Finset κ)
    (h : ∀ i c, c ∉ supp i → X i c = 0) :
    X * Y = fun i l => ∑ c ∈ supp i, X i c * Y c l := by
  ext i l
  rw [Matrix.mul_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by rw [h i c hc, zero_mul]).symm

section Parse

/-- Find the first entry where `X * Y` differs from the identity (diagnostics). -/
private def firstMismatch {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (rows : List ι) (X : Matrix ι κ ℚ) (Y : Matrix κ ι ℚ) (name : ι → String) :
    Option String :=
  rows.firstM fun a => rows.firstM fun b =>
    let v := (X * Y) a b
    let e : ℚ := if a = b then 1 else 0
    if v = e then none else some s!"entry ({name a}, {name b}) is {v}, expected {e}"

/-- Gauss–Jordan inverse of a square rational matrix (`none` if singular).
Untrusted: its result is only used after `inv * row = 1` is checked. -/
def invertQ? (a : Array (Array ℚ)) : Option (Array (Array ℚ)) := Id.run do
  let k := a.size
  let mut m : Array (Array ℚ) := a.mapIdx fun i row =>
    row ++ (Array.range k).map fun j => if j = i then 1 else 0
  for col in [0:k] do
    let some p := (List.range' col (k - col)).find? (fun r => (m[r]!)[col]! ≠ 0) | return none
    let pivotRow := m[p]!
    m := (m.set! p m[col]!).set! col pivotRow
    let pv := pivotRow[col]!
    let pr := pivotRow.map (· / pv)
    m := m.set! col pr
    for r in [0:k] do
      if r ≠ col then
        let f := (m[r]!)[col]!
        if f ≠ 0 then
          m := m.set! r (m[r]!.mapIdx fun c x => x - f * pr[c]!)
  return some (m.map fun row => row.extract k (2 * k))

/-- Parse one assembly constraint. -/
private def parseConstraint (m d t i : Nat) (cl : ConstraintLit) : Except String (Fin m ⊕ Fin d) :=
  match cl.element, cl.direction with
  | some j, none =>
    if h : j < m then pure (.inl ⟨j, h⟩)
    else throw s!"assembly step {t}, constraint {i}: element {j} out of range (m = {m})"
  | none, some k =>
    if h : k < d then pure (.inr ⟨k, h⟩)
    else throw s!"assembly step {t}, constraint {i}: direction {k} out of range (d = {d})"
  | _, _ => throw s!"assembly step {t}, constraint {i}: give exactly one of element, direction"

/-- Validate a raw stability certificate. -/
def verifyStability (c : StabilityCert) : Except String VerifiedStability := do
  unless c.kind = "truss-stability" do
    throw s!"kind: expected \"truss-stability\", got \"{c.kind}\""
  let n := c.coords.size
  let d := c.dim
  checkMatrix "coords" c.coords n d
  let edges ← (c.elements.toList.zip (List.range c.elements.size)).mapM
    fun (el, j) => parseEdgeUV n j el.u el.v
  let coords : Fin n → Fin d → ℚ := fun i k => entry c.coords i k
  let some mesh := Mesh.mk? coords edges
    | throw "mesh: some element has coincident endpoint coordinates"
  let supports ← (c.supports.toList.zip (List.range c.supports.size)).mapM
    fun (s, j) => parseSupport n d j s
  let some bc := Boundary.mk? mesh supports
    | throw "boundary: no supports, or a supported node belongs to no element"
  let m := mesh.numElements
  let dofs : List (Fin n × Fin d) :=
    (List.finRange n).flatMap fun i => (List.finRange d).map fun k => (i, k)
  let dofName : Fin n × Fin d → String := fun p => s!"node {p.1} dir {p.2}"
  match c.rightInverse, c.mechanism, c.assembly with
  | none, none, none => throw "missing rightInverse, mechanism or assembly"
  | some rows, none, none =>
    let rdofs : Array bc.RDOF := (dofs.filterMap fun p =>
      if h : bc.Restrained p.1 p.2 then some ⟨p, h⟩ else none).toArray
    let r := rdofs.size
    checkMatrix "rightInverse" rows (m + r) (d * n)
    -- columns of `S` indexed by `Fin m ⊕ Fin r` (restrained DOFs in sorted order)
    let f : Fin m ⊕ Fin r → Fin m ⊕ bc.RDOF := Sum.map id fun t => rdofs[t]
    let col : Fin m ⊕ Fin r → Nat := fun c => match c with
      | .inl j => j.val
      | .inr t => m + t.val
    let flat : Fin n × Fin d → Nat := fun p => p.1.val * d + p.2.val
    -- evaluate `S` once into arrays
    let Sarr : Array (Array ℚ) := (dofs.map fun p =>
      ((List.finRange m).map (fun j => bc.staticsMatrix p (.inl j)) ++
        (List.finRange r).map (fun t => bc.staticsMatrix p (.inr rdofs[t]))).toArray).toArray
    let S' : Matrix (Fin n × Fin d) (Fin m ⊕ Fin r) ℚ := fun p c =>
      (Sarr.getD (flat p) #[]).getD (col c) 0
    -- `G` converted to normalised rationals once
    let Garr : Array (Array ℚ) := rows.map (·.map RatLit.toRat)
    let G' : Matrix (Fin m ⊕ Fin r) (Fin n × Fin d) ℚ := fun c p =>
      (Garr.getD (col c) #[]).getD (flat p) 0
    -- nonzero columns of each row of `S` (each node touches few elements)
    let cols : List (Fin m ⊕ Fin r) :=
      (List.finRange m).map (Sum.inl (β := Fin r)) ++ (List.finRange r).map (Sum.inr (α := Fin m))
    let suppArr : Array (List (Fin m ⊕ Fin r)) :=
      (dofs.map fun p => cols.filter fun c => S' p c ≠ 0).toArray
    let supp : Fin n × Fin d → Finset (Fin m ⊕ Fin r) := fun p =>
      (suppArr.getD (flat p) []).toFinset
    let SP : Matrix (Fin n × Fin d) (Fin n × Fin d) ℚ := fun p p' =>
      ∑ c ∈ supp p, S' p c * G' c p'
    if hS : S' = bc.staticsMatrix.submatrix id f then
      if hz : ∀ p c, c ∉ supp p → S' p c = 0 then
      if hG : SP = 1 then
        have hG' : S' * G' = 1 := (mul_eq_sum_support S' G' supp hz).trans hG
        have carries : bc.LoadCarrying := bc.loadCarrying_of_submatrix f G' (hS ▸ hG')
        let det := decide (m + bc.numRestraints = d * n)
        have hdet : det = true → bc.Determinate := fun h =>
          bc.determinate_of_loadCarrying_of_count carries (of_decide_eq_true h)
        pure (.stable ⟨n, d, mesh, bc, carries, det, hdet⟩)
      else
        let msg := (firstMismatch dofs S' G' dofName).getD "mismatch"
        throw s!"rightInverse: [A | E] · G ≠ I ({msg})"
      else throw "internal error: sparsity pattern of the statics matrix (please report)"
    else throw "internal error: cached statics matrix differs (please report)"
  | none, none, some steps =>
    unless steps.size = n do
      throw s!"assembly: expected {n} steps (one per node), got {steps.size}"
    let mut rankArr : Array (Option Nat) := Array.replicate n none
    let mut consArr : Array (Array (Fin m ⊕ Fin d)) := Array.replicate n #[]
    for (st, t) in steps.toList.zip (List.range steps.size) do
      unless st.node < n do throw s!"assembly step {t}: node {st.node} out of range (n = {n})"
      if (rankArr.getD st.node none).isSome then
        throw s!"assembly step {t}: node {st.node} is placed twice"
      unless st.constraints.size = d do
        throw s!"assembly step {t}: expected {d} constraints, got {st.constraints.size}"
      let cs ← (st.constraints.toList.zip (List.range d)).mapM
        fun (cl, i) => parseConstraint m d t i cl
      rankArr := rankArr.set! st.node (some t)
      consArr := consArr.set! st.node cs.toArray
    let rank : Fin n → ℕ := fun v => (rankArr.getD v none).getD 0
    let cons : Fin n → Fin d → Fin m ⊕ Fin d := fun v i => (consArr.getD v #[]).getD i (.inr i)
    let A₀ : mesh.Assembly := ⟨rank, cons, fun _ => 0⟩
    let mut invArr : Array (Array (Array ℚ)) := #[]
    for v in List.finRange n do
      let rows : Array (Array ℚ) :=
        ((List.finRange d).map fun i =>
          ((List.finRange d).map fun k => A₀.row v i k).toArray).toArray
      let some h := invertQ? rows
        | throw s!"assembly step {rank v} (node {v}): the {d} constraints are not independent"
      invArr := invArr.push h
    let inv : Fin n → Matrix (Fin d) (Fin d) ℚ := fun v i k =>
      ((invArr.getD v #[]).getD i #[]).getD k 0
    let A : mesh.Assembly := ⟨rank, cons, inv⟩
    let det := decide (m + bc.numRestraints = d * n)
    -- diagnostics for an invalid sequence
    let diagnose (fixed : Fin n → Fin d → Prop) [∀ i k, Decidable (fixed i k)]
        (what : String) : String :=
      match (List.finRange n).find? fun v => ¬ A.NodeValid fixed v with
      | some v =>
        match (List.finRange d).find? fun i => ¬ A.Admissible fixed v (A.cons v i) with
        | some i =>
          s!"assembly step {rank v} (node {v}): constraint {i} is neither a member " ++
            s!"to a node placed earlier nor {what} of node {v}"
        | none => s!"assembly: internal error at node {v} (please report)"
      | none => "assembly: internal error (please report)"
    match c.base with
    | none =>
      -- from the ground: direction constraints are supports
      if hA : A.Valid bc.Restrained then
        let carries := bc.loadCarrying_of_assembly hA
        have hdet : det = true → bc.Determinate := fun h =>
          bc.determinate_of_loadCarrying_of_count carries (of_decide_eq_true h)
        pure (.stable ⟨n, d, mesh, bc, carries, det, hdet⟩)
      else throw (diagnose bc.Restrained "a restrained direction")
    | some bs =>
      -- rigid base: direction constraints are base directions; the modes are
      -- the d translations and d(d-1)/2 rotations
      let D := d * (d + 1) / 2
      unless bs.size = D do
        throw s!"base: expected {D} directions (the number of rigid motions), got {bs.size}"
      let baseL ← (bs.toList.zip (List.range D)).mapM fun (b, t) => do
        unless b.node < n do throw s!"base {t}: node {b.node} out of range (n = {n})"
        let some k := b.direction | throw s!"base {t}: missing direction"
        unless k < d do throw s!"base {t}: direction {k} out of range (d = {d})"
        if h : b.node < n ∧ k < d then pure ((⟨b.node, h.1⟩, ⟨k, h.2⟩) : Fin n × Fin d)
        else throw s!"base {t}: out of range"
      let baseArr := baseL.toArray
      if hb : baseArr.size = D then
        let pairs : Array (Fin d × Fin d) := ((List.finRange d).flatMap fun k =>
          ((List.finRange d).filter (k < ·)).map fun l => (k, l)).toArray
        let modes : Fin D → Fin n → Fin d → ℚ := fun a i k =>
          if a.val < d then (if k.val = a.val then 1 else 0)
          else match pairs[a.val - d]? with
            | some (p, q) => if k = p then coords i q else if k = q then -coords i p else 0
            | none => 0
        let base : Fin D → Fin n × Fin d := fun a => baseArr[a.val]'(by rw [hb]; exact a.isLt)
        let F₀ : mesh.RigidBase D := ⟨modes, base, 0⟩
        let bm : Array (Array ℚ) := ((List.finRange D).map fun c =>
          ((List.finRange D).map fun a => F₀.baseMatrix c a).toArray).toArray
        let some bInv := invertQ? bm
          | throw "base: the rigid motions are not independent on the base directions"
        let F : mesh.RigidBase D := ⟨modes, base, fun a c => (bInv.getD a #[]).getD c 0⟩
        -- left inverse of the support matrix: (SᵀS)⁻¹ Sᵀ
        let rdofs : Array bc.RDOF := (dofs.filterMap fun p =>
          if h : bc.Restrained p.1 p.2 then some ⟨p, h⟩ else none).toArray
        let flat : Fin n × Fin d → Nat := fun p => p.1.val * d + p.2.val
        let idxArr : Array Nat := Id.run do
          let mut a := Array.replicate (n * d) 0
          for (s, t) in rdofs.toList.zip (List.range rdofs.size) do
            a := a.set! (flat s.1) t
          return a
        let Srows : Array (Array ℚ) := rdofs.map fun s =>
          ((List.finRange D).map fun a => bc.supportMatrix F s a).toArray
        let gram : Array (Array ℚ) := ((List.finRange D).map fun a =>
          ((List.finRange D).map fun b =>
            Srows.foldl (fun acc row => acc + row.getD a 0 * row.getD b 0) 0).toArray).toArray
        let some gInv := invertQ? gram
          | throw "supports: they do not stop every rigid motion (the truss can move as a whole)"
        let Larr : Array (Array ℚ) := gInv.map fun g => Srows.map fun row =>
          (List.range D).foldl (fun acc b => acc + g.getD b 0 * row.getD b 0) 0
        let L : Matrix (Fin D) bc.RDOF ℚ := fun a s =>
          (Larr.getD a #[]).getD (idxArr.getD (flat s.1) 0) 0
        if hF : F.Valid then
          if hA : A.Valid F.Fixed then
            if hL : L * bc.supportMatrix F = 1 then
              let carries := bc.loadCarrying_of_rigidBase hF hA hL
              have hdet : det = true → bc.Determinate := fun h =>
                bc.determinate_of_loadCarrying_of_count carries (of_decide_eq_true h)
              pure (.stable ⟨n, d, mesh, bc, carries, det, hdet⟩)
            else throw "supports: internal error in the support left inverse (please report)"
          else throw (diagnose F.Fixed "a base direction")
        else throw "base: internal error, a rigid motion stretches a member (please report)"
      else throw "base: internal error (please report)"
  | none, some rows, none =>
    checkMatrix "mechanism" rows n d
    let u : Fin n → Fin d → ℚ := fun i k => entry rows i k
    if hz : u = 0 then throw "mechanism: displacement field is zero"
    else
      if hfix : ∀ i k, bc.Restrained i k → u i k = 0 then
        if hel : ∀ j, mesh.elongation u (mesh.elem j) = 0 then
          pure (.mechanism ⟨n, d, mesh, bc, u, ⟨hfix, hel⟩, hz⟩)
        else
          let bad := (List.finRange m).find? fun j => mesh.elongation u (mesh.elem j) ≠ 0
          throw s!"mechanism: element {bad.map (·.val) |>.getD 0} changes length"
      else throw "mechanism: moves a restrained DOF"
  | _, _, _ => throw "give exactly one of rightInverse, mechanism, assembly"

/-- Parse a JSON string and `verifyStability` it. -/
def verifyStabilityJson (s : String) : Except String VerifiedStability := do
  let j ← Json.parse s
  let c ← fromJson? (α := StabilityCert) j
  verifyStability c

/-- The `kind` field of a certificate (`"truss-equilibrium"` when absent). -/
def certKind (s : String) : Except String String := do
  let j ← Json.parse s
  match j.getObjValAs? String "kind" with
  | .ok k => pure k
  | .error _ => pure "truss-equilibrium"

end Parse

end EngFacts.Cert
