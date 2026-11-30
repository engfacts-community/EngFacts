import EngFacts.Cert.Schema
import EngFacts.Civil.Determinacy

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
private def firstMismatch {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (rows : List ι) (X : Matrix ι κ ℚ) (Y : Matrix κ ι ℚ) (name : ι → String) :
    Option String :=
  rows.firstM fun a => rows.firstM fun b =>
    let v := (X * Y) a b
    let e : ℚ := if a = b then 1 else 0
    if v = e then none else some s!"entry ({name a}, {name b}) is {v}, expected {e}"

/-- Validate a raw stability certificate. -/
def verifyStability (c : StabilityCert) : Except String VerifiedStability := do
  unless c.kind = "truss-stability" do throw s!"kind: expected \"truss-stability\", got \"{c.kind}\""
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
  match c.rightInverse, c.mechanism with
  | some _, some _ => throw "give either rightInverse or mechanism, not both"
  | none, none => throw "missing rightInverse or mechanism"
  | some rows, none =>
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
  | none, some rows =>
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
