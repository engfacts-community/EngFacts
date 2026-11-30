import EngFacts.Cert.Schema
import EngFacts.Civil.Determinacy

/-!
# Stability and mechanism certificates

A `truss-stability` certificate describes a supported truss (geometry,
elements, supports; no loads) and **one** of:

* `rightInverse`: a rational matrix `G` with `m + r` rows and `d·n` columns,
  claimed to satisfy `[A | E] · G = I`. If it does, the truss can carry every
  nodal load (`Boundary.loadCarrying_of_mul_eq_one`). If also `G · [A | E] = I`,
  the truss is statically determinate (`Boundary.determinate_of_inverse`).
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
  /-- The right inverse. -/
  G : Matrix (Fin mesh.numElements ⊕ bc.RDOF) (Fin n × Fin d) ℚ
  /-- **Proof** that `G` is a right inverse. -/
  rightInv : bc.staticsMatrix * G = 1
  /-- Whether `G` was also verified to be a left inverse. -/
  determinate : Bool
  /-- **Proof** of the left-inverse claim when `determinate = true`. -/
  determinate_spec : determinate = true → G * bc.staticsMatrix = 1

/-- Every verified-stable truss carries every load. -/
theorem VerifiedStable.loadCarrying (V : VerifiedStable) : V.bc.LoadCarrying :=
  V.bc.loadCarrying_of_mul_eq_one V.G V.rightInv

/-- A verified-determinate truss is statically determinate. -/
theorem VerifiedStable.isDeterminate (V : VerifiedStable) (h : V.determinate = true) :
    V.bc.Determinate :=
  V.bc.determinate_of_inverse V.G V.rightInv (V.determinate_spec h)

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
    let restrained := dofs.filter fun p => decide (bc.Restrained p.1 p.2)
    let r := restrained.length
    checkMatrix "rightInverse" rows (m + r) (d * n)
    -- position of each restrained DOF among the reaction rows (flat index → row)
    let rank : Array Nat := Id.run do
      let mut a := Array.replicate (n * d) 0
      for p in restrained, t in [0:r] do
        a := a.set! (p.1.val * d + p.2.val) (m + t)
      return a
    let G : Matrix (Fin m ⊕ bc.RDOF) (Fin n × Fin d) ℚ := fun x p =>
      let row := match x with
        | .inl j => j.val
        | .inr s => rank.getD (s.1.1.val * d + s.1.2.val) 0
      entry rows row (p.1.val * d + p.2.val)
    if hG : bc.staticsMatrix * G = 1 then
      let det := m + r == d * n && decide (G * bc.staticsMatrix = 1)
      have hdet : det = true → G * bc.staticsMatrix = 1 := fun h => by
        simp only [det, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      pure (.stable ⟨n, d, mesh, bc, G, hG, det, hdet⟩)
    else
      let msg := (firstMismatch dofs bc.staticsMatrix G dofName).getD "mismatch"
      throw s!"rightInverse: [A | E] · G ≠ I ({msg})"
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
