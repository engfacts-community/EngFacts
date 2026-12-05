/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Smoke / regression tests

Everything here is checked when `Tests` is built (`lake build Tests` or
`lake test`): `decide +kernel` goals are checked by the kernel, and `#guard` fails
the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Units -/

/-- Hooke's law with exact integers: 2 N/m × 3 m = 6 N. -/
example : (hooke (⟨2⟩ : Stiffness Int) (⟨3⟩ : Length Int)).val = 6 := rfl

example : Dim.force ≠ Dim.length := by decide

/-- Adding a length to a force is rejected by the elaborator. -/
example : True := by
  fail_if_success
    have := (⟨1⟩ : Length Int) + (⟨1⟩ : Force Int)
  trivial

/-! ## Graph connectivity (Bool checker → Prop via soundness) -/

/-- A triangle on 3 vertices. -/
def tri : FinGraph 3 :=
  ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩

example : tri.Connected :=
  tri.connected_of_connectedFrom (tri.connectedFromB_sound 0 (by decide))

/-- Two disjoint vertices are *not* reported connected. -/
example : (⟨[]⟩ : FinGraph 2).connectedFromB 0 = false := by decide

/-- Connectivity is decidable, in both directions. -/
example : tri.Connected := by decide +kernel
example : ¬ (⟨[]⟩ : FinGraph 2).Connected := by decide +kernel
example : (⟨[]⟩ : FinGraph 0).Connected := by decide +kernel

/-! ## Control: discrete LTI -/

/-- Discretised double integrator (unit step) over `ℤ`. -/
def dblInt : DLTI ℤ 2 1 1 where
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := !![1, 0]
  D := 0

/-- Unforced: from `(0, 1)` the position grows by 1 per step. -/
example : dblInt.traj ![0, 1] 0 3 = ![3, 1] := by decide +kernel

/-- The closed form `A^k x₀` matches the simulated free response. -/
example : dblInt.traj ![0, 1] 0 3 = (dblInt.A ^ 3).mulVec ![0, 1] :=
  dblInt.traj_zero_input _ _

/-- Series connection: types force the inner dimension to match (1 = 1 here). -/
example : StateSpace ℤ (Fin 2 ⊕ Fin 2) (Fin 1) (Fin 1) := StateSpace.series dblInt dblInt

/-- Output feedback `u = -y + v` around the double integrator. -/
example : (dblInt.outputFeedback !![-1]).A = !![1, 1; -1, 1] := by decide +kernel

/-! ## Stability: ranking function -/

/-- Countdown reaches 0 within `x` steps. -/
example (x : ℕ) : ∃ k ≤ x, (fun y : ℕ => y - 1)^[k] x ∈ ({0} : Set ℕ) :=
  reaches_of_rank id {0} (fun y hy => by simp at hy; simp; omega) x

/-! ## Civil: a 3-bar triangular truss

```
        2 (1,1)
       / \
      /   \
 0 (0,0)───1 (2,0)
  pinned    roller (y)
```
Load `(0, -4)` at node 2. Exact solution: `q = (-2, -2, 1)`, reactions
`(0, 2)` at nodes 0 and 1. Integers keep `decide` fast in the kernel.
-/

/-- The truss geometry. -/
def triMesh : Mesh 3 2 ℤ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]]
    [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩]

/-- Pinned at node 0, vertical roller at node 1. -/
def triBC : Boundary triMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- The claimed equilibrium state. -/
def triSol : TrussSolution triBC where
  q := ![-2, -2, 1]
  P := ![0, 0, ![0, -4]]
  r := ![![0, 2], ![0, 2], 0]

/-- Kernel-checked validity. -/
theorem triSol_valid : triSol.Valid := by decide +kernel

/-- Hence global force balance (from the general theorem). -/
example : ∑ i, (triSol.P i + triSol.r i) = 0 := triSol_valid.1.force_balance

/-- Maxwell count: `m + r = 3 + 3 ≥ 2·3`. -/
example : triBC.MaxwellCount := by decide +kernel

/-- A wrong solution is rejected. -/
example : ¬ ({ triSol with q := ![-2, -2, 2] } : TrussSolution triBC).Valid := by decide +kernel

/-! ## Equilibrium matrix, virtual work, Maxwell's rule -/

/-- The validated solution solves the linear system `[A | E] (q, r) = −P`. -/
example : (triBC.staticsMatrix).mulVec (Sum.elim triSol.q (triBC.restrict triSol.r)) =
    fun p => -triSol.P p.1 p.2 :=
  triSol_valid.staticsMatrix_mulVec

/-- External work equals internal work for every virtual displacement `u`. -/
example (u : Fin 3 → Fin 2 → ℤ) :
    ∑ i, ∑ k, (triSol.P i k + triSol.r i k) * u i k =
      ∑ j, triSol.q j * triMesh.elongation u (triMesh.elem j) :=
  triSol_valid.1.external_work u

/-- A unit square of four bars (no diagonal), over `ℚ`. -/
def sqMesh : Mesh 4 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    [⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 3, by decide⟩, ⟨3, 0, by decide⟩]
    (by decide +kernel)

/-- Pinned at node 0, vertical roller at node 1: `r = 3`. -/
def sqBC : Boundary sqMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- `m + r = 4 + 3 < 2 · 4`, so by Maxwell's rule (proved necessary) some load
cannot be carried: the square is a mechanism. -/
example : ∃ P, ∀ q r, ¬ (sqMesh.Equilibrium q P r ∧ sqBC.Admissible r) :=
  sqBC.exists_unbalanced_load (by decide +kernel)

/-! ## Certificates (JSON, exact rationals) -/

/-- Same truss, unscaled load `(0, -2)`, so `q₃ = 1/2`. -/
def goodCert : String := "{
  \"dim\": 2,
  \"coords\": [[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
               [{\"num\":2,\"den\":1},{\"num\":0,\"den\":1}],
               [{\"num\":1,\"den\":1},{\"num\":1,\"den\":1}]],
  \"elements\": [{\"u\":0,\"v\":2,\"q\":{\"num\":-1,\"den\":1}},
                 {\"u\":1,\"v\":2,\"q\":{\"num\":-1,\"den\":1}},
                 {\"u\":0,\"v\":1,\"q\":{\"num\":1,\"den\":2}}],
  \"loads\": [[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
              [{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],
              [{\"num\":0,\"den\":1},{\"num\":-2,\"den\":1}]],
  \"supports\": [{\"node\":0,\"restrained\":[true,true]},
                 {\"node\":1,\"restrained\":[false,true]}],
  \"reactions\": [[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],
                  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],
                  [{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]]
}"

#guard Cert.checkJson goodCert

/-- Wrong force density on the bottom chord. -/
def badCert : String := goodCert.replace "\"num\":1,\"den\":2" "\"num\":1,\"den\":3"

#guard !Cert.checkJson badCert
#guard (Cert.verifyJson badCert matches .error "nodal equilibrium fails")

-- A reaction on an unrestrained DOF (horizontal at the roller) is rejected.
#guard !Cert.checkJson (goodCert.replace
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\n                  [{\"num\":0,\"den\":1}"
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\n                  [{\"num\":5,\"den\":1}")


/-! ## Stability and mechanism certificates -/

/-- The four-bar square pinned at both bottom nodes: `m + r = 8 = 2 n`, so
Maxwell's count holds, yet the top can sway. -/
def sq2BC : Boundary sqMesh where
  supports := [Support.pinned 0 (by decide), Support.pinned 1 (by decide)]
  nonempty := by simp
  attached := by decide

example : sq2BC.MaxwellCount := by decide +kernel

/-- The sway mode, kernel-checked to be a mechanism. -/
def sway : Fin 4 → Fin 2 → ℚ := ![0, 0, ![1, 0], ![1, 0]]

theorem sway_isMechanism : sq2BC.IsMechanism sway := by decide +kernel

/-- Hence the square cannot carry every load, although the count holds. -/
example : ¬ sq2BC.LoadCarrying :=
  sq2BC.not_loadCarrying_of_mechanism sway_isMechanism (by decide +kernel)

/-- Stability certificate for the triangle (right inverse, from Python). -/
def triStability : String :=
  "{\"kind\":\"truss-stability\",\"dim\":2,\"coords\":[[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":1" ++
  "},{\"num\":0,\"den\":1}],[{\"num\":1,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]],\"elements\":[{\"u\":0,\"v\":2},{\"u\":1,\"v\":2" ++
  "},{\"u\":0,\"v\":1}],\"supports\":[{\"node\":0,\"restrained\":[true,true]" ++
  "},{\"node\":1,\"restrained\":[false,true]}],\"rightInverse\":[[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":-1,\"den\":2},{\"num\":-1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":2},{\"num\":-1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":-1,\"den\":2},{\"num\":0,\"den\":1" ++
  "},{\"num\":-1,\"den\":4},{\"num\":1,\"den\":4}],[{\"num\":1,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":2},{\"num\":1,\"den\":2}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1" ++
  "},{\"num\":-1,\"den\":2},{\"num\":1,\"den\":2}]]}"

#guard (Cert.verifyStabilityJson triStability matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- A perturbed inverse is rejected.
#guard (Cert.verifyStabilityJson (triStability.replace "[[{\"num\":0" "[[{\"num\":1")
  matches .error _)

-- Both or neither certificate field: rejected.
#guard (Cert.verifyStabilityJson (triStability.replace "\"rightInverse\"" "\"other\"")
  matches .error _)

/-! ## Assembly sequences (Henneberg construction from the ground) -/

/-- The square with a diagonal `0–2`: `m + r = 5 + 3 = 2 · 4`. -/
def sqdMesh : Mesh 4 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
    [⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 3, by decide⟩, ⟨3, 0, by decide⟩,
      ⟨0, 2, by decide⟩]
    (by decide +kernel)

def sqdBC : Boundary sqdMesh where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

/-- Node 0 by its pin, node 1 by the roller and the bottom bar, node 2 by the
right bar and the diagonal, node 3 by the top and left bars. -/
def sqdAssembly : sqdMesh.Assembly where
  rank := ![0, 1, 2, 3]
  cons := ![![.inr 0, .inr 1], ![.inr 1, .inl ⟨0, by decide⟩],
    ![.inl ⟨1, by decide⟩, .inl ⟨4, by decide⟩], ![.inl ⟨2, by decide⟩, .inl ⟨3, by decide⟩]]
  inv := ![1, !![0, 1; 1, 0], !![-1, 1; 1, 0], !![-1, 0; 0, -1]]

theorem sqdAssembly_valid : sqdAssembly.Valid sqdBC.Restrained := by decide +kernel

/-- Kernel-checked: the braced square is statically determinate. -/
example : sqdBC.Determinate :=
  sqdBC.determinate_of_loadCarrying_of_count (Boundary.loadCarrying_of_assembly sqdAssembly_valid)
    (by decide +kernel)

/-- The triangle without its right inverse. -/
def triBare : String := (triStability.splitOn ",\"rightInverse\"").head!

/-- An assembly sequence for the triangle (one step per node). -/
def triSteps : String :=
  ",\"assembly\":[{\"node\":0,\"constraints\":[{\"direction\":0},{\"direction\":1}]}," ++
    "{\"node\":1,\"constraints\":[{\"direction\":1},{\"element\":2}]}," ++
    "{\"node\":2,\"constraints\":[{\"element\":0},{\"element\":1}]}]"

/-- The same truss certified by an assembly sequence instead of a right inverse. -/
def triAssembly : String := triBare ++ triSteps ++ "}"

#guard (Cert.verifyStabilityJson triAssembly matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- Placing the apex before node 1 uses a member to a later node: rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "{\"node\":1," "{\"node\":9,"
  |>.replace "{\"node\":2," "{\"node\":1," |>.replace "{\"node\":9," "{\"node\":2,")
  matches .error _)

-- Node 1 has no horizontal restraint: rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "[{\"direction\":1},{\"element\":2}]"
  "[{\"direction\":0},{\"element\":2}]") matches .error _)

-- Dependent constraints (the bottom bar is horizontal, like direction 0): rejected.
#guard (Cert.verifyStabilityJson (triAssembly.replace "[{\"direction\":0},{\"direction\":1}]"
  "[{\"direction\":0},{\"element\":2}]") matches .error _)

/-- The same sequence relative to a rigid base: the base directions (node 0
both ways, node 1 vertically) play the role of the supports during assembly;
the supports must then stop the three rigid motions. -/
def triRigid : String :=
  triBare ++ triSteps ++
    ",\"base\":[{\"node\":0,\"direction\":0},{\"node\":0,\"direction\":1}," ++
    "{\"node\":1,\"direction\":1}]}"

#guard (Cert.verifyStabilityJson triRigid matches .ok (.stable ⟨_, _, _, _, _, true, _⟩))

-- Horizontal instead of vertical roller at node 1: the truss can rotate about
-- the pin, the supports do not stop every rigid motion, rejected.
#guard (Cert.verifyStabilityJson (triRigid.replace "\"restrained\":[false,true]"
  "\"restrained\":[true,false]") matches .error _)

-- Too few base directions: rejected.
#guard (Cert.verifyStabilityJson (triRigid.replace ",{\"node\":1,\"direction\":1}" "")
  matches .error _)

-- Unknown kinds are not confused with equilibrium certificates.
#guard Cert.certKind triStability == .ok "truss-stability"
#guard Cert.certKind goodCert == .ok "truss-equilibrium"


/-! ## Lyapunov certificates (discrete-time LTI) -/

open StateSpace in
/-- Closed loop of the sampled double integrator with `K = (1/4, 7/8)`. -/
def diA : Matrix (Fin 2) (Fin 2) ℚ := !![(7/8 : ℚ), (9/16 : ℚ); (-1/4 : ℚ), (1/8 : ℚ)]

open StateSpace in
/-- Its Lyapunov certificate (produced by `examples/python/lyapunov.py`). -/
def diCert : LyapunovCert (Fin 2) ℚ where
  P := !![(281/108 : ℚ), (85/72 : ℚ); (85/72 : ℚ), (97/48 : ℚ)]
  eps := (1/2 : ℚ)
  rho := (1781/1997 : ℚ)
  L₁ := !![(1 : ℚ), (0 : ℚ); (255/454 : ℚ), (1 : ℚ)]
  D₁ := ![(227/108 : ℚ), (4673/5448 : ℚ)]
  L₂ := !![(1 : ℚ), (0 : ℚ); (-51/287 : ℚ), (1 : ℚ)]
  D₂ := ![(1435/1997 : ℚ), (869717/1146278 : ℚ)]

/-- Kernel-checked validity. -/
theorem diCert_valid : diCert.Valid diA := by decide +kernel

/-- Hence every state of the closed loop converges to zero. -/
example (x : Fin 2 → ℚ) (i : Fin 2) :
    Filter.Tendsto (fun k => ((diA ^ k).mulVec x) i) Filter.atTop (nhds 0) :=
  diCert_valid.tendsto_zero x i

/-- A certificate for a stable system does not certify an unstable one. -/
example : ¬ diCert.Valid !![(11/10 : ℚ), 1/10; 0, 9/10] := by decide +kernel

/-! ## Lyapunov certificates (continuous-time LTI) -/

open StateSpace in
/-- Mass-spring-damper `x'' + x'/2 + x = 0`, state `(x, x')`. -/
def msdA : Matrix (Fin 2) (Fin 2) ℚ := !![(0 : ℚ), 1; -1, -1/2]

open StateSpace in
/-- Its certificate (produced by `examples/python/lyapunov_continuous.py`). -/
def msdCert : CTLyapunovCert (Fin 2) ℚ where
  P := !![(9/4 : ℚ), 1/2; 1/2, 2]
  eps := 1/2
  alpha := 1/17
  L₁ := !![(1 : ℚ), 0; 2/7, 1]
  D₁ := ![7/4, 19/14]
  L₂ := !![(1 : ℚ), 0; -2/25, 1]
  D₂ := ![25/34, 19/25]

/-- Kernel-checked validity over `ℚ`. -/
theorem msdCert_valid : msdCert.Valid msdA := by decide +kernel

/-- Hence every real solution of `ẋ = A x` converges to zero. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x ((msdA.map (Rat.cast : ℚ → ℝ)).mulVec (x t)) t) (i : Fin 2) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  msdCert_valid.map_rat.tendsto_zero hx i

/-- The certificate does not certify the undamped oscillator. -/
example : ¬ msdCert.Valid !![(0 : ℚ), 1; -1, 0] := by decide +kernel

/-- The JSON checker accepts the same certificate. -/
def msdJson : String :=
  "{\"kind\":\"ctlti-lyapunov\",\"A\":[[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]," ++
  "[{\"num\":-1,\"den\":1},{\"num\":-1,\"den\":2}]],\"P\":[[{\"num\":9,\"den\":4}," ++
  "{\"num\":1,\"den\":2}],[{\"num\":1,\"den\":2},{\"num\":2,\"den\":1}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":2},\"alpha\":{\"num\":1,\"den\":17}," ++
  "\"L1\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":7}," ++
  "{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":7,\"den\":4},{\"num\":19,\"den\":14}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":25}," ++
  "{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":25,\"den\":34},{\"num\":19,\"den\":25}]}"

#guard (Cert.verifyCTLyapunovJson msdJson).toBool
#guard Cert.certKind msdJson == .ok "ctlti-lyapunov"
-- A zero decay rate is rejected.
#guard (Cert.verifyCTLyapunovJson (msdJson.replace "\"alpha\":{\"num\":1,\"den\":17}"
  "\"alpha\":{\"num\":0,\"den\":1}") matches .error "alpha must be > 0")

/-! ## Water distribution networks -/

/-- Reservoir 0 (head 10) feeding junctions 1 and 2 in series. -/
def chainNet : PipeNetwork 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩]⟩
  resistance := ![100, 200]
  resistance_pos := by decide
  reservoir := ![true, false, false]
  reservoirHead := ![10, 0, 0]
  demand := ![0, 1/10, 1/10]

/-- Flows `1/5`, `1/10`; heads `10, 6, 4` (`10 − 100·(1/5)² = 6`). -/
def chainState : chainNet.State := ⟨![1/5, 1/10], ![10, 6, 4]⟩

/-- Kernel-checked: an exact steady state (tolerance `0`). -/
theorem chainState_valid : chainState.Valid 0 := by decide +kernel

/-- Hence the reservoir supplies exactly the total demand. -/
example : ∑ i, chainState.supply i = ∑ i, chainNet.demand i := chainState_valid.total_supply

/-- And the pipes dissipate energy. -/
example : 0 ≤ ∑ i, chainState.head i * (chainState.supply i - chainNet.demand i) :=
  chainState_valid.power_nonneg

/-- The same network as a JSON certificate. -/
def chainJson : String :=
  "{\"kind\":\"pipe-network\",\"pipes\":[{\"u\":0,\"v\":1,\"resistance\":{\"num\":100," ++
  "\"den\":1}},{\"u\":1,\"v\":2,\"resistance\":{\"num\":200,\"den\":1}}]," ++
  "\"reservoirs\":[{\"node\":0,\"head\":{\"num\":10,\"den\":1}}]," ++
  "\"demands\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":10},{\"num\":1,\"den\":10}]," ++
  "\"flows\":[{\"num\":1,\"den\":5},{\"num\":1,\"den\":10}]," ++
  "\"heads\":[{\"num\":10,\"den\":1},{\"num\":6,\"den\":1},{\"num\":4,\"den\":1}]," ++
  "\"tolerance\":{\"num\":0,\"den\":1}}"

#guard (Cert.verifyPipeNetworkJson chainJson).toBool
#guard Cert.certKind chainJson == .ok "pipe-network"
-- A wrong head at junction 2 violates the energy equation of pipe 1.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":4,\"den\":1}"
  "{\"num\":5,\"den\":1}")).toBool
-- A flow that breaks continuity at junction 1 is rejected.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":1,\"den\":5}"
  "{\"num\":1,\"den\":4}")).toBool

/-! ## Truss design: member strength and Euler buckling -/

/-- The triangle over `ℚ`, load `(0, −2)` at the apex. -/
def triMeshQ : Mesh 3 2 ℚ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]]
    [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 1, by decide⟩]

def triBCQ : Boundary triMeshQ where
  supports := [Support.pinned 0 (by decide), Support.roller 1 1]
  nonempty := by simp
  attached := by decide

def triSolQ : TrussSolution triBCQ where
  q := ![-1, -1, 1/2]
  P := ![0, 0, ![0, -2]]
  r := ![![0, 1], ![0, 1], 0]

/-- Every member: `A = 1`, `σ_allow = σ_y = 10`, `E = 100`, `I = 1`. -/
def triProps : Fin triMeshQ.numElements → MemberProps ℚ := fun _ => ⟨1, 10, 10, 100, 1⟩

theorem triSolQ_valid : triSolQ.Valid := by decide +kernel

/-- Kernel-checked design check with buckling factor `γ = 2`. -/
theorem triDesign_ok : triSolQ.DesignOK .eulerV1 triProps ⟨2, 1, 9869 / 1000⟩ := by
  decide +kernel

/-- The same design under Johnson's parabola. -/
example : triSolQ.DesignOK .johnsonV1 triProps ⟨2, 1, 9869 / 1000⟩ := by decide +kernel

/-- `9.869` is a certified lower bound of `π²`; `9.87` is not. -/
example : (9869 / 1000 : ℚ) ≤ piSqCertified := by decide +kernel
example : ¬ (9870 / 1000 : ℚ) ≤ piSqCertified := by decide +kernel

/-- Member 0 of the triangle (the left rafter, in compression). -/
def rafter : Fin triMeshQ.numElements := ⟨0, by decide⟩

/-- Hence, over `ℝ`, the compressed member 0 (`N = −√2`) is below its Euler
load divided by `γ`. -/
example : |((triSolQ.q rafter : ℚ) : ℝ) * Real.sqrt (triMeshQ.sqLength (triMeshQ.elem rafter))| ≤
    BucklingLaw.eulerV1.capacity (triProps rafter) ⟨2, 1, 9869 / 1000⟩
      (triMeshQ.sqLength (triMeshQ.elem rafter)) :=
  triDesign_ok.buckling (piSqCertified_le (by decide +kernel)) rafter (by decide)

/-- The same design as a JSON certificate. -/
def triDesignJson : String :=
  (goodCert.replace "{\n  \"dim\"" "{\"kind\":\"truss-design\",\n  \"dim\"").replace
    "\n}" (",\"members\":[" ++ triMember ++ "," ++ triMember ++ "," ++ triMember ++ "]," ++
      "\"strengthLaw\":{\"name\":\"allowable-stress\",\"version\":1}," ++
      "\"bucklingLaw\":{\"name\":\"euler\",\"version\":1}," ++
      "\"effectiveLengthFactor\":{\"num\":1,\"den\":1}," ++
      "\"piSqLower\":{\"num\":9869,\"den\":1000}," ++
      "\"bucklingFactor\":{\"num\":2,\"den\":1}}")
where
  triMember : String :=
    "{\"area\":{\"num\":1,\"den\":1},\"allowableStress\":{\"num\":10,\"den\":1}," ++
    "\"yieldStress\":{\"num\":10,\"den\":1}," ++
    "\"youngModulus\":{\"num\":100,\"den\":1},\"secondMoment\":{\"num\":1,\"den\":1}}"

#guard (Cert.verifyDesignJson triDesignJson).toBool
#guard Cert.certKind triDesignJson == .ok "truss-design"
-- Allowable stress 1/10: the members are overstressed.
#guard (Cert.verifyDesignJson (triDesignJson.replace
  "\"allowableStress\":{\"num\":10,\"den\":1}" "\"allowableStress\":{\"num\":1,\"den\":10}")
  matches .error "members[0]: strength check fails (axial force exceeds area × allowableStress)")
-- A buckling factor of 10000 makes the compressed members fail.
#guard (Cert.verifyDesignJson (triDesignJson.replace "\"bucklingFactor\":{\"num\":2,"
  "\"bucklingFactor\":{\"num\":10000,") matches .error "members[0]: buckling check \
    fails (law euler version 1: above its capacity or outside its range)")
-- A law must be named with a known version; `π²` must be bounded from below.
#guard !(Cert.verifyDesignJson (triDesignJson.replace "\"euler\",\"version\":1"
  "\"euler\",\"version\":2")).toBool
#guard (Cert.verifyDesignJson (triDesignJson.replace "\"euler\"" "\"johnson-parabola\"")).toBool
#guard (Cert.verifyDesignJson (triDesignJson.replace "9869,\"den\":1000" "987,\"den\":100")
  matches .error "piSqLower is not a certified lower bound of π²")

/-! ## DC power flow -/

/-- Three buses in a triangle, `b = 10` p.u. on every line, limit `1`; slack
bus 0, a load of `1` at bus 1 and a generator of `1/2` at bus 2. -/
def triGrid : DCGrid 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩
  susceptance := ![10, 10, 10]
  susceptance_pos := by decide
  limit := ![1, 1, 1]
  slack := 0
  injection := ![0, -1, 1/2]

/-- Angles `0, −1/20, 0`: flows `1/2, −1/2, 0`. -/
def triFlow : triGrid.State := ⟨![0, -1/20, 0]⟩

theorem triFlow_valid : triFlow.Valid := by decide +kernel
theorem triFlow_secure : triFlow.WithinLimits := by decide +kernel

/-- The slack generator supplies the missing `1/2`. -/
example : triFlow.slackInjection = -∑ i ∈ Finset.univ.erase triGrid.slack, triGrid.injection i :=
  triFlow_valid.slack_balance

/-- Post-contingency angles for the outage of each line. -/
def triPost : Fin triGrid.graph.numEdges → triGrid.State :=
  fun k => ⟨[![0, -3/20, -1/20], ![0, -1/10, 1/20], ![0, -1/20, 0]].getD k.val ![0, 0, 0]⟩

/-- Kernel-checked N−1 security with emergency limits `2`. -/
theorem triGrid_n1 : triGrid.N1Secure triFlow triPost (fun _ => 2) := by decide +kernel

/-- Hence after losing line 0 the other lines carry at most `2`. -/
example : |(triPost ⟨0, by decide⟩).flow ⟨1, by decide⟩| ≤ 2 :=
  triGrid_n1.post_within_limits _ _ (by decide)

/-- Two generators of `1/2` p.u. at buses 0 and 2, equal participation, capacity `2`. -/
def triGens : Fin 2 → DCGrid.Generator 3 ℚ := ![⟨0, 1/2, 1, 2⟩, ⟨2, 1/2, 1, 2⟩]

/-- Angles after the outage of each generator (with redispatch). -/
def triGenPost : Fin 2 → triGrid.State := ![⟨![0, -1/30, 1/30]⟩, ⟨![0, -1/15, -1/30]⟩]

/-- Kernel-checked: every single generator outage is survived. -/
theorem triGrid_genSecure : triGrid.GenSecure triGens triGenPost (fun _ => 2) := by
  decide +kernel

/-- The lost output is exactly replaced. -/
example : ∑ i, DCGrid.redispatch triGens triGrid 0 i = ∑ i, triGrid.injection i :=
  DCGrid.sum_redispatch triGens triGrid 0 (by decide +kernel)

/-- The same flow as a JSON certificate. -/
def triFlowBody : String :=
  "{\"kind\":\"dc-power-flow\",\"lines\":[" ++
  "{\"u\":0,\"v\":1,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":1,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":0,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}]," ++
  "\"slack\":0,\"injections\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":1}," ++
  "{\"num\":1,\"den\":2}],\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20}," ++
  "{\"num\":0,\"den\":1}]"

/-- Closed JSON object. -/
def triFlowJson : String := triFlowBody ++ "}"

#guard (Cert.verifyDCPowerFlowJson triFlowJson).toBool
#guard Cert.certKind triFlowJson == .ok "dc-power-flow"
/-- With all three post-contingency states: N−1 secure. -/
def triFlowN1Json : String :=
  triFlowBody ++
  ",\"emergencyLimits\":[{\"num\":2,\"den\":1},{\"num\":2,\"den\":1},{\"num\":2,\"den\":1}]," ++
  "\"contingencies\":[" ++
  "{\"line\":0,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-3,\"den\":20" ++
  "},{\"num\":-1,\"den\":20}]}," ++
  "{\"line\":1,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":10" ++
  "},{\"num\":1,\"den\":20}]}," ++
  "{\"line\":2,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20},{\"num\":0,\"den\":1}]}]}"

#guard (match Cert.verifyDCPowerFlowJson triFlowN1Json with | .ok V => V.n1 | .error _ => false)
-- Emergency limits of 1/2 are exceeded after the outage of line 0.
#guard (Cert.verifyDCPowerFlowJson (triFlowN1Json.replace
  "\"emergencyLimits\":[{\"num\":2,\"den\":1}" "\"emergencyLimits\":[{\"num\":1,\"den\":2}")
  matches .error _)
-- A limit of 1/4 on line 0 is exceeded by its flow 1/2.
#guard (Cert.verifyDCPowerFlowJson (triFlowJson.replace
  "\"limit\":{\"num\":1,\"den\":1}}," "\"limit\":{\"num\":1,\"den\":4}},")
  matches .error "lines[0]: flow 1/2 exceeds the limit 1/4")

/-! ## Linear vibrations: natural-frequency certificates -/

/-- Two unit masses, springs `1–1–1` (ground–mass–mass–ground): `K = !![2, −1; −1, 2]`,
natural `ω² = 1` and `3`. -/
def twoMass : LinearVibration (Fin 2) ℚ := ⟨1, 0, !![2, -1; -1, 2]⟩

/-- Certificate `λ = 1/2`: `K − λ M = L diag(3/2, 5/6) Lᵀ`, `M − I/2 = diag(1/2, 1/2)`. -/
def twoMassCert : LinearVibration.FreqCert (Fin 2) ℚ :=
  ⟨1/2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩

theorem twoMassCert_valid : twoMassCert.Valid twoMass := by decide +kernel

/-- Hence the in-phase mode `φ = (1, 1)`, `ω² = 1`, satisfies `ω² ≥ 1/2`. -/
example : twoMassCert.lam ≤ 1 :=
  twoMassCert_valid.le_of_mode (φ := ![1, 1]) (by decide) (by decide +kernel)

/-- `λ = 2` exceeds the first `ω² = 1`: no valid factorisation exists. -/
example : ¬ (⟨2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩ :
    LinearVibration.FreqCert (Fin 2) ℚ).Valid twoMass := by decide +kernel

/-- The same certificate as JSON. -/
def twoMassJson : String :=
  "{\"kind\":\"vibration-frequency\"," ++
  "\"M\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"K\":[[{\"num\":2,\"den\":1},{\"num\":-1,\"den\":1}],[{\"num\":-1,\"den\":1" ++
  "},{\"num\":2,\"den\":1}]]," ++
  "\"lambda\":{\"num\":1,\"den\":2},\"epsilon\":{\"num\":1,\"den\":2}," ++
  "\"L0\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D0\":[{\"num\":1,\"den\":2},{\"num\":1,\"den\":2}]," ++
  "\"L\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":3" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D\":[{\"num\":3,\"den\":2},{\"num\":5,\"den\":6}]}"

#guard (Cert.verifyFrequencyJson twoMassJson).toBool
#guard Cert.certKind twoMassJson == .ok "vibration-frequency"
#guard (Cert.verifyFrequencyJson (twoMassJson.replace "\"lambda\":{\"num\":1,\"den\":2}"
  "\"lambda\":{\"num\":2,\"den\":1}") matches .error "K - lambda·M ≠ L·diag(D)·Lᵀ")

/-! ## Forced vibration: steady-state response -/

/-- One degree of freedom: `ẍ + ẋ + 2 x = cos t`. -/
def oneDof : LinearVibration (Fin 1) ℚ := ⟨1, 1, 2⟩

/-- Steady state `x(t) = ½ cos t + ½ sin t`, amplitude `√2/2 ≤ 3/4`. -/
def oneDofCert : LinearVibration.HarmonicCert (Fin 1) ℚ := ⟨![1], 1, ![1/2], ![1/2], ![3/4]⟩

theorem oneDofCert_valid : oneDofCert.Valid oneDof := by decide +kernel

/-- Hence, at every real time, `|x(t)| ≤ 3/4`. -/
example (t : ℝ) :
    |LinearVibration.harmonic (fun i => ((oneDofCert.a i : ℚ) : ℝ))
      (fun i => ((oneDofCert.b i : ℚ) : ℝ)) (oneDofCert.Ω : ℝ) t 0| ≤ ((oneDofCert.A 0 : ℚ) : ℝ) :=
  oneDofCert_valid.map_rat.abs_le t 0

/-- An amplitude limit of `1/2` is too strict (`√2/2 > 1/2`). -/
example : ¬ (⟨![1], 1, ![1/2], ![1/2], ![1/2]⟩ :
    LinearVibration.HarmonicCert (Fin 1) ℚ).Valid oneDof := by decide +kernel

/-! ## Decay of free vibrations -/

/-- `ẍ + 3 ẋ + 2 x = 0` (poles `−1`, `−2`). -/
def dampedOsc : LinearVibration (Fin 1) ℚ := ⟨1, 3, 2⟩

/-- Its decay certificate (`α = 817/2000`), from `vibration_decay_certificate`. -/
def dampedCert : StateSpace.CTLyapunovCert (Fin 1 ⊕ Fin 1) ℚ where
  P := Matrix.fromBlocks !![13/6] !![1/2] !![1/2] !![1/3]
  eps := 17/180
  alpha := 817/2000
  L₁ := Matrix.fromBlocks 1 0 !![90/373] 1
  D₁ := Sum.elim ![373/180] ![7939/67140]
  L₂ := Matrix.fromBlocks 1 0 !![-2451/1379] 1
  D₂ := Sum.elim ![1379/6000] ![13313/8274000]

theorem dampedCert_valid : dampedCert.Valid (LinearVibration.firstOrder 1 dampedOsc) := by
  decide +kernel

/-- Hence every free vibration of the oscillator decays like `e^{−0.4085 t}`. -/
example {x v : ℝ → Fin 1 → ℝ}
    (h : (⟨dampedOsc.M.map (Rat.cast : ℚ → ℝ), dampedOsc.C.map Rat.cast,
      dampedOsc.K.map Rat.cast⟩ : LinearVibration (Fin 1) ℝ).IsSolution x v) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 ^ 2 ≤ Real.exp (-(2 * (dampedCert.alpha : ℝ)) * t) *
      quadForm (dampedCert.P.map Rat.cast) (LinearVibration.state x v 0) /
        (dampedCert.eps : ℝ) := by
  have hc := dampedCert_valid.map_rat
  rw [LinearVibration.firstOrder_map] at hc
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℚ).map (Rat.cast : ℚ → ℝ) * dampedOsc.M.map Rat.cast =
      1 := by
    ext i j; fin_cases i; fin_cases j; simp [dampedOsc]
  exact LinearVibration.decay_sq_le hM hc h ht 0

/-! ## Static equilibrium of wrenches -/

/-- A column under a horizontal and a vertical load at its top (3 units high)
and its base reaction (force and moment). -/
def columnWrenches : Fin 2 → Wrench ℚ :=
  ![⟨![0, 0, 3], ![1, 0, -5], 0⟩, ⟨0, ![-1, 0, 5], ![0, -3, 0]⟩]

theorem column_balanced : Balanced 0 0 columnWrenches := by decide +kernel

/-- Hence the moment about the top of the column (or any point) vanishes. -/
example : momentAbout ![0, 0, 3] columnWrenches = 0 := column_balanced.momentAbout_eq_zero _

/-! ## Discounted cash flow -/

/-- Invest 100, receive 60 twice: IRR ≈ 13.07 %. -/
def smallProject : Fin 3 → ℚ := ![-100, 60, 60]

example : Conventional smallProject := by decide +kernel
example : 0 < npv (1/10 : ℚ) smallProject ∧ npv (3/20 : ℚ) smallProject < 0 := by decide +kernel

/-- Hence an IRR lies between 10 % and 15 % (over `ℝ`); it is unique by
`Conventional.irr_unique`. -/
example : ∃ r ∈ Set.Ioo (1/10 : ℝ) (3/20), npv r (fun t => (smallProject t : ℝ)) = 0 := by
  refine exists_irr _ (by norm_num) (by norm_num) ?_ ?_
  · have := npv_cast (1/10) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : (0 : ℚ) < npv (1/10) smallProject)
  · have := npv_cast (3/20) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : npv (3/20 : ℚ) smallProject < 0)

/-- The JSON checker agrees. -/
def smallProjectJson : String :=
  "{\"kind\":\"cash-flow\",\"cashflows\":[{\"num\":-100,\"den\":1},{\"num\":60,\"den\":1}," ++
  "{\"num\":60,\"den\":1}],\"discountRate\":{\"num\":1,\"den\":25}," ++
  "\"irrBracket\":[{\"num\":1,\"den\":10},{\"num\":3,\"den\":20}]}"

#guard (match Cert.verifyCashFlowJson smallProjectJson with
  | .ok V => V.conventional && V.bracket.isSome | .error _ => false)
-- A bracket above the IRR is rejected.
#guard (Cert.verifyCashFlowJson (smallProjectJson.replace "{\"num\":1,\"den\":10}"
  "{\"num\":7,\"den\":50}") matches .error _)

/-! ## Two-sided frequency bound -/

/-- The trial vector `(1, 1)` of `twoMass` has Rayleigh quotient `1 = ω₁²`. -/
example : twoMassCert.lam ≤ LinearVibration.rayleigh twoMass ![1, 1] :=
  twoMassCert_valid.lam_le_rayleigh (by decide +kernel)

/-! ## Potentials, walks and bounded disturbances -/

/-- A countdown `x ↦ x − 3` that runs while `x > 0` from `10`: the ranking
bound gives `(n − 1) · 3 < 10` for any `n` iterations. -/
example (n : ℕ) (hn : 1 ≤ n) (h : ∀ k < n, 0 < (fun x : ℤ => x - 3)^[k] 10) :
    ((n - 1 : ℕ) : ℤ) * 3 < 10 :=
  Potential.ranking_bound (fun x : ℤ => x - 3) (fun x => 0 < x) id 3 (fun _ _ => le_rfl)
    (fun _ hx => hx) 10 n hn h

/-- Edge `0 → 1` of `tri`. -/
def triE0 : Fin tri.numEdges := ⟨0, by decide⟩

/-- Edge `1 → 2` of `tri`. -/
def triE1 : Fin tri.numEdges := ⟨1, by decide⟩

/-- The edges `0 → 1 → 2` of `tri` form a walk from `0` to `2`. -/
example : tri.IsWalk 0 2 [triE0, triE1] := by decide

/-- Taken in the other order they do not. -/
example : ¬ tri.IsWalk 0 2 [triE1, triE0] := by decide

/-- Weak duality: unit edge costs are at most the drops of `π = (2, 1, 0)`, so
the walk `0 → 1 → 2` costs at most `π 0 − π 2 = 2`. -/
example : ([triE0, triE1].map fun _ => (1 : ℤ)).sum ≤ 2 - 0 :=
  FinGraph.IsWalk.cost_le (a := 0) (b := 2) (by decide) (fun _ => 1) ![2, 1, 0] (by decide)

/-- `x[k+1] = x[k]/2 + w[k]`, `|w[k]| ≤ 1/10`: `P = 4/3`, `ε = 1`, `ρ = 1/2`,
`η = 1/2` (so `ρ' = 3/4`, `γ = 1/75`, ultimate bound `x² ≤ 4/25`). -/
def halfJson (eta : String) : String :=
  "{\"kind\":\"dlti-lyapunov\",\"A\":[[{\"num\":1,\"den\":2}]],\"P\":[[{\"num\":4,\"den\":3}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":1},\"rho\":{\"num\":1,\"den\":2}," ++
  "\"L1\":[[{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":1,\"den\":3}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":1,\"den\":3}]," ++
  "\"disturbance\":{\"bound\":[{\"num\":1,\"den\":10}],\"eta\":" ++ eta ++ "}}"

#guard match Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":2}") with
  | .ok V => V.disturbance.map (fun d => (d.2.1, d.2.2)) == some ((1 : ℚ) / 2, 1 / 75)
  | .error _ => false

-- `η = 1` gives `(1 + η) ρ = 1`: rejected.
#guard !(Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":1}")).toBool

/-! ## One model for several engineering fields -/

/-- 2.4: methane combustion `CH₄ + 2 O₂ → CO₂ + 2 H₂O` (elements C, H, O;
species CH₄, O₂, CO₂, H₂O). -/
def methane : Reaction (Fin 3) (Fin 4) :=
  ⟨!![1, 0, 1, 0; 4, 0, 0, 2; 0, 2, 2, 1], ![-1, -2, 1, 2]⟩

example : methane.Balanced := by decide

/-- With one `O₂` instead of two the oxygen does not balance. -/
example : ¬ (⟨methane.composition, ![-1, -1, 1, 2]⟩ : Reaction (Fin 3) (Fin 4)).Balanced := by
  decide

/-- Hence the masses balance for any atomic masses (here C = 12, H = 1, O = 16). -/
example : ∑ s, (methane.nu s : ℚ) * methane.molarMass ![12, 1, 16] s = 0 :=
  (by decide : methane.Balanced).mass_conserved _

-- 2.5: glass fibres (72 GPa, 60 %) in epoxy (3.5 GPa): Reuss ≈ 8.3 ≤ Voigt = 44.6.
#guard Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] == 223 / 5
#guard decide (Composite.reuss ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] ≤
  Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2])

-- 2.6: half of the drug retained between doses: peaks 1, 3/2, 7/4, …, below 2.
#guard Dosing.peak (1 : ℚ) (1 / 2) 2 == 7 / 4

-- 2.7: 90 % then 50 % removal gives 95 % overall (between 90 % and 140 %).
#guard Treatment.removal ![(9 : ℚ) / 10, 1 / 2] == 19 / 20

-- 2.8: μ_max = 1/h, K_s = 2, Y = 1/2, D = 1/2 /h, S_in = 10: S* = 2, X* = 4.
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).sStar == 2
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).xStar == 4

-- 2.9: 90 % of V_max needs S = 9 K_m.
#guard (⟨10, 2⟩ : Enzyme ℚ).rate 18 == 9

/-- 2.10: halving a quantum dot quadruples its levels. -/
example (h m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    Nano.boxEnergy h m ((1 / 2) * L) 1 = 4 * Nano.boxEnergy h m L 1 := by
  rw [Nano.boxEnergy_scale h m L _ 1 hm hL (by norm_num)]
  ring

/-- 2.11: a 12-D process leaves at most `N₀ · 10⁻¹²` survivors. -/
example {ι : Type} [Fintype ι] (Dref Tref z N₀ : ℝ) (hD : 0 < Dref) (hN : 0 ≤ N₀) (t T : ι → ℝ)
    (hF : 12 * Dref ≤ Thermal.lethality 10 Tref z t T) :
    N₀ * ∏ i, (10 : ℝ) ^ (-(t i / Thermal.dValue 10 Dref Tref z (T i))) ≤ N₀ * (10 : ℝ) ^ (-12 : ℝ) :=
  Thermal.survivors_le (by norm_num) hD Tref z N₀ 12 hN t T hF

/-! ## Compliance (an invented rule, for the test only) -/

/-- A reference to the invented rule. -/
def testRef (clause : String) : RuleRef := ⟨"Englib tests", "invented", "1", clause, .none, .standard⟩

/-- Cases `(height, inspected)`: above 10, the height is limited to 20 and an
inspection is required. -/
def testRule : Rule (Nat × Prop) := ⟨[
  ⟨testRef "1", fun c => 10 < c.1, fun c => c.1 ≤ 20⟩,
  ⟨testRef "2", fun c => 10 < c.1, fun c => c.2⟩]⟩

/-- The height is checked; the inspection is left to evidence. -/
theorem testRule_given (p : Prop) : testRule.CompliesGiven [testRef "2"] (15, p) := by
  simp [Rule.CompliesGiven, testRule, testRef]

/-- With evidence of the inspection, the case complies. -/
example (p : Prop) (hp : p) : testRule.Complies (15, p) :=
  (testRule_given p).complies (by simp [testRule, testRef, hp])

/-- Too high: no evidence can help. -/
example (p : Prop) : ¬ testRule.Complies (30, p) := by
  simp [Rule.Complies, testRule]

/-! ## EN 1993-1-1:2005, axial compression -/

/-- Curve `b` at `λ = 1`: `χ = 0.5970`, so at least `0.5969`. -/
example : (0.5969 : ℝ) ≤ EN1993.chi .b 1 :=
  EN1993.le_chi (m := 1) .b (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])
    (by norm_num [EN1993.phi, EN1993.Curve.alpha, EN1993.plateau])

/-- HEB 200, S355, weak axis, curve `c`, `L_cr = 4 m` (N, mm). The partial
factors `1` are test values, not a national choice. -/
def heb200 (N : ℚ) (p₁ p₂ p₃ : Prop) : EN1993.Compression where
  NEd := N
  area := 7808
  fy := 355
  young := 210000
  inertia := 20030000
  length := 4000
  curve := .c
  national := ⟨.france, ⟨"Englib tests", "invented", "1", "1", .none, .standard⟩, 1, 1⟩
  ClassAtMost3 := p₁
  CurveFromTable62 := p₂
  TorsionNotGoverning := p₃

/-- 1400 kN complies once the evidence is given (slenderness at most `1.034`). -/
example (p₁ p₂ p₃ : Prop) (h₁ : p₁) (h₂ : p₂) (h₃ : p₃) :
    EN1993.compressionRule.Complies (heb200 1400000 p₁ p₂ p₃) :=
  EN1993.Compression.complies _ (piSq := 98696 / 10000) (m := 1034 / 1000)
    (by norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
      EN1993.Curve.alpha, EN1993.plateau, piSqCertified]) h₁ h₂ h₃

/-- 1500 kN fails the same check. -/
example (p₁ p₂ p₃ : Prop) :
    ¬ (heb200 1500000 p₁ p₂ p₃).Check (98696 / 10000) (1034 / 1000) := by
  norm_num [EN1993.Compression.Check, EN1993.Compression.ratio, heb200, EN1993.phi,
    EN1993.Curve.alpha, EN1993.plateau, piSqCertified]

/-! ## Nuclear engineering, regulations as data -/

/-- `k = 0.9`, one source neutron: never more than ten neutrons. -/
example (t : ℕ) : Nuclear.generation (9 / 10 : ℚ) 1 0 t ≤ 10 := by
  have h := Nuclear.generation_le (k := (9 / 10 : ℚ)) (s := 1) (n₀ := 0) (m := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl t
  norm_num at h ⊢
  exact h

/-- `k_eff = 0.93`, uncertainty `0.01`, margin `0.05` (invented): within it. -/
example (p : Prop) (k : ℝ) : (⟨93 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- `k_eff = 0.95` with the same uncertainty and margin is not. -/
example (p : Prop) (k : ℝ) : ¬ (⟨95 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- 20 mSv in each of two Januaries is within 20 mSv per twelve calendar months, not per
thirteen months. -/
example : Nuclear.MonthsOK 12 .calendarMonths 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] ∧
    ¬ Nuclear.MonthsOK 12 .anyDay 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] := by
  decide +kernel

/-- The country is a parameter: France has a regulation, Italy has none yet. -/
example : (Nuclear.DoseRegulation.find? "FR" "code-travail-dose-v1").isSome ∧
    Nuclear.DoseRegulation.find? "IT" "code-travail-dose-v1" = none ∧
    (Country.parse? "IT").isSome ∧ (Country.parse? "XX") = none := by
  decide +kernel

/-! ## Reactor physics -/

/-- Two unknowns: `k` is exactly `3/2`, and a rough importance brackets it. -/
example : Nuclear.ImportanceBound (ι := Fin 2) (fun i j => if i = j then (2 : ℚ) else 0)
    (fun i j => if i = j then 1 else 2) (fun _ => 1) (3 / 2) (3 / 2) := by
  decide +kernel

/-- One group of precursors: positive reactivity, growing power. -/
example (D : Nuclear.Delayed (Fin 1)) : 0 < D.inhour 1 :=
  (D.inhour_pos_iff fun i => by linarith [D.decay_pos i]).mpr one_pos

/-- 1200 °C, 10 % and 0.5 % pass the United States limits; 1205 °C does not. -/
example (p q : Prop) : ∀ R ∈ Nuclear.CoolingRegulation.find? "US" "10-cfr-50.46-v1",
    Nuclear.CoolingResult.Check ⟨1200, 1 / 10, 1 / 200, p, q⟩ R ∧
    ¬ Nuclear.CoolingResult.Check ⟨1205, 1 / 10, 1 / 200, p, q⟩ R := by
  simp [Nuclear.CoolingRegulation.find?, Nuclear.coolingRegulations, Nuclear.CoolingResult.Check,
    Nuclear.CoolingRegulation.Within, Nuclear.celsius, Country.unitedStates]
  norm_num

/-- Uncertainty `0.003` covers the worst bias of the published benchmarks. -/
example : Nuclear.worstBias Nuclear.fastBenchmarks ≤ 3 / 1000 := by
  rw [Nuclear.worstBias_fastBenchmarks]; norm_num

/-- The French design guide is a recommendation; the dose articles are binding. -/
example : (Nuclear.coreDesignRegulations.all fun R => R.voidRef.force == .recommendation) ∧
    (Nuclear.doseRegulations.all fun R => R.limits.all fun c => c.ref.force == .binding) := by
  decide +kernel

/-- Feedback with negative coefficients: one balanced power, at `P = 1`. -/
example (P : ℝ) :
    (⟨3, -1, -1, -1, id, id, id⟩ : Nuclear.Feedback).reactivity P < 0 ↔ 1 < P := by
  refine Nuclear.Feedback.reactivity_neg_iff _ (Nuclear.Feedback.reactivity_strictAnti _
    (by norm_num) (by norm_num) (by norm_num) strictMono_id monotone_id monotone_id) ?_
  norm_num [Nuclear.Feedback.reactivity]

/-- Fuel: stock 100, one per unit energy, conversion `1/2`, power 2: 50 units of time to 50. -/
example : (⟨100, 1, 1 / 2, 2⟩ : Nuclear.FuelUse ℚ).cycleLength 50 = 50 := by
  norm_num [Nuclear.FuelUse.cycleLength, Nuclear.FuelUse.netRate]

/-! ## Range of validity, plant -/

/-- Tests at 2 and 5: 4 is in range, 6 is refused, and so is a missing parameter. -/
example : Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 6)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("f", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [] := by
  decide +kernel

/-- Four trains of which two are needed survive a single failure; two of two do not. -/
example : Redundancy.SingleFailure (C := Fin 4) (Redundancy.atLeast 2) ∧
    ¬ Redundancy.SingleFailure (C := Fin 2) (Redundancy.atLeast 2) := by
  unfold Redundancy.SingleFailure
  rw [Redundancy.tolerates_atLeast_iff (by simp), Redundancy.tolerates_atLeast_iff (by simp)]
  simp

/-- A thick vessel is refused even at low stress. -/
example : (⟨1, 100, 5⟩ : Pressure.Vessel).Check 10 30 ∧
    ¬ (⟨1, 100, 50⟩ : Pressure.Vessel).Check 10 30 := by
  decide +kernel

/-- Invented store: 80 units at one unit per hour cover 72 hours, 70 do not. -/
example : (⟨80, 1⟩ : Nuclear.Store).Covers 72 ∧ ¬ (⟨70, 1⟩ : Nuclear.Store).Covers 72 := by
  decide +kernel

/-! ## Lattices, steam generator, containment, pressure equipment -/

/-- A use between the two lattices is accepted; power reactor enrichment is refused. -/
example : (⟨Nuclear.latticeCode, Nuclear.latticePoint (82 / 100),
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) ∧
    ¬ (⟨Nuclear.latticeCode, [("enrichment", 4), ("pelletDiameter", 52578 / 100000),
      ("pitch", 82 / 100), ("temperature", 25), ("boron", 0)],
      ⟨9 / 10, 5 / 1000, 5 / 100, True, 0⟩⟩ : Nuclear.Application).Check
        (Nuclear.latticeValidation 2) := by
  decide +kernel

/-- Invented steam generator: accepted in the tested range, refused outside it. -/
example : (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 3)] 300 ∧
    ¬ (⟨10, 30, 320, 280⟩ : Nuclear.SteamGenerator).Check
      [[("speed", 1)], [("speed", 5)]] [("speed", 6)] 300 := by
  decide +kernel

/-- Invented containment: accepted in the tested range, refused outside it. -/
example : (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 400)] 1000 400 400 ∧
    ¬ (⟨1000, 100, 300, 1 / 2⟩ : Nuclear.Containment).Check
      [[("T", 300)], [("T", 450)]] [("T", 500)] 1000 400 400 := by
  decide +kernel

/-- Invented steels: 50 J is enough at 590 MPa and not at 600 MPa. -/
example : ∀ R ∈ Nuclear.materialRegulations,
    R.Holds ⟨22 / 100, 50, 590⟩ ∧ ¬ R.Holds ⟨22 / 100, 50, 600⟩ := by
  decide +kernel

/-- Invented circuit: a test at 1.2 times the design pressure passes, 1.19 does not. -/
example : ∀ R ∈ Nuclear.circuitRegulations,
    R.Check ⟨100, 100, 100, 105, 115, 120, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ ∧
    ¬ R.Check ⟨100, 100, 100, 105, 115, 119, 10, ⟨2, 2, 2, 2, 2⟩, True⟩ := by
  decide +kernel

/-! ## Reference data -/

/-- Between the rod experiments: accepted. Enrichment 5 % or too much boron: refused. -/
example :
    let use (e b : ℚ) : Nuclear.Application := ⟨Nuclear.rodCode,
      [("enrichment", e), ("fissionEnergy", 3 / 10), ("pitch", 13 / 10), ("waterToFuel", 18 / 10),
        ("hydrogenToFissile", 120), ("boron", b)], ⟨9 / 10, 2 / 100, 5 / 100, True, 0⟩⟩
    (use 4 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 5 1000).Check (Nuclear.rodValidation (5 / 1000) 2) ∧
      ¬ (use 4 3000).Check (Nuclear.rodValidation (5 / 1000) 2) := by
  decide +kernel

/-- The building of the tests is in range; one ten times larger is refused. -/
example :
    Validity.InHull Nuclear.cvtrRange [("volume", Nuclear.cvtrVolume), ("steam", 7600)] ∧
    ¬ Validity.InHull Nuclear.cvtrRange
      [("volume", 10 * Nuclear.cvtrVolume), ("steam", 7600)] := by
  decide +kernel

/-- 1200 °C: within the American limit, not below the French one. -/
example : ∀ R ∈ Nuclear.coolingRegulations,
    (⟨1200, 1 / 10, 1 / 200, True, True⟩ : Nuclear.CoolingResult).Check R ↔
      R.country = .unitedStates := by
  decide +kernel

end Englib.Tests

/-! ## Beams and frames -/

/-- Invented timber beam (N, mm): accepted at 10 N/mm², refused at 5 N/mm². -/
example :
    let beam (stress : ℚ) : Beam.Design :=
      ⟨.simple, 4000, 2, 1000, 11000, 200000000 / 3, 100, stress, 16⟩
    (beam 10).Check ∧ ¬ (beam 5).Check := by
  decide +kernel

/-- The check is about beams that exist, and bounds their deflection. -/
example (d : Beam.Design) (h : d.Check) (hs : d.support = .cantilever) :
    ∃ v s M V : ℝ → ℝ,
      Beam.Cantilever (d.modulus * d.inertia) d.span d.uniform d.point v s M V ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ d.span → v x ≤ d.deflection := by
  obtain ⟨v, s, M, V, hb⟩ := Beam.exists_cantilever (d.modulus * d.inertia) d.span d.uniform d.point
  have hf : (0 : ℝ) < d.fibre := by exact_mod_cast h.1.2.2.2.2.2
  exact ⟨v, s, M, V, hb, fun x h0 hx =>
    (Beam.Design.cantilever_ok h hs hb h0 hx (y := 0) (by simpa using hf.le)).2⟩

/-- A cantilever of length 10 with the load 8 at its end: the fixing moment is 80. -/
example :
    let F : Frame 2 1 := ⟨![0, 10], ![0, 0], ![0], ![1]⟩
    let s (m : ℚ) : Frame.State 2 1 := ⟨![0], ![8], ![m], ![0], ![0, 0], ![8, -8], ![m, 0]⟩
    F.Equilibrium (s 80) ∧ ¬ F.Equilibrium (s 79) ∧
      F.StrengthOK (s 80) ⟨![1], ![8], ![80], ![0]⟩ ∧
      ¬ F.StrengthOK (s 80) ⟨![1], ![8], ![79], ![0]⟩ := by
  decide +kernel

/-! ## Pumps and heat exchangers -/

/-- Invented heat exchanger: accepted in the tested range, refused outside it or for too much
heat. -/
example :
    let x : Thermal.Exchanger := ⟨.counter, 10, 8, 15, 90, 20⟩
    let tests : List Validity.Point := [[("hot", 60)], [("hot", 100)]]
    x.Check tests [("hot", 90)] 300 ∧ ¬ x.Check tests [("hot", 120)] 300 ∧
      ¬ x.Check tests [("hot", 90)] 450 := by
  decide +kernel

/-- The check is about temperatures that exist. -/
example (x : Thermal.Exchanger) (tests : List Validity.Point) (use : Validity.Point) (n : ℚ)
    (hc : x.Check tests use n) :
    ∃ h c : ℝ → ℝ, Thermal.Exchange x.arrangement x.hotFlow x.coldFlow x.conductance h c ∧
      (n : ℝ) ≤ x.hotFlow * (h 0 - h 1) := by
  have h2 : (0 : ℝ) < x.coldFlow := by exact_mod_cast hc.2.1.2.1
  have h3 : (0 : ℝ) < x.conductance := by exact_mod_cast hc.2.1.2.2.1
  obtain ⟨h, c, e, hh, hk⟩ :=
    Thermal.exists_exchange x.arrangement (H := x.hotFlow) h2 h3 x.hot x.cold
  exact ⟨h, c, e, Thermal.Exchanger.needed_le_heat hc le_rfl e hh hk⟩

/-- Invented pump: accepted in the tested range; refused outside it, with a weak motor, and with
too little suction head. -/
example :
    let p (motor required : ℚ) : Fluid.Pump :=
      ⟨10, 1, 0, 1, 2, 0, 5, 1, required, 0, 1, 1 / 2, motor, 1, 2⟩
    let tests : List Validity.Point := [[("flow", 1)], [("flow", 3)]]
    (p 36 1).Check tests [] ∧ ¬ (p 36 1).Check [[("flow", 1)], [("flow", 3 / 2)]] [] ∧
      ¬ (p 35 1).Check tests [] ∧ ¬ (p 36 2).Check tests [] := by
  decide +kernel

/-! ## Circuits -/

/-- A source of 3 V feeds resistances of 1 and 2 ohm: the current is 1 A, and not 2 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![1, 2], ![0, 0], ![3, 0], ![0, 0],
        ![0, 0], ![0, 0]⟩
    let s (i : ℚ) : C.State := ⟨![0, 2], ![0, 0], ![i, i], ![0, 0]⟩
    C.Solves (s 1) ∧ ¬ C.Solves (s 2) := by
  decide +kernel

/-- Alternating current: 5 V across the resistance 3 and the reactance 4 gives 1 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![3, 1], ![4, 0], ![4, 0], ![4, 0],
        ![0, 0], ![0, 0]⟩
    C.Solves ⟨![0, 1], ![0, 0], ![1, 1], ![0, 0]⟩ := by
  decide +kernel

/-- Charging a capacitor: after 9 time constants at most a tenth of the distance is left. -/
example {y : ℝ → ℝ} (h : Transient.FirstOrder 1 1 y) (h0 : y 0 = 0) : |y 9 - 1| ≤ 1 / 10 := by
  refine h.settled one_pos (by norm_num) ?_
  rw [h0]
  norm_num

/-! ## Strength, fatigue, cracks, soil, channels, reliability, loans -/

/-- Invented fatigue curve: accepted in the tested range, refused outside it and for too much
damage. -/
example :
    let c : Fatigue.Curve := ⟨1000, 2⟩
    let tests : List Validity.Point := [[("stress", 1)], [("stress", 10)]]
    Fatigue.Check c tests [] [(5, 20), (2, 100)] 1 ∧ ¬ Fatigue.Check c tests [] [(11, 1)] 1 ∧
      ¬ Fatigue.Check c tests [] [(5, 20), (2, 100)] (8 / 10) := by
  decide +kernel

/-- Invented crack: 10 is enough toughness, 5 is not. -/
example : (⟨1, 100, 1 / 400, 10⟩ : Fracture.Crack).Check ∧
    ¬ (⟨1, 100, 1 / 400, 5⟩ : Fracture.Crack).Check := by
  decide +kernel

/-- Invented wall: a light one slides. -/
example : (⟨1 / 3, 18, 4, 200, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check ∧
    ¬ (⟨1 / 3, 18, 4, 100, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check := by
  decide +kernel

/-- A hydraulic jump from depth 1 to depth 2: the critical depth cubed is 3. -/
example : OpenChannel.energy (2 : ℚ) 2 = 3 ∧ (1 : ℚ) ^ 2 / 2 + 3 / 1 = 2 ^ 2 / 2 + 3 / 2 := by
  decide +kernel

/-- Voting with bad parts is worse than one part. -/
example : Reliability.twoOfThree (4 / 10 : ℚ) < 4 / 10 ∧
    9 / 10 < Reliability.twoOfThree (9 / 10 : ℚ) := by
  decide +kernel

/-- A loan of 100 at 10 % is repaid by two payments of 1210 / 21. -/
example : Loan.payment (100 : ℚ) (1 / 10) 2 = 1210 / 21 ∧
    Loan.balance (100 : ℚ) (1 / 10) (1210 / 21) 2 = 0 := by
  decide +kernel

/-- An ideal turbine exists: wind 3, rotor 2, behind 1, at the Betz limit. -/
example : ∃ w : Wind.Turbine ℚ, w.power = 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) :=
  ⟨⟨1, 1, 3, 2, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩

/-! ## Turbulent pipes, water in soil, lines -/

/-- Invented pipe: accepted in the tested range, refused outside it and for too much loss. -/
example :
    let p (speed allowed : ℚ) : Fluid.TurbulentPipe :=
      ⟨1 / 50, 100, 1, 1 / 1000, speed, 1 / 1000, 10, allowed⟩
    let tests : List Validity.Point :=
      [[("reynolds", 500), ("roughness", 1 / 1000)], [("reynolds", 3000), ("roughness", 1 / 100)]]
    (p 2 1).Check tests [] ∧ ¬ (p 4 10).Check tests [] ∧ ¬ (p 2 (1 / 10)).Check tests [] := by
  decide +kernel

/-- Two equal layers with permeabilities 1 and 3: 3/2 across and 2 along. -/
example : Geotech.acrossLayers ![(1 : ℚ), 3] ![1, 1] = 3 / 2 ∧
    Geotech.alongLayers ![(1 : ℚ), 3] ![1, 1] = 2 := by
  decide +kernel

/-- A line of resistance 1 and reactance 2, with 10 at the far end and the current 1. -/
example : PowerLine.IsFlow (1 : ℚ) 2 10 1 0 11 2 := ⟨by norm_num, by norm_num⟩

/-! ## Drift, footings, heating, separation, storage -/

/-- A shrinking state is accepted; a growing one is refused. -/
example :
    let c (a : ℚ) : Drift.Loop 1 :=
      ⟨fun _ _ => a, fun _ _ => 1 / 10, ![1 / 4], ![1], ![1], ![1]⟩
    (c (1 / 2)).Check ∧ ¬ (c 1).Check := by
  decide +kernel

/-- Footing: accepted; refused for a load that lifts one side. -/
example :
    let f (moment : ℚ) : Geotech.Footing 1 := ⟨2, 2, 600, moment, 250, ![2], ![20000], 1 / 10⟩
    (f 50).Check ∧ ¬ (f 250).Check := by
  decide +kernel

/-- Heating: accepted; refused when too weak. -/
example :
    let h (heating : ℚ) : Building.House :=
      ⟨20, 0, [⟨10, 1 / 10, 1 / 10, [(1 / 10, 1 / 10)]⟩], 1, heating, 15⟩
    (h 200).Check ∧ ¬ (h 100).Check := by
  decide +kernel

/-- Equal parts of substances with numbers 2 and 1/2: half becomes vapour. -/
example :
    let c (lo hi : ℚ) : Flash.Feed 2 := ⟨![1 / 2, 1 / 2], ![2, 1 / 2], lo, hi⟩
    (c (1 / 2) (1 / 2)).Check ∧ ¬ (c (3 / 5) 1).Check := by
  decide +kernel

/-- Storage: accepted; refused when the battery starts too empty. -/
example :
    let p (start : ℚ) : Storage.Plant :=
      ⟨1 / 2, 1, start, 1, 10, 4, 4, 0, [⟨0, 1, 0, 0, 1⟩, ⟨3, 1, 0, 2, 0⟩]⟩
    (p 2).Check ∧ ¬ (p 1).Check := by
  decide +kernel

/-! ## Tolerances, concrete, planning, barges -/

/-- Two parts: accepted; refused with twice the tolerance. -/
example :
    let c (t : ℚ) : Uncertainty.Stack 2 := ⟨![1, -1], ![10, 9], ![t, t], 1 / 2, 3 / 2⟩
    (c (1 / 4)).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Concrete: accepted; refused when there is so much steel that the concrete fails first. -/
example :
    let c (steel : ℚ) : Concrete.Section :=
      ⟨300, 500, steel, 435, 200000, 20, 4 / 5, 7 / 2000, 200000000⟩
    (c 1200).Check ∧ ¬ (c 5000).Check := by
  decide +kernel

/-- Plan of two tasks in a row: accepted; refused when they overlap. -/
example :
    let p : Industrial.Project 2 := ⟨![2, 3], [(0, 1)]⟩
    p.Check ![0, 2] 5 [0, 1] ∧ ¬ p.Check ![0, 1] 4 [0, 1] := by
  decide +kernel

/-- Barge: accepted; refused when its load is too high. -/
example :
    let b (centre : ℚ) : Floating.Barge := ⟨20, 10, 3, 400000, centre, 1000, 1 / 5, 1⟩
    (b 2).Check ∧ ¬ (b 5).Check := by
  decide +kernel

/-! ## Cables, storeys, electronics, queues, quality, doses -/

/-- Cable: accepted; refused when too weak. -/
example :
    let c (strength : ℚ) : Cable.Design := ⟨100, 10, 2000, strength, 7⟩
    (c 2200).Check ∧ ¬ (c 2000).Check := by
  decide +kernel

/-- Two floors: accepted; refused when the lower storey is too soft. -/
example :
    let b (k : ℚ) : Seismic.Building :=
      ⟨2, fun _ => 1, fun i => if i = 0 then k else 10, fun _ => 2, fun _ => 1 / 5⟩
    (b 10).Check ∧ ¬ (b 9).Check := by
  decide +kernel

/-- XOR in two ways: accepted; refused against a single NAND. -/
example :
    let x : Logic.Circuit := ⟨[(0, 1), (0, 2), (1, 2), (3, 4)], [5]⟩
    let y : Logic.Circuit := ⟨[(0, 0), (1, 1), (0, 3), (2, 1), (4, 5)], [6]⟩
    (⟨2, x, y⟩ : Logic.Pair).Check ∧ ¬ (⟨2, x, ⟨[(0, 1)], [2]⟩⟩ : Logic.Pair).Check := by
  decide +kernel

/-- Amplifier: accepted; refused when its own gain is too small. -/
example :
    let c (alone : ℚ) : Amplifier.Design := ⟨alone, 990, 1010, 8910, 9090, 97 / 10, 103 / 10⟩
    (c 100000).Check ∧ ¬ (c 50).Check := by
  decide +kernel

/-- Waiting line: accepted; refused with fewer places. -/
example :
    let c (places : ℕ) : Queue.Line := ⟨8, 10, places, 3 / 100⟩
    (c 10).Check ∧ ¬ (c 5).Check := by
  decide +kernel

/-- Sampling plan: accepted; refused when too many bad parts are allowed. -/
example :
    let c (allowed : ℕ) : Quality.Plan := ⟨10, allowed, 1 / 100, 1 / 20, 1 / 2, 1 / 10⟩
    (c 1).Check ∧ ¬ (c 4).Check := by
  decide +kernel

/-- Doses: accepted; refused when too large. -/
example :
    let c (dose : ℚ) : Dosing.Plan := ⟨dose, 2 / 5, 3 / 5, 3, 6, 25⟩
    (c 10).Check ∧ ¬ (c 12).Check := by
  decide +kernel

/-! ## Grids, springs, joints, controllers, chemistry -/

/-- One line and a load: accepted; refused when its limit is too low. -/
example :
    let c (limit : ℚ) : ACGrid.Case 2 :=
      ⟨⟨⟨[⟨0, 1, by decide⟩]⟩, fun _ => 0, fun _ => 1 / 10⟩, ⟨![1, 1], ![0, -1 / 10]⟩,
        ![0, -1], ![0, 1 / 10], ![true, false], 1 / 10, 9 / 10, 11 / 10, fun _ => limit⟩
    (c 2).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Spring: accepted; refused with a thin wire. -/
example :
    let c (wire : ℚ) : Spring.Design := ⟨200, 30, wire, 8, 80000, 6 / 5, 400, 30⟩
    (c 4).Check ∧ ¬ (c 3).Check := by
  decide +kernel

/-- Two bolts: accepted; refused with a larger moment. -/
example :
    let c (m : ℚ) : Group.Joint 2 ℚ := ⟨![1, 1], ![-1, 1], ![0, 0], 2, 0, m⟩
    (c 2).Check 2 ∧ ¬ (c 4).Check 2 := by
  decide +kernel

/-- Controller: accepted; refused when it adds up the error too fast. -/
example :
    let c (ki : ℚ) : PID.Loop := ⟨1, 2, 1 / 2, 2, 20, ki, 5⟩
    (c 10).Check ∧ ¬ (c 100).Check := by
  decide +kernel

/-- `A = B` with constant 1 stops halfway: accepted; refused with a bracket that misses it. -/
example :
    let c (hi : ℚ) : Equilibrium.Bracket 2 := ⟨![1, 0], ![1, 0], ![0, 1], 1, 2 / 5, hi⟩
    (c (3 / 5)).Check ∧ ¬ (c (9 / 20)).Check := by
  decide +kernel

/-- Column: accepted; refused with fewer stages. -/
example :
    let c (stages : ℕ) : Distillation.Column :=
      ⟨⟨5 / 2, 2, 1 / 2, 95 / 100, 1 / 2, 5⟩, stages⟩
    (c 11).Check ∧ ¬ (c 8).Check := by
  decide +kernel

/-! ## Cars, routes, risk -/

/-- Car: accepted; refused when it is too fast. -/
example :
    let c (speed : ℚ) : Braking.Design := ⟨speed, 3 / 2, 5, 45⟩
    (c 14).Check ∧ ¬ (c 28).Check := by
  decide +kernel

/-- Route with a detour that is shorter: accepted; the direct link is refused. -/
example :
    let g : Routing.Network := ⟨[(0, 1, 4), (0, 2, 1), (2, 1, 2)]⟩
    let p : ℕ → ℚ := fun i => if i = 1 then 3 else if i = 2 then 1 else 0
    g.Check [(0, 2, 1), (2, 1, 2)] 0 1 p ∧ ¬ g.Check [(0, 1, 4)] 0 1 p := by
  decide +kernel

/-- Two pumps: accepted; refused when one alone causes the accident. -/
example :
    let c (causes : List (Finset (Fin 2))) : Risk.Study 2 :=
      ⟨![1 / 100, 1 / 100], causes, 1 / 10000⟩
    (c [{0, 1}]).Check ∧ ¬ (c [{0}, {1}]).Check := by
  decide +kernel

/-- Bill: accepted; refused with a smaller budget. -/
example :
    let c (budget : ℚ) : Quantities.Bill 2 := ⟨![120, 85 / 2], ![140, 1150], budget⟩
    (c 70000).Check ∧ ¬ (c 60000).Check := by
  decide +kernel

/-- The car slides before it tips, for exact numbers. -/
example : Cornering.Upright (10 : ℚ) 50 (3 / 2) (1 / 2) 20 :=
  Cornering.upright_of_grips (μ := 4 / 5) (by norm_num [Cornering.Grips]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## Everyday models -/

-- 10 modules of 45 V on a cold day under a 1000 V inverter limit: 22 fit, 23 do not.
example : Photovoltaic.maxSeries 1000 45 = 22 := by decide +kernel

-- A 12-bit converter over 4.096 V: 1 mV steps.
example : Quantizer.lsb (4096 / 1000) 12 = 1 / 1000 := by norm_num [Quantizer.lsb]

-- A part 120 mm high in 0.2 mm layers: 600 layers.
example : Additive.layers 120 (2 / 10) = 600 := by decide +kernel

-- Boxes of 10 kg with a strength of 300 kg and a safety factor of 3: a stack of 11.
example : Packaging.maxStack 300 3 10 = 11 := by decide +kernel

-- Methane CH₄ needs 2 moles of O₂.
example : Combustion.oxygen (1 : ℚ) 4 0 = 2 := by norm_num [Combustion.oxygen]

-- The prismoidal formula and the integral agree for a cut with areas 10, 14, 22 m² over 20 m.
example : Earthwork.prismoidal (20 : ℚ) 10 14 22 = 20 * (10 + 4 * 14 + 22) / 6 := rfl

-- A camp of 1000 people with 250 people per tap needs 4 taps.
example : WaterSupply.taps 1000 250 = 4 := by decide +kernel

-- A 20-year bond paying 5 % at a 5 % yield is worth its face value.
example : Bond.price ((5 / 100) * 1000 : ℚ) 1000 (5 / 100) 20 = 1000 :=
  Bond.price_par (by norm_num) 20

-- A window of 21 frames keeps a link with a = 10 fully busy.
example : Window.utilization (21 : ℚ) 10 = 1 := by norm_num [Window.utilization]

-- One erlang of traffic on two lines: one call in five is blocked (Erlang B tables: 0.2).
example : ErlangB.blocking (1 : ℚ) 2 = 1 / 5 := by norm_num [ErlangB.blocking]

-- A duct box and a beam box that touch on all three axes clash; moved 1 m up, they do not.
example :
    let duct : Clash.Box ℚ := ⟨![0, 0, 3], ![10, 1/2, 7/2]⟩
    let beam : Clash.Box ℚ := ⟨![4, 0, 13/4], ![5, 8, 4]⟩
    let beamUp : Clash.Box ℚ := ⟨![4, 0, 17/4], ![5, 8, 5]⟩
    Clash.Overlap duct beam ∧ ¬ Clash.Overlap duct beamUp := by
  decide +kernel

-- A 1 m square has twice its area equal to 2 by the shoelace formula.
example : Shoelace.twiceArea (n := 4) (![0, 1, 1, 0] : Fin 4 → ℚ) ![0, 0, 1, 1] = 2 := by
  decide +kernel

-- The guard opens while the motor runs: the next scan stops it.
example : (Interlock.step ⟨true, true⟩ ⟨false, false, false⟩).running = false := rfl

-- A 3 m floor-to-floor height with risers of at most 18 cm needs 17 risers.
example : Stair.risers 3 (18 / 100) = 17 := by
  unfold Stair.risers
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- 40 % availability, 90 % performance, 95 % quality: OEE is 34.2 %.
example : OEE.oee (4 / 10 : ℚ) (9 / 10) (95 / 100) = 342 / 1000 := by norm_num [OEE.oee]

-- Fixed cost 12000, price 50, variable cost 20: break-even at 400 units.
example : BreakEven.quantity (50 : ℚ) 20 12000 = 400 := by norm_num [BreakEven.quantity]

-- 20 tex yarn is 180 denier.
example : Yarn.denier (20 : ℚ) 1000 = 9 * Yarn.tex 20 1000 := Yarn.denier_eq _ _

-- Grain of 1000 kg at 20 % moisture dried to 14 %: 1000 × 0.06 / 0.86 = 3000/43 kg of water.
example : Drying.removed (1000 : ℚ) (20 / 100) (14 / 100) = 3000 / 43 := by
  norm_num [Drying.removed, Drying.dried]

-- PERT estimate of 2, 4 and 12 days: (2 + 16 + 12) / 6 = 5 days.
example : Estimate.mean (2 : ℚ) 4 12 = 5 := by norm_num [Estimate.mean, Estimate.modeWeight]

-- A lagoon with k = 0.2 per day and 10 days of detention cuts 90 mg/L to 30 mg/L.
example : Lagoon.out (90 : ℚ) (2 / 10) 10 = 30 := by norm_num [Lagoon.out]

-- A bridge of 120, 120, 350, 350 Ω is balanced.
example : Wheatstone.out (5 : ℚ) 120 120 350 350 = 0 := by norm_num [Wheatstone.out]

-- 6 decimal reductions leave 1 of a million spores.
example : Sterilization.survivors (1000000 : ℚ) 6 = 1 := by norm_num [Sterilization.survivors]

-- A sensor reads 4 at 0 °C and 20 at 100 °C: a reading of 12 is 50 °C.
example : Calibration.value (4 : ℚ) 0 20 100 12 = 50 := by norm_num [Calibration.value]

-- Porosity 0.4 gives the void ratio 2/3.
example : Packing.voidRatio (4 / 10 : ℚ) = 2 / 3 := by norm_num [Packing.voidRatio]

-- 20 km at 10 km/h against a current of 2 km/h takes 2.5 h.
example : Passage.time (20 : ℚ) 10 (-2) = 5 / 2 := by norm_num [Passage.time]

-- K u = f with K = [4 1; 1 4], f = (5, 5). A solver answers (0.99, 1). With R the inverse of the
-- diagonal, the rows of 1 − R K add up to 1/4 and R (f − K v) is at most 1/100: the answer is
-- within (1/100) / (3/4) = 1/75 of the exact solution.
example (u : Fin 2 → ℚ) (hu : Matrix.mulVec !![(4 : ℚ), 1; 1, 4] u = ![5, 5]) (i : Fin 2) :
    |u i - ![99 / 100, 1] i| ≤ 1 / 75 := by
  have h := VerifiedSolve.error_bound (R := !![1 / 4, 0; 0, 1 / 4]) (q := 1 / 4) (ρ := 1 / 100)
    (v := ![99 / 100, 1])
    (by
      intro i
      fin_cases i <;> simp [Matrix.one_apply, Fin.sum_univ_two])
    (by norm_num) hu
    (by
      intro i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num) i
  convert h using 1
  norm_num

-- One bar of capacity 10 holding the load p = 1: the load factor 10 is static, and stretching
-- the bar is a mechanism with factor 10, so the collapse factor is exactly 10.
example : LimitAnalysis.Static !![(1 : ℚ)] ![10] ![1] 10 ![10] := by
  refine ⟨?_, fun k => ?_⟩
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · fin_cases k
    simp

example : LimitAnalysis.dissipation !![(1 : ℚ)] ![10] ![1] / dotProduct ![(1 : ℚ)] ![1] = 10 := by
  simp [LimitAnalysis.dissipation, Matrix.vecMul, dotProduct]

-- Dead load 40 (factor 1 to 1.35) and live load −10 (factor 0 to 1.5): the worst sum is 54.
example : Envelope.worst ![(1 : ℚ), 0] ![135 / 100, 15 / 10] ![40, -10] = 54 := by
  simp [Envelope.worst, Fin.sum_univ_two]
  norm_num

-- A strength between 230 and 250 times a factor between 0.9 and 1.1 lies between 207 and 275.
example : Interval.mul (⟨230, 250⟩ : Interval ℚ) ⟨9 / 10, 11 / 10⟩ = ⟨207, 275⟩ := by
  simp [Interval.mul]
  norm_num

-- The formula 2 x + 1 with x between 1 and 3 lies between 3 and 7.
example : Formula.enclose #[⟨1, 3⟩]
    (.add (.mul (.const 2) (.var 0)) (.const 1)) = some ⟨3, 7⟩ := by
  simp [Formula.enclose, Interval.mul, Interval.add, Interval.const]
  norm_num

-- The matrix [[2, 1], [1, 2]] is positive definite: L = [[1, 0], [1/2, 1]], D = (2, 3/2).
example : Stability.LDLCert (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) !![1, 0; 1 / 2, 1]
    ![2, 3 / 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

-- The square root of an input in its range lies below the end of the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sqrt (.var 0)) = some I) : Real.sqrt (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- e lies between the two computed fractions.
example : (ExpBounds.expLo 1 : ℝ) ≤ Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ExpBounds.expHi 1 :=
  ⟨ExpBounds.expLo_le 1, ExpBounds.le_expHi 1⟩

-- x² − 2 changes sign between 1 and 2, so it has a root there (√2).
example : ∃ t ∈ Set.Icc (1 : ℝ) 2,
    Formula.eval (Function.update (fun _ => 0) 0 t) (.sub (.pow (.var 0) 2) (.const 2)) = 0 := by
  refine Formula.exists_root (box := #[⟨1, 2⟩]) (I := ⟨-1, 2⟩) (by norm_num) ?_ ?_ ?_
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.enclose, Formula.powI, Interval.mul, Interval.sub, Interval.const]
    norm_num
  · left
    norm_num [Formula.eval]

-- π lies between the two fractions of `TrigBounds`.
example : (TrigBounds.piLo : ℝ) < Real.pi ∧ Real.pi < TrigBounds.piHi :=
  ⟨TrigBounds.piLo_lt, TrigBounds.lt_piHi⟩

-- The sine of an input in its range lies in the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sin (.var 0)) = some I) : Real.sin (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- The derivative of x² in x is 2 x (written by the rules as (1 + 1) x¹ · 1).
example : Formula.diff 0 (.pow (.var 0) 2) =
    .mul (.mul (.const 2) (.pow (.var 0) 1)) (.const 1) := by
  simp [Formula.diff]
  norm_num

-- A positive definite matrix gives at most one solution.
example (M : Matrix (Fin 2) (Fin 2) ℚ) (h : Stability.PosDef M) (u v : Fin 2 → ℚ)
    (e : M.mulVec v = M.mulVec u) : v = u :=
  h.eq_of_mulVec_eq e

-- A value read from a table on [a, b] lies between the computed lowest and highest values.
example (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    Table.rangeLo [((0 : ℚ), (2 : ℚ)), (1, 4)] (0 : ℝ) 1 ≤
      Table.interp [((0 : ℚ), (2 : ℚ)), (1, 4)] t :=
  Table.rangeLo_le (by decide) ht.1 ht.2

-- A table of two inputs: rows at y = 0 (values 0 to 2) and y = 1 (values 4 to 6). On the whole
-- square the computed range is [0, 6], and at (1/2, 1/2) the value is 1 + 2 = 3.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 1⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (0, 6)
#guard (Table2.interp [((0 : ℚ), [((0 : ℚ), (0 : ℚ)), (1, 2)]), (1, [(0, 4), (1, 6)])]
    (1 / 2 : ℚ) (1 / 2)) = 3
-- Its slopes on the square: along x every row rises by 2 (slope 2), along y the rows differ by
-- 4 (slope between 4 − 2 = 2 and 6 − 0 = 6, from the row ranges).
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 0 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 2)
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 1 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 6)
-- Read outside its rows (y up to 2), the table is refused.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 2⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).isNone

-- x (1 − x) ≤ 0.2501 on [0, 1] (true highest value 0.25). With the plain range alone this needs
-- about 5000 pieces; with the mean-value range 256 pieces (split 8) are enough.
#guard (Englib.Cert.verifyRobustJson
  "{\"kind\": \"robust\", \"formula\": {\"op\": \"mul\", \"args\": [{\"input\": 0},
    {\"op\": \"sub\", \"args\": [{\"const\": {\"num\": 1, \"den\": 1}}, {\"input\": 0}]}]},
    \"inputs\": [{\"name\": \"x\", \"lo\": {\"num\": 0, \"den\": 1},
    \"hi\": {\"num\": 1, \"den\": 1}}], \"high\": {\"num\": 2501, \"den\": 10000},
    \"split\": 8}").isOk
-- x − x on [0, 1]: the plain range is [−1, 1], the mean-value range is exactly 0.
#guard (Formula.mvEnclose #[⟨0, 1⟩] (.sub (.var 0) (.var 0))).map (fun I => (I.lo, I.hi)) =
  some (0, 0)

-- x / (x + 1) on [0, 1]: its slope 1 / (x + 1)² is above 0, but the plain slope range has 0 in
-- it (x appears twice). Cutting the box into pieces shows the sign.
#guard (Formula.slope #[⟨0, 1⟩] 0 (.div (.var 0) (.add (.var 0) (.const 1)))).map
  (fun S => decide (0 < S.lo)) = some false
#guard Formula.monoSplit (.div (.var 0) (.add (.var 0) (.const 1))) 0 true 6 #[⟨0, 1⟩]

-- A formula with a slope range above 0 strictly grows: here 2 t + 1 on [0, 1].
example (x0 : ℕ → ℝ) : StrictMonoOn
    (fun t => Formula.eval (Function.update x0 0 t) (.add (.mul (.const 2) (.var 0)) (.const 1)))
    (Set.Icc 0 1) := by
  refine Formula.strictMonoOn_of_slope (box := #[⟨0, 1⟩]) (S := ⟨2, 2⟩) ?_ ?_ (by norm_num)
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.slope, Formula.enclose, Interval.add, Interval.mul, Interval.const]

-- With no Lipschitz bound, the Grönwall bound is the start error plus the defect times the time.
example : Englib.ODECheck.gbUp (1 / 10) 0 (1 / 100) 2 = 3 / 25 := by
  norm_num [Englib.ODECheck.gbUp]

-- The Grönwall bound is at most its exact upper bound.
example : gronwallBound ((1 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ≤
    Englib.ODECheck.gbUp 1 (1 / 2) (1 / 10) 1 :=
  Englib.ODECheck.gronwallBound_le_gbUp (by norm_num) (by norm_num)

-- Rounding up never lowers a bound.
example : (1 / 3 : ℚ) ≤ Englib.Cert.roundUp (1 / 3) := Englib.Cert.le_roundUp _

-- x' = 1 from x = 0 over one second, below 2: the path (0, 1) is exact.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 2, \"den\": 1}]}").isOk
-- The same path, claimed to stay below 1/2: refused.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 1, \"den\": 2}]}").isOk

-- With a rate below 0 the bound shrinks: from 1, at rate -1 with no defect, after time 1 it is
-- below 1/2 (e^(-1) ≈ 0.37).
#guard decide (Englib.ODECheck.gbUp 1 (-1) 0 1 < 1 / 2)

-- x' = -x from 1 over one second, path (1, 2/5): every solution stays above 0 (true value 0.37).
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"neg\", \"args\": [{\"input\": 0}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 4},
    {\"num\": 1, \"den\": 2}, {\"num\": 3, \"den\": 4}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 1, \"den\": 1}], [{\"num\": 7788, \"den\": 10000}],
    [{\"num\": 6065, \"den\": 10000}], [{\"num\": 4724, \"den\": 10000}],
    [{\"num\": 3679, \"den\": 10000}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 2},
    \"low\": [{\"num\": 0, \"den\": 1}]}").isOk

-- Substituting into a formula: x² with x replaced by 2y is 4y² (at y = 3: 36).
example : Formula.eval (fun _ => 3) ((Formula.pow (.var 0) 2).subst fun _ => .mul (.const 2) (.var 0))
    = 36 := by
  rw [Formula.eval_subst]; norm_num [Formula.eval]

-- The checker refuses coordinates whose product is not the identity.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \"Q\": [[{\"num\": 1, \"den\": 1}]]}}").isOk
-- With P = 2 and Q = 1/2 the same path passes.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \"Q\": [[{\"num\": 1, \"den\": 2}]]}}").isOk

-- x' = 2t from 0 over one second (true x = t², up to 1), claimed below 1.01. Joined by a line,
-- the path misses the equation by up to 1: refused.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk
-- With the middle state 1/4 the path is the parabola t², exact: accepted.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"midStates\": [[{\"num\": 1, \"den\": 4}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk
