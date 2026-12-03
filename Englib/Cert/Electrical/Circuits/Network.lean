/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Circuits.Network
import Englib.Electrical.Circuits.Waveform

/-!
# Circuit certificates (JSON)

A `circuit` certificate claims that the currents and voltages of a linear circuit, in direct or
alternating current, stay within limits (peak values):

```json
{ "kind": "circuit", "ground": 0,
  "branches": [{"u": 0, "v": 1, "r": {}, "x": {}, "eRe": {}, "eIm": {}, "iRe": {}, "iIm": {},
                "limit": {}}],
  "nodes": [{"jRe": {}, "jIm": {}, "vRe": {}, "vIm": {}, "limit": {}}] }
```

## Main definitions

* `Cert.ElectricCircuitLit`, `Cert.VerifiedElectricCircuit`, `Cert.verifyElectricCircuitJson`.

## Main statements

* `Cert.VerifiedElectricCircuit.abs_current_le`: at every moment, every current is within its limit,
  in every real solution.
* `Cert.VerifiedElectricCircuit.voltage_le`: the same for voltages, measured from the ground node.

## Tags

certificate, circuit, alternating current, JSON
-/

open Lean

namespace Englib.Cert

/-- One branch (raw). -/
structure BranchLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Resistance, positive. -/
  r : RatLit
  /-- Reactance. -/
  x : RatLit
  /-- Voltage source, real part. -/
  eRe : RatLit
  /-- Voltage source, imaginary part. -/
  eIm : RatLit
  /-- Current, real part. -/
  iRe : RatLit
  /-- Current, imaginary part. -/
  iIm : RatLit
  /-- Limit of the current. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One node (raw). -/
structure CircuitNodeLit where
  /-- Current fed in, real part. -/
  jRe : RatLit
  /-- Current fed in, imaginary part. -/
  jIm : RatLit
  /-- Voltage, real part. -/
  vRe : RatLit
  /-- Voltage, imaginary part. -/
  vIm : RatLit
  /-- Limit of the voltage. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) circuit certificate. -/
structure ElectricCircuitLit where
  /-- Must be `"circuit"`. -/
  kind : String
  /-- Node with voltage zero. -/
  ground : Nat
  /-- Branches. -/
  branches : Array BranchLit
  /-- Nodes. -/
  nodes : Array CircuitNodeLit
  deriving FromJson, ToJson, Repr

/-- A verified circuit. -/
structure VerifiedElectricCircuit where
  /-- Number of nodes. -/
  n : ℕ
  /-- The circuit. -/
  circuit : Circuit n ℚ
  /-- The ground node. -/
  ground : Fin n
  /-- Voltages and currents. -/
  state : circuit.State
  /-- The limits. -/
  limits : circuit.Limits
  /-- **Proof** of the check. -/
  ok : circuit.Check ground state limits

/-- **Every current is within its limit at every moment**, at any frequency `ω` where the
reactances are the given ones. -/
theorem VerifiedElectricCircuit.abs_current_le (V : VerifiedElectricCircuit)
    {t : V.circuit.toReal.State}
    (ht : V.circuit.toReal.Solves t) (j : Fin V.circuit.graph.numEdges) (ω x : ℝ) :
    |Circuit.wave ω (t.iRe j) (t.iIm j) x| ≤ V.limits.current j :=
  V.ok.abs_current_le ht j ω x

/-- Every voltage is within its limit. -/
theorem VerifiedElectricCircuit.voltage_le (V : VerifiedElectricCircuit)
    {t : V.circuit.toReal.State}
    (ht : V.circuit.toReal.Solves t) (h1 : t.vRe V.ground = 0) (h2 : t.vIm V.ground = 0)
    (i : Fin V.n) : t.vRe i ^ 2 + t.vIm i ^ 2 ≤ (V.limits.voltage i : ℝ) ^ 2 :=
  V.ok.voltage_le ht h1 h2 i

/-- Validate a raw circuit certificate. -/
def verifyElectricCircuit (c : ElectricCircuitLit) : Except String VerifiedElectricCircuit := do
  unless c.kind = "circuit" do throw s!"kind: expected \"circuit\", got \"{c.kind}\""
  let n := c.nodes.size
  for x in c.nodes, i in [0:n] do
    checkVector s!"nodes[{i}]" #[x.jRe, x.jIm, x.vRe, x.vIm, x.limit] 5
  if c.branches.isEmpty then throw "branches: none given"
  let edges ← (c.branches.toList.zip (List.range c.branches.size)).mapM fun (b, j) => do
    checkVector s!"branches[{j}]" #[b.r, b.x, b.eRe, b.eIm, b.iRe, b.iIm, b.limit] 7
    if hu : b.u < n then
      if hv : b.v < n then
        match Edge.mk? ⟨b.u, hu⟩ ⟨b.v, hv⟩ with
        | some e => pure e
        | none => throw s!"branches[{j}]: endpoints coincide ({b.u})"
      else throw s!"branches[{j}]: node {b.v} out of range (n = {n})"
    else throw s!"branches[{j}]: node {b.u} out of range (n = {n})"
  let graph : FinGraph n := ⟨edges⟩
  let node (i : Fin n) : CircuitNodeLit := c.nodes.getD i.val default
  let branch (j : Fin graph.numEdges) : BranchLit := c.branches.getD j.val default
  let k : Circuit n ℚ :=
    { graph
      res := fun j => (branch j).r.toRat
      reac := fun j => (branch j).x.toRat
      srcRe := fun j => (branch j).eRe.toRat
      srcIm := fun j => (branch j).eIm.toRat
      injRe := fun i => (node i).jRe.toRat
      injIm := fun i => (node i).jIm.toRat }
  let st : k.State :=
    { vRe := fun i => (node i).vRe.toRat
      vIm := fun i => (node i).vIm.toRat
      iRe := fun j => (branch j).iRe.toRat
      iIm := fun j => (branch j).iIm.toRat }
  let lim : k.Limits := ⟨fun j => (branch j).limit.toRat, fun i => (node i).limit.toRat⟩
  if hg : c.ground < n then
    let g : Fin n := ⟨c.ground, hg⟩
    if h1 : ∀ j, 0 < k.res j then
      if h2 : k.Solves st then
        if h3 : k.graph.ConnectedFrom g then
          if h4 : st.vRe g = 0 ∧ st.vIm g = 0 then
            if h5 : ∀ j, 0 ≤ lim.current j ∧
                st.iRe j ^ 2 + st.iIm j ^ 2 ≤ lim.current j ^ 2 then
              if h6 : ∀ i, 0 ≤ lim.voltage i ∧
                  st.vRe i ^ 2 + st.vIm i ^ 2 ≤ lim.voltage i ^ 2 then
                pure ⟨n, k, g, st, lim, h2, h1, h3, h4, h5, h6⟩
              else throw "nodes: a voltage is above its limit"
            else throw "branches: a current is above its limit"
          else throw "ground: its voltage is not zero"
        else throw "branches: the circuit is not connected"
      else throw "the laws of Kirchhoff or Ohm fail"
    else throw "branches: every resistance must be positive"
  else throw s!"ground: node {c.ground} out of range (n = {n})"

/-- Parse a JSON string and `verifyElectricCircuit` it. -/
def verifyElectricCircuitJson (s : String) : Except String VerifiedElectricCircuit := do
  let j ← Json.parse s
  let c ← fromJson? (α := ElectricCircuitLit) j
  verifyElectricCircuit c

end Englib.Cert
