/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Energy.Hydraulic.PipeNetwork

/-!
# Pipe network certificates (JSON)

A `pipe-network` certificate describes a water distribution network and a
claimed steady state:

```json
{ "kind": "pipe-network",
  "pipes": [{"u": 0, "v": 1, "resistance": {...}}, ...],
  "reservoirs": [{"node": 0, "head": {...}}, ...],
  "demands": [...], "flows": [...], "heads": [...], "tolerance": {...} }
```

The number of nodes `n` is the length of `heads`; `demands` has `n` entries
and `flows` one per pipe. The checker verifies continuity at every junction
exactly, the reservoir heads, and `|H u − H v − r Q |Q|| ≤ tolerance` on
every pipe.

## Main definitions

* `Cert.PipeNetworkLit`, `Cert.PipeLit`, `Cert.ReservoirLit`: the raw schema.
* `Cert.VerifiedPipeNetwork`: the parsed network and state, with a **proof**
  of `PipeNetwork.State.Valid`.
* `Cert.verifyPipeNetwork`, `Cert.verifyPipeNetworkJson`.

## Main statements

* `Cert.VerifiedPipeNetwork.total_supply`,
  `Cert.VerifiedPipeNetwork.power_balance`: the balance laws hold for every
  verified state.

## Tags

certificate, pipe network, hydraulics, JSON
-/

open Lean

namespace EngFacts.Cert

/-- A pipe: endpoints and resistance. -/
structure PipeLit where
  /-- Upstream end (flow orientation). -/
  u : Nat
  /-- Downstream end. -/
  v : Nat
  /-- Resistance `r > 0` (head loss `r Q |Q|`). -/
  resistance : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A reservoir: node and fixed head. -/
structure ReservoirLit where
  /-- Node index. -/
  node : Nat
  /-- Hydraulic head. -/
  head : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) pipe network certificate. -/
structure PipeNetworkLit where
  /-- Must be `"pipe-network"`. -/
  kind : String
  /-- Pipes. -/
  pipes : Array PipeLit
  /-- Reservoirs (at least one). -/
  reservoirs : Array ReservoirLit
  /-- Demand at each node. -/
  demands : Array RatLit
  /-- Claimed flow in each pipe. -/
  flows : Array RatLit
  /-- Claimed head at each node. -/
  heads : Array RatLit
  /-- Energy tolerance per pipe. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified pipe network state. -/
structure VerifiedPipeNetwork where
  /-- Number of nodes. -/
  n : ℕ
  /-- The network. -/
  net : PipeNetwork n ℚ
  /-- The state. -/
  state : net.State
  /-- The certified tolerance. -/
  tol : ℚ
  /-- **Proof** of validity. -/
  valid : state.Valid tol

/-- Every verified state satisfies the mass balance. -/
theorem VerifiedPipeNetwork.total_supply (V : VerifiedPipeNetwork) :
    ∑ i, V.state.supply i = ∑ i, V.net.demand i :=
  V.valid.total_supply

/-- Every verified state satisfies the power balance (Tellegen). -/
theorem VerifiedPipeNetwork.power_balance (V : VerifiedPipeNetwork) :
    ∑ j, V.state.flow j * V.state.drop j =
      ∑ i, V.state.head i * (V.state.supply i - V.net.demand i) :=
  V.valid.power_balance

section Parse

/-- Validate a raw pipe network certificate. -/
def verifyPipeNetwork (c : PipeNetworkLit) : Except String VerifiedPipeNetwork := do
  unless c.kind = "pipe-network" do
    throw s!"kind: expected \"pipe-network\", got \"{c.kind}\""
  let n := c.heads.size
  checkVector "heads" c.heads n
  checkVector "demands" c.demands n
  checkVector "flows" c.flows c.pipes.size
  if c.tolerance.den = 0 then throw "tolerance: zero denominator"
  if c.reservoirs.isEmpty then throw "reservoirs: at least one reservoir is needed"
  let edges ← (c.pipes.toList.zip (List.range c.pipes.size)).mapM fun (p, j) => do
    if p.resistance.den = 0 then throw s!"pipes[{j}].resistance: zero denominator"
    unless decide (0 < p.resistance.toRat) do throw s!"pipes[{j}].resistance must be > 0"
    if hu : p.u < n then
      if hv : p.v < n then
        match Edge.mk? ⟨p.u, hu⟩ ⟨p.v, hv⟩ with
        | some e => pure e
        | none => throw s!"pipes[{j}]: endpoints coincide ({p.u})"
      else throw s!"pipes[{j}]: node {p.v} out of range (n = {n})"
    else throw s!"pipes[{j}]: node {p.u} out of range (n = {n})"
  let mut resArr : Array (Option ℚ) := Array.replicate n none
  for (r, t) in c.reservoirs.toList.zip (List.range c.reservoirs.size) do
    unless r.node < n do throw s!"reservoirs[{t}]: node {r.node} out of range (n = {n})"
    if (resArr.getD r.node none).isSome then throw s!"reservoirs[{t}]: node {r.node} repeated"
    if r.head.den = 0 then throw s!"reservoirs[{t}].head: zero denominator"
    resArr := resArr.set! r.node (some r.head.toRat)
  let graph : FinGraph n := ⟨edges⟩
  let resist : Fin graph.numEdges → ℚ := fun j => (c.pipes.getD j default).resistance.toRat
  if hpos : ∀ j, 0 < resist j then
    let net : PipeNetwork n ℚ :=
      { graph, resistance := resist, resistance_pos := hpos,
        reservoir := fun i => (resArr.getD i none).isSome,
        reservoirHead := fun i => (resArr.getD i none).getD 0,
        demand := fun i => vecEntry c.demands i }
    let state : net.State := ⟨fun j => vecEntry c.flows j, fun i => vecEntry c.heads i⟩
    let tol := c.tolerance.toRat
    -- specific diagnostics first
    if let some i := (List.finRange n).find? fun i =>
        net.reservoir i = false ∧ net.graph.netOutflow state.flow i ≠ -net.demand i then
      throw s!"continuity fails at junction {i}: \
        outflow {net.graph.netOutflow state.flow i}, demand {net.demand i}"
    if let some i := (List.finRange n).find? fun i =>
        net.reservoir i = true ∧ state.head i ≠ net.reservoirHead i then
      throw s!"heads[{i}] differs from the head of reservoir {i}"
    if let some j := (List.finRange graph.numEdges).find? fun j =>
        ¬ |state.drop j - net.headLoss j (state.flow j)| ≤ tol then
      throw s!"pipes[{j}]: energy residual \
        {|state.drop j - net.headLoss j (state.flow j)|} exceeds the tolerance {tol}"
    if h : state.Valid tol then pure ⟨n, net, state, tol, h⟩
    else throw "certificate invalid"
  else throw "internal error: resistance (please report)"

/-- Parse a JSON string and `verifyPipeNetwork` it. -/
def verifyPipeNetworkJson (s : String) : Except String VerifiedPipeNetwork := do
  let j ← Json.parse s
  let c ← fromJson? (α := PipeNetworkLit) j
  verifyPipeNetwork c

end Parse

end EngFacts.Cert
