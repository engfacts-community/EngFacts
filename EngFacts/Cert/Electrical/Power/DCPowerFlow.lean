/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Electrical.Power.DCPowerFlow

/-!
# DC power flow certificates (JSON)

A `dc-power-flow` certificate describes a transmission grid in the DC
approximation and a claimed solution:

```json
{ "kind": "dc-power-flow",
  "lines": [{"u": 0, "v": 1, "susceptance": {...}, "limit": {...}}, ...],
  "slack": 0, "injections": [...], "angles": [...] }
```

The number of buses `n` is the length of `angles`; `injections` has `n`
entries (the slack entry is ignored). The checker verifies the power flow
equations exactly (`DCGrid.State.Valid`) and that every line is within its
thermal limit (`DCGrid.State.WithinLimits`).

**N−1.** Optional fields `contingencies` (one entry
`{"line": k, "angles": [...]}` for **every** line, each line exactly once)
and `emergencyLimits` (one per line; default: the normal limits) claim N−1
security: for every single line outage, the given angles are a valid
post-contingency power flow with every remaining line within its emergency
limit (`DCGrid.N1Secure`).

## Main definitions

* `Cert.LineLit`, `Cert.DCPowerFlowLit`: the raw schema.
* `Cert.VerifiedDCPowerFlow`: the parsed grid and state with **proofs** of
  validity and of the line limits.
* `Cert.verifyDCPowerFlowJson`.

## Main statements

* `Cert.VerifiedDCPowerFlow.slack_balance`, `.within_limits`.
* `Cert.VerifiedDCPowerFlow.n1Secure`: when the N−1 part was checked, the
  grid is N−1 secure.
* `Cert.VerifiedDCPowerFlow.genSecure`: when the generator part was checked,
  the grid survives every single generator outage.

## Tags

certificate, power flow, DC approximation, line limits, JSON
-/

open Lean

namespace EngFacts.Cert

/-- A line: endpoints, susceptance and thermal limit. -/
structure LineLit where
  /-- From bus. -/
  u : Nat
  /-- To bus. -/
  v : Nat
  /-- Susceptance `b > 0` (p.u.). -/
  susceptance : RatLit
  /-- Thermal limit (p.u.). -/
  limit : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A post-contingency state: the line out of service and the new angles. -/
structure ContingencyLit where
  /-- Index of the line out of service. -/
  line : Nat
  /-- Bus angles after the outage. -/
  angles : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A generator (raw). -/
structure GeneratorLit where
  /-- Bus. -/
  bus : Nat
  /-- Base-case output (p.u.). -/
  output : RatLit
  /-- Participation factor in redispatch (`≥ 0`). -/
  participation : RatLit
  /-- Maximum output (p.u.). -/
  capacity : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A post-contingency state after a generator outage (raw). -/
structure GenContingencyLit where
  /-- Index of the generator that trips. -/
  generator : Nat
  /-- Bus angles after the outage and redispatch. -/
  angles : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) DC power flow certificate. -/
structure DCPowerFlowLit where
  /-- Must be `"dc-power-flow"`. -/
  kind : String
  /-- Lines. -/
  lines : Array LineLit
  /-- Slack bus. -/
  slack : Nat
  /-- Injection at each bus (generation minus load); slack entry ignored. -/
  injections : Array RatLit
  /-- Claimed voltage angle at each bus. -/
  angles : Array RatLit
  /-- Emergency (post-contingency) limit of each line; default: `limit`. -/
  emergencyLimits : Option (Array RatLit) := none
  /-- Post-contingency states, one per line (N−1). -/
  contingencies : Option (Array ContingencyLit) := none
  /-- Generators (for generator outages). -/
  generators : Option (Array GeneratorLit) := none
  /-- Post-contingency states, one per generator. -/
  generatorContingencies : Option (Array GenContingencyLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified DC power flow: solution and line limits. -/
structure VerifiedDCPowerFlow where
  /-- Number of buses. -/
  n : ℕ
  /-- The grid. -/
  grid : DCGrid n ℚ
  /-- The state. -/
  state : grid.State
  /-- **Proof** that the state solves the power flow equations. -/
  valid : state.Valid
  /-- **Proof** that every line is within its limit. -/
  secure : state.WithinLimits
  /-- Emergency limits used for the N−1 check. -/
  emergency : Fin grid.graph.numEdges → ℚ
  /-- Whether N−1 security was checked. -/
  n1 : Bool
  /-- **Proof** of N−1 security when `n1 = true`. -/
  n1_spec : n1 = true → ∃ post, grid.N1Secure state post emergency
  /-- Number of generators. -/
  numGens : ℕ
  /-- The generators. -/
  gens : Fin numGens → DCGrid.Generator n ℚ
  /-- Whether generator outages were checked. -/
  genN1 : Bool
  /-- **Proof** of generator N−1 security when `genN1 = true`. -/
  gen_spec : genN1 = true →
    (∀ k, DCGrid.shareDen gens k ≠ 0) ∧ ∃ post, grid.GenSecure gens post emergency

/-- The slack bus balances the other injections. -/
theorem VerifiedDCPowerFlow.slack_balance (V : VerifiedDCPowerFlow) :
    V.state.slackInjection = -∑ i ∈ Finset.univ.erase V.grid.slack, V.grid.injection i :=
  V.valid.slack_balance

/-- Every line flow is within its thermal limit. -/
theorem VerifiedDCPowerFlow.within_limits (V : VerifiedDCPowerFlow) (j) :
    |V.state.flow j| ≤ V.grid.limit j :=
  V.secure j

/-- A verified N−1 certificate: after any single line outage there is a valid
post-contingency state with every remaining line within its emergency limit. -/
theorem VerifiedDCPowerFlow.n1Secure (V : VerifiedDCPowerFlow) (h : V.n1 = true) :
    ∃ post, V.grid.N1Secure V.state post V.emergency :=
  V.n1_spec h

/-- A verified generator-outage certificate: after any generator outage,
with redispatch, there is a valid power flow with every line within its
emergency limit and every remaining generator within capacity; the lost
output is exactly replaced. -/
theorem VerifiedDCPowerFlow.genSecure (V : VerifiedDCPowerFlow) (h : V.genN1 = true) :
    ∃ post, V.grid.GenSecure V.gens post V.emergency :=
  (V.gen_spec h).2

/-- Redispatch after any generator outage preserves the total injection. -/
theorem VerifiedDCPowerFlow.sum_redispatch (V : VerifiedDCPowerFlow) (h : V.genN1 = true)
    (k : Fin V.numGens) :
    ∑ i, DCGrid.redispatch V.gens V.grid k i = ∑ i, V.grid.injection i :=
  DCGrid.sum_redispatch V.gens V.grid k ((V.gen_spec h).1 k)

section Parse

/-- Result of the optional line-outage (N−1) check. -/
structure LineN1Result {n : ℕ} (grid : DCGrid n ℚ) (state : grid.State)
    (emergency : Fin grid.graph.numEdges → ℚ) where
  /-- Whether the check was requested and passed. -/
  n1 : Bool
  /-- Its proof. -/
  spec : n1 = true → ∃ post, grid.N1Secure state post emergency

/-- Result of the optional generator-outage check. -/
structure GenN1Result {n : ℕ} (grid : DCGrid n ℚ) (emergency : Fin grid.graph.numEdges → ℚ) where
  /-- Number of generators. -/
  numGens : ℕ
  /-- The generators. -/
  gens : Fin numGens → DCGrid.Generator n ℚ
  /-- Whether the check was requested and passed. -/
  genN1 : Bool
  /-- Its proof. -/
  spec : genN1 = true →
    (∀ k, DCGrid.shareDen gens k ≠ 0) ∧ ∃ post, grid.GenSecure gens post emergency

/-- Check the line outages (one post-contingency state per line). -/
private def checkLineN1 {n : ℕ} (grid : DCGrid n ℚ) (state : grid.State)
    (emergency : Fin grid.graph.numEdges → ℚ) :
    Option (Array ContingencyLit) → Except String (LineN1Result grid state emergency)
  | none => pure ⟨false, fun h => by simp at h⟩
  | some cs => do
    let m := grid.graph.numEdges
    unless cs.size = m do
      throw s!"contingencies: expected one per line ({m}), got {cs.size}"
    let mut post : Array (Option (Array RatLit)) := Array.replicate m none
    for (ct, t) in cs.toList.zip (List.range cs.size) do
      unless ct.line < m do
        throw s!"contingencies[{t}]: line {ct.line} out of range (m = {m})"
      if (post.getD ct.line none).isSome then
        throw s!"contingencies[{t}]: line {ct.line} listed twice"
      checkVector s!"contingencies[{t}].angles" ct.angles n
      post := post.set! ct.line (some ct.angles)
    let postState : Fin m → grid.State := fun k =>
      ⟨fun i => vecEntry ((post.getD k none).getD #[]) i⟩
    if let some k := (List.finRange m).find? fun k => ¬ (postState k).ValidWithout k then
      throw s!"contingency of line {k}: the angles are not a valid \
        post-contingency power flow"
    if let some k := (List.finRange m).find? fun k =>
        ¬ (postState k).WithinLimitsWithout k emergency then
      let j := (List.finRange m).find? fun j =>
        j ≠ k ∧ ¬ |(postState k).flow j| ≤ emergency j
      throw s!"contingency of line {k}: line {j.map (·.val) |>.getD 0} \
        exceeds its emergency limit"
    if h1 : grid.N1Secure state postState emergency then
      pure ⟨true, fun _ => ⟨postState, h1⟩⟩
    else throw "certificate invalid (N-1)"

/-- Check the generator outages (one post-contingency state per generator). -/
private def checkGenN1 {n : ℕ} (grid : DCGrid n ℚ) (emergency : Fin grid.graph.numEdges → ℚ)
    (c : DCPowerFlowLit) : Except String (GenN1Result grid emergency) := do
  let slack := grid.slack
  let gl := c.generators.getD #[]
  let ng := gl.size
  for (gn, t) in gl.toList.zip (List.range ng) do
    unless gn.bus < n do throw s!"generators[{t}]: bus {gn.bus} out of range (n = {n})"
    for (r, nm) in [(gn.output, "output"), (gn.participation, "participation"),
        (gn.capacity, "capacity")] do
      if r.den = 0 then throw s!"generators[{t}].{nm}: zero denominator"
    unless decide (0 ≤ gn.participation.toRat) do
      throw s!"generators[{t}].participation must be ≥ 0"
  let busArr ← (gl.toList.zip (List.range ng)).mapM fun (gn, t) =>
    match (List.finRange n).find? (·.val = gn.bus) with
    | some i => pure i
    | none => throw s!"generators[{t}]: bus {gn.bus} out of range (n = {n})"
  let busArr := busArr.toArray
  let gens : Fin ng → DCGrid.Generator n ℚ := fun j =>
    let gn := gl.getD j default
    ⟨busArr.getD j slack, gn.output.toRat, gn.participation.toRat, gn.capacity.toRat⟩
  match c.generatorContingencies with
  | none =>
    pure ⟨ng, gens, false, fun h => by simp at h⟩
  | some gcs =>
    unless gcs.size = ng do
      throw s!"generatorContingencies: expected one per generator ({ng}), got {gcs.size}"
    let mut gpost : Array (Option (Array RatLit)) := Array.replicate ng none
    for (ct, t) in gcs.toList.zip (List.range gcs.size) do
      unless ct.generator < ng do
        throw s!"generatorContingencies[{t}]: generator {ct.generator} out of range"
      if (gpost.getD ct.generator none).isSome then
        throw s!"generatorContingencies[{t}]: generator {ct.generator} listed twice"
      checkVector s!"generatorContingencies[{t}].angles" ct.angles n
      gpost := gpost.set! ct.generator (some ct.angles)
    let gpostState : Fin ng → grid.State := fun k =>
      ⟨fun i => vecEntry ((gpost.getD k none).getD #[]) i⟩
    if let some k := (List.finRange ng).find? fun k => DCGrid.shareDen gens k = 0 then
      throw s!"generator {k}: the other generators have zero total participation"
    if let some k := (List.finRange ng).find? fun k =>
        ¬ (gpostState k).ValidFor (DCGrid.redispatch gens grid k) then
      throw s!"outage of generator {k}: the angles are not a valid power flow \
        for the redispatched injections"
    if let some k := (List.finRange ng).find? fun k =>
        ¬ ∀ j, |(gpostState k).flow j| ≤ emergency j then
      throw s!"outage of generator {k}: a line exceeds its emergency limit"
    if let some k := (List.finRange ng).find? fun k =>
        ¬ ∀ j, j ≠ k → DCGrid.postOutput gens k j ≤ (gens j).capacity then
      throw s!"outage of generator {k}: a remaining generator exceeds its capacity"
    if hd : ∀ k, DCGrid.shareDen gens k ≠ 0 then
      if hg : grid.GenSecure gens gpostState emergency then
        pure ⟨ng, gens, true, fun _ => ⟨hd, gpostState, hg⟩⟩
      else throw "certificate invalid (generator outages)"
    else throw "certificate invalid (participation)"

/-- Validate a raw DC power flow certificate. -/
def verifyDCPowerFlow (c : DCPowerFlowLit) : Except String VerifiedDCPowerFlow := do
  unless c.kind = "dc-power-flow" do
    throw s!"kind: expected \"dc-power-flow\", got \"{c.kind}\""
  let n := c.angles.size
  checkVector "angles" c.angles n
  checkVector "injections" c.injections n
  let some slack := (List.finRange n).find? (·.val = c.slack)
    | throw s!"slack: bus {c.slack} out of range (n = {n})"
  let edges ← (c.lines.toList.zip (List.range c.lines.size)).mapM fun (l, j) => do
    if l.susceptance.den = 0 then throw s!"lines[{j}].susceptance: zero denominator"
    if l.limit.den = 0 then throw s!"lines[{j}].limit: zero denominator"
    unless decide (0 < l.susceptance.toRat) do throw s!"lines[{j}].susceptance must be > 0"
    if hu : l.u < n then
      if hv : l.v < n then
        match Edge.mk? ⟨l.u, hu⟩ ⟨l.v, hv⟩ with
        | some e => pure e
        | none => throw s!"lines[{j}]: endpoints coincide ({l.u})"
      else throw s!"lines[{j}]: bus {l.v} out of range (n = {n})"
    else throw s!"lines[{j}]: bus {l.u} out of range (n = {n})"
  let graph : FinGraph n := ⟨edges⟩
  let b : Fin graph.numEdges → ℚ := fun j => (c.lines.getD j default).susceptance.toRat
  if hpos : ∀ j, 0 < b j then
    let grid : DCGrid n ℚ :=
      { graph, susceptance := b, susceptance_pos := hpos,
        limit := fun j => (c.lines.getD j default).limit.toRat,
        slack, injection := fun i => vecEntry c.injections i }
    let state : grid.State := ⟨fun i => vecEntry c.angles i⟩
    -- specific diagnostics first
    unless decide (state.angle slack = 0) do throw s!"angles[{slack}]: the slack angle must be 0"
    if let some i := (List.finRange n).find? fun i =>
        i ≠ slack ∧ grid.graph.netOutflow state.flow i ≠ grid.injection i then
      throw s!"Kirchhoff's current law fails at bus {i}: \
        outflow {grid.graph.netOutflow state.flow i}, injection {grid.injection i}"
    if let some j := (List.finRange graph.numEdges).find? fun j =>
        ¬ |state.flow j| ≤ grid.limit j then
      throw s!"lines[{j}]: flow {state.flow j} exceeds the limit {grid.limit j}"
    let m := graph.numEdges
    let emArr ← match c.emergencyLimits with
      | none => pure ((List.finRange m).toArray.map fun j => grid.limit j)
      | some e => do
        checkVector "emergencyLimits" e m
        pure (e.map RatLit.toRat)
    let emergency : Fin m → ℚ := fun j => emArr.getD j 0
    if hv : state.Valid then
      if hs : state.WithinLimits then
        let r ← checkLineN1 grid state emergency c.contingencies
        let g ← checkGenN1 grid emergency c
        pure ⟨n, grid, state, hv, hs, emergency, r.n1, r.spec, g.numGens, g.gens, g.genN1, g.spec⟩
      else throw "certificate invalid (limits)"
    else throw "certificate invalid"
  else throw "internal error: susceptance (please report)"

/-- Parse a JSON string and `verifyDCPowerFlow` it. -/
def verifyDCPowerFlowJson (s : String) : Except String VerifiedDCPowerFlow := do
  let j ← Json.parse s
  let c ← fromJson? (α := DCPowerFlowLit) j
  verifyDCPowerFlow c

end Parse

end EngFacts.Cert
