/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Power.ACGrid

/-!
# Alternating current grid certificates (JSON)

An `ac-grid` certificate claims that the voltages of a grid in alternating current give the powers
asked (within a tolerance), and that voltages and currents are within their limits.

```json
{ "kind": "ac-grid", "tolerance": {}, "low": {}, "high": {},
  "buses": [{"re": {},
  "im": {}, "active": {}, "reactive": {}, "free": true}],
  "lines": [{"u": 0, "v": 1, "r": {}, "x": {}, "limit": {}}] }
```

## Main definitions

* `Cert.ACGridLit`, `Cert.VerifiedACGrid`, `Cert.verifyACGridJson`.

## Main statements

* `Cert.VerifiedACGrid.sum_active`, `limits`: what is proved.

## Implementation notes

Balanced phases, steady state, lines without capacitance. Stability is not checked.

## Tags

certificate, JSON, power flow
-/

open Lean Finset

namespace Englib.Cert

/-- A bus (raw). -/
structure ACBusLit where
  /-- Voltage, real part. -/
  re : RatLit
  /-- Voltage, imaginary part. -/
  im : RatLit
  /-- Active power asked. -/
  active : RatLit
  /-- Reactive power asked. -/
  reactive : RatLit
  /-- Is the power free?. -/
  free : Bool
  deriving FromJson, ToJson, Repr, Inhabited

/-- A line (raw). -/
structure ACLineLit where
  /-- First bus. -/
  u : Nat
  /-- Second bus. -/
  v : Nat
  /-- Resistance. -/
  r : RatLit
  /-- Reactance. -/
  x : RatLit
  /-- Largest current. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure ACGridLit where
  /-- Must be `"ac-grid"`. -/
  kind : String
  /-- Buses. -/
  buses : Array ACBusLit
  /-- Lines. -/
  lines : Array ACLineLit
  /-- Largest error of a power. -/
  tolerance : RatLit
  /-- Lowest voltage. -/
  low : RatLit
  /-- Highest voltage. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified ac-grid certificate. -/
structure VerifiedACGrid where
  /-- Number of buses. -/
  n : ℕ
  /-- The data. -/
  data : ACGrid.Case n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **Powers add up to the losses.** -/
theorem VerifiedACGrid.sum_active (V : VerifiedACGrid) :
    ∑ i, V.data.grid.active V.data.state i =
      ∑ j, V.data.grid.res j * V.data.grid.curSq V.data.state j :=
  V.data.grid.sum_active _ fun j => (V.ok.1.2.2.2 j).2

/-- **Powers as asked, voltages and currents within their limits.** -/
theorem VerifiedACGrid.limits (V : VerifiedACGrid) :
    (∀ i, V.data.Matches i) ∧ (∀ i, V.data.VoltageOk i) ∧ ∀ j, V.data.CurrentOk j := V.ok.2

/-- Validate a raw `ac-grid` certificate. -/
def verifyACGrid (c : ACGridLit) : Except String VerifiedACGrid := do
  unless c.kind = "ac-grid" do throw s!"kind: expected \"ac-grid\", got \"{c.kind}\""
  let n := c.buses.size
  for x in c.buses, i in [0:n] do
    checkVector s!"buses[{i}]" #[x.re, x.im, x.active, x.reactive] 4
  checkVector "limits" #[c.tolerance, c.low, c.high] 3
  if c.lines.isEmpty then throw "lines: none given"
  let edges ← (c.lines.toList.zip (List.range c.lines.size)).mapM fun (b, j) => do
    checkVector s!"lines[{j}]" #[b.r, b.x, b.limit] 3
    if hu : b.u < n then
      if hv : b.v < n then
        match Edge.mk? ⟨b.u, hu⟩ ⟨b.v, hv⟩ with
        | some e => pure e
        | none => throw s!"lines[{j}]: both ends are bus {b.u}"
      else throw s!"lines[{j}]: there is no bus {b.v}"
    else throw s!"lines[{j}]: there is no bus {b.u}"
  let graph : FinGraph n := ⟨edges⟩
  let bus (i : Fin n) : ACBusLit := c.buses.getD i.val default
  let line (j : Fin graph.numEdges) : ACLineLit := c.lines.getD j.val default
  let p : ACGrid.Case n :=
    { grid := ⟨graph, fun j => (line j).r.toRat, fun j => (line j).x.toRat⟩
      state := ⟨fun i => (bus i).re.toRat, fun i => (bus i).im.toRat⟩
      active := fun i => (bus i).active.toRat
      reactive := fun i => (bus i).reactive.toRat
      free := fun i => (bus i).free
      tolerance := c.tolerance.toRat
      low := c.low.toRat
      high := c.high.toRat
      limit := fun j => (line j).limit.toRat }
  if h : p.Check then pure ⟨n, p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    if let some i := (List.finRange n).find? fun i => decide (¬ p.Matches i) then
      throw s!"bus {i}: the power is not the one asked"
    if let some i := (List.finRange n).find? fun i => decide (¬ p.VoltageOk i) then
      throw s!"bus {i}: the voltage is outside its limits"
    if let some j := (List.finRange p.grid.graph.numEdges).find? fun j =>
        decide (¬ p.CurrentOk j) then
      throw s!"line {j}: the current is above its limit"
    throw "refused"

/-- Parse a JSON string and `verifyACGrid` it. -/
def verifyACGridJson (s : String) : Except String VerifiedACGrid := do
  let j ← Json.parse s
  let c ← fromJson? (α := ACGridLit) j
  verifyACGrid c

end Englib.Cert
