/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Communications.ErlangB

/-!
# Erlang certificates (JSON)

An `erlang` certificate claims that a number of lines keeps the share of blocked calls below a
target, for a given traffic.

```json
{ "kind": "erlang", "traffic": {}, "lines": 10, "target": {} }
```

Units: erlangs; the target is a share (for example 1/100).

## Main definitions

* `Cert.ErlangLit`, `Cert.VerifiedErlang`, `Cert.verifyErlangJson`.

## Main statements

* `Cert.VerifiedErlang.enough`: **with these lines, or any more, the blocking stays below the
  target** (Erlang B).

## Tags

certificate, JSON, Erlang B, call centre, telephone lines
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ErlangLit where
  /-- Must be `"erlang"`. -/
  kind : String
  /-- Offered traffic (erlangs). -/
  traffic : RatLit
  /-- Number of lines. -/
  lines : Nat
  /-- Largest share of blocked calls. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Erlang certificate. -/
structure VerifiedErlang where
  /-- Traffic. -/
  E : ℚ
  /-- Lines. -/
  n : ℕ
  /-- Target. -/
  b : ℚ
  /-- **Proof** of the check. -/
  ok : 0 ≤ E ∧ ErlangB.blocking E n ≤ b

/-- **With these lines, or any more, the blocking stays below the target.** -/
theorem VerifiedErlang.enough (V : VerifiedErlang) {m : ℕ} (h : V.n ≤ m) :
    ErlangB.blocking V.E m ≤ V.b :=
  (ErlangB.blocking_anti V.ok.1 h).trans V.ok.2

/-- Smallest number of lines up to `n + 200` that meets the target, if any (a hint only). -/
def erlangHint (E b : ℚ) (n : ℕ) : Option ℕ := Id.run do
  let mut B : ℚ := ErlangB.blocking E n
  for k in [0:200] do
    let m := n + k
    if B ≤ b then return some m
    B := E * B / ((m : ℚ) + 1 + E * B)
  return none

/-- Validate a raw `erlang` certificate. -/
def verifyErlang (c : ErlangLit) : Except String VerifiedErlang := do
  unless c.kind = "erlang" do throw s!"kind: expected \"erlang\", got \"{c.kind}\""
  checkVector "data" #[c.traffic, c.target] 2
  let E := c.traffic.toRat
  let b := c.target.toRat
  let n := c.lines
  if h : 0 ≤ E ∧ ErlangB.blocking E n ≤ b then pure ⟨E, n, b, h⟩
  else
    unless decide (0 ≤ E) do throw "traffic: must not be negative"
    let B := ErlangB.blocking E n
    let hint := match erlangHint E b n with
      | some m => s!"; {m} lines are enough"
      | none => ""
    throw s!"with {n} lines about {showDec (100 * B) 2} % of the calls are blocked, above the \
      target of {showDec (100 * b) 2} %{hint}"

/-- Parse a JSON string and `verifyErlang` it. -/
def verifyErlangJson (s : String) : Except String VerifiedErlang := do
  let j ← Json.parse s
  let c ← fromJson? (α := ErlangLit) j
  verifyErlang c

end Englib.Cert
