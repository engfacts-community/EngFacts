/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean.Data.Json
import Mathlib.Data.Rat.Init

/-!
# Certificates: shared JSON helpers

Certificates are plain JSON emitted by external, untrusted programs. This
file holds what every certificate kind shares:

* `RatLit`: an exact rational `{"num": n, "den": d}` (floating-point numbers
  are never accepted);
* shape checks with precise diagnostics (`checkMatrix`, `checkVector`) and
  entry access (`entry`, `vecEntry`);
* `invertQ?`, an untrusted Gauss–Jordan inverse: checkers use it to compute
  small inverses themselves and then **check** them, so its correctness is
  never relied upon;
* `certKind`, which reads the `kind` field used to dispatch to a checker.

The checkers live in `Englib/Cert/`, in a folder tree that mirrors the
modules they check (e.g. `Englib.Cert.Civil.Truss.Stability` checks
`Englib.Civil.Truss`).

## Tags

certificate, JSON, exact rational
-/

open Lean

namespace Englib.Cert

/-- An exact rational `num / den` (`den` must be nonzero). -/
structure RatLit where
  /-- Numerator. -/
  num : Int
  /-- Denominator (nonzero). -/
  den : Nat
  deriving FromJson, ToJson, Repr, Inhabited, DecidableEq

/-- Interpret a literal as a rational (`den = 0` is rejected by `verify`). -/
def RatLit.toRat (r : RatLit) : ℚ := mkRat r.num r.den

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

/-- Check that `a` has `len` entries with nonzero denominators. -/
def checkVector (name : String) (a : Array RatLit) (len : Nat) : Except String Unit := do
  unless a.size = len do throw s!"{name}: expected {len} entries, got {a.size}"
  if a.any (·.den == 0) then throw s!"{name}: zero denominator"

/-- A rational written with `d` decimals, rounded down (for messages only). -/
def showDec (q : ℚ) (d : ℕ) : String :=
  let s : ℕ := 10 ^ d
  let n := (q * (s : ℚ)).floor
  let sign := if n < 0 then "-" else ""
  let a := n.natAbs
  let frac := toString (a % s)
  let pad := String.ofList (List.replicate (d - frac.length) '0')
  if d = 0 then s!"{sign}{a}" else s!"{sign}{a / s}.{pad}{frac}"

/-- A rational written with `d` decimals, rounded up (for smallest values asked in messages, so
that the value shown is always enough). -/
def showDecUp (q : ℚ) (d : ℕ) : String := showDec (-showDecNeg q d) d
where
  /-- `-q` rounded down to `d` decimals, so that its negation is `q` rounded up. -/
  showDecNeg (q : ℚ) (d : ℕ) : ℚ := ((-q) * (10 ^ d : ℕ)).floor / (10 ^ d : ℕ)

/-- Fetch an entry of a vector-shaped array (length is validated separately). -/
def vecEntry (a : Array RatLit) (i : Nat) : ℚ := (a.getD i default).toRat

/-- A named parameter. -/
structure ParameterLit where
  /-- Name. -/
  name : String
  /-- Value. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- Named parameters, each name once. -/
def parseParameters (name : String) (a : Array ParameterLit) :
    Except String (List (String × ℚ)) := do
  let names := a.toList.map (·.name)
  unless names.eraseDups.length = names.length do throw s!"{name}: a parameter is given twice"
  if a.any (·.value.den == 0) then throw s!"{name}: zero denominator"
  pure (a.toList.map fun p => (p.name, p.value.toRat))

/-- The parameters of each test. -/
def parseTests (a : Array (Array ParameterLit)) : Except String (List (List (String × ℚ))) :=
  (a.toList.zip (List.range a.size)).mapM fun (t, i) => parseParameters s!"tests[{i}]" t

/-- Conditions of use: those computed from the data, and the ones the file adds. The file
may not replace a computed one. -/
def parseConditions (computed : List (String × ℚ)) (a : Array ParameterLit) :
    Except String (List (String × ℚ)) := do
  let extra ← parseParameters "conditions" a
  for x in extra do
    if computed.any (·.1 == x.1) then
      throw s!"conditions: {x.1} is computed from the data and may not be given"
  pure (computed ++ extra)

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

/-- The `kind` field of a certificate (`"truss-equilibrium"` when absent). -/
def certKind (s : String) : Except String String := do
  let j ← Json.parse s
  match j.getObjValAs? String "kind" with
  | .ok k => pure k
  | .error _ => pure "truss-equilibrium"

end Englib.Cert
