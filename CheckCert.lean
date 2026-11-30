import EngFacts.Cert.Stability

/-!
# `engfacts-check`: command-line certificate checker

Run through the wrapper (no native build of Mathlib required):

```
scripts/engfacts-check [--json] CERT.json [CERT.json ...]
```

Two certificate kinds are recognised by the `kind` field:
`truss-equilibrium` (the default when `kind` is absent) and `truss-stability`
(see `EngFacts/Cert/Stability.lean`).

Exit status: `0` all certificates verified, `1` at least one rejected,
`2` usage or I/O error.

With `--json`, one JSON object per certificate is printed per line:
`{"file": ..., "ok": true, "kind": ..., "nodes": n, "dim": d, "elements": m}`
(stability certificates add `"verdict"`: `"stable"`, `"determinate"` or
`"mechanism"`), or
`{"file": ..., "ok": false, "error": "..."}`.

The guarantee: on `ok`, a `VerifiedTruss` / `VerifiedStability` value was
built, which contains a proof term of the claimed property for the parsed
data. This statement is about the *mathematical model* in the certificate;
see `DISCLAIMER.md` for what it does not mean.
-/

open Lean EngFacts.Cert

def usage : String :=
  "usage: engfacts-check [--json] CERT.json [CERT.json ...]\n\n" ++
  "Checks EngFacts truss certificates (exact rationals):\n" ++
  "  kind = truss-equilibrium (default): nodal equilibrium of a claimed solution\n" ++
  "  kind = truss-stability: right inverse of [A | E] (stable / determinate)\n" ++
  "                          or a mechanism mode (cannot carry every load)\n" ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(first-order, pin-jointed, exact coordinates). It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.eprintln usage
    return 2
  let json := args.contains "--json"
  let files := args.filter (· != "--json")
  if files.isEmpty then
    IO.eprintln usage
    return 2
  let mut failed := false
  for path in files do
    let contents ← try IO.FS.readFile path catch e => do
      IO.eprintln s!"engfacts-check: cannot read {path}: {e}"
      return 2
    let report (ok : Bool) (fields : List (String × Json)) (text : String) : IO Unit := do
      if json then
        IO.println (Json.compress <| Json.mkObj ([("file", toJson path), ("ok", toJson ok)] ++ fields))
      else
        IO.println s!"{if ok then "OK  " else "FAIL"} {path}{text}"
    let kind := (certKind contents).toOption.getD "truss-equilibrium"
    if kind == "truss-stability" then
      match verifyStabilityJson contents with
      | .ok (.stable V) =>
        let verdict := if V.determinate then "determinate" else "stable"
        report true [("kind", kind), ("verdict", verdict), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          s!"  ({verdict}: carries every load; nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
      | .ok (.mechanism V) =>
        report true [("kind", kind), ("verdict", "mechanism"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          s!"  (mechanism: some load cannot be carried; nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind != "truss-equilibrium" then
      failed := true
      report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
        s!": unknown certificate kind {kind}"
    else
      match verifyJson contents with
      | .ok V =>
        report true [("kind", "truss-equilibrium"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          s!"  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
      | .error e =>
        failed := true
        report false [("kind", "truss-equilibrium"), ("error", e)] s!": {e}"
  return if failed then 1 else 0
