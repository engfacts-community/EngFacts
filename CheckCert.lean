import EngFacts.Cert.Schema

/-!
# `engfacts-check`: command-line certificate checker

Run through the wrapper (no native build of Mathlib required):

```
scripts/engfacts-check [--json] CERT.json [CERT.json ...]
```

Exit status: `0` all certificates verified, `1` at least one rejected,
`2` usage or I/O error.

With `--json`, one JSON object per certificate is printed per line:
`{"file": ..., "ok": true, "nodes": n, "dim": d, "elements": m}` or
`{"file": ..., "ok": false, "error": "..."}`.

The guarantee: on `ok`, the verified `Cert.verify` function built a
`VerifiedTruss` value, which contains a proof term of `Valid` for the parsed
data. This statement is about the *mathematical model* in the certificate;
see `DISCLAIMER.md` for what it does not mean.
-/

open Lean EngFacts.Cert

def usage : String :=
  "usage: engfacts-check [--json] CERT.json [CERT.json ...]\n\n" ++
  "Checks EngFacts truss equilibrium certificates (exact rationals).\n" ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(nodal equilibrium, admissible reactions, well-formed mesh and supports).\n" ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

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
    match verifyJson contents with
    | .ok V =>
      if json then
        IO.println (Json.compress <| Json.mkObj [("file", path), ("ok", true),
          ("nodes", V.n), ("dim", V.d), ("elements", V.mesh.numElements)])
      else
        IO.println s!"OK   {path}  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
    | .error e =>
      failed := true
      if json then
        IO.println (Json.compress <| Json.mkObj [("file", path), ("ok", false), ("error", e)])
      else
        IO.println s!"FAIL {path}: {e}"
  return if failed then 1 else 0
