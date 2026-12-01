/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Lean

/-!
# Axiom audit for EngFacts

Loads the compiled `EngFacts` library and computes, for **every** declaration
in an `EngFacts.*` module, the axioms it depends on. Anything outside Lean's
three standard axioms fails the audit: in particular `sorryAx` (a `sorry`
anywhere) and `Lean.ofReduceBool` (a `native_decide` anywhere).

Usage (after `lake build`):

    lake env lean --run scripts/CheckAxioms.lean

Exit status: `0` all declarations use only the standard axioms, `1` otherwise.
-/

open Lean

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `EngFacts }] {}
  let modNames := env.header.moduleNames
  let ours : Array Name := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if (`EngFacts).isPrefixOf (modNames[idx.toNat]!) then acc.push n else acc
    | none => acc
  let check : CoreM (Array (Name × Array Name)) := do
    let mut bad : Array (Name × Array Name) := #[]
    for n in ours do
      let axs ← collectAxioms n
      let extra := axs.filter (fun a => !allowed.contains a)
      if !extra.isEmpty then bad := bad.push (n, extra)
    return bad
  let (bad, _) ← check.toIO { fileName := "<axiom audit>", fileMap := default } { env }
  if bad.isEmpty then
    IO.println <| s!"axiom audit: OK ({ours.size} declarations in EngFacts.*; " ++
      "only propext, Quot.sound, Classical.choice)"
    return 0
  else
    for (n, axs) in bad do
      IO.eprintln s!"axiom audit: {n} uses {axs.toList}"
    IO.eprintln s!"axiom audit: FAILED ({bad.size} of {ours.size} declarations)"
    return 1
