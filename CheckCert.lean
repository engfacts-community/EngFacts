/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Check

/-!
# The command-line checker

`scripts/englib-check` runs this file. All the work is in `Englib.Cert.Check`, which `lake build`
compiles once, so each run only loads it (a few seconds) instead of compiling it again.
-/

/-- Check the certificate files named on the command line (see `Englib.Cert.Check.usage`). -/
def main (args : List String) : IO UInt32 := Englib.Cert.Check.run args
