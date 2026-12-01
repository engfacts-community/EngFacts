/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts
import Batteries.Tactic.Lint

/-!
# Environment linters

Runs the Batteries linters (missing docstrings, unused arguments, simp-normal
forms, ...) over every `EngFacts` declaration; any finding is an error:

    lake env lean scripts/Lint.lean
-/

#lint in EngFacts
