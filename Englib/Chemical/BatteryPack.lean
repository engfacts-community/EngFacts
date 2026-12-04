/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Battery packs

`s` cells in series make a string; `p` strings in parallel make the pack.

## Main definitions

* `BatteryPack.voltage`, `BatteryPack.capacity`, `BatteryPack.energy`.
* `BatteryPack.runtime`: hours at a constant current.

## Main statements

* `BatteryPack.energy_eq`: **the energy depends only on the number of cells**, not on how they are
  wired.
* `BatteryPack.runtime_mul`: the runtime times the current gives back the capacity.

## Implementation notes

Identical cells; the voltage is taken constant during the discharge (nominal voltage).

## Tags

battery, series, parallel, capacity, energy
-/

namespace Englib

namespace BatteryPack

variable {K : Type} [Field K]

/-- Pack voltage (V): `s` cells of voltage `v` in series. -/
def voltage (s : ℕ) (v : K) : K := s * v

/-- Pack capacity (Ah): `p` strings of cells of capacity `c` in parallel. -/
def capacity (p : ℕ) (c : K) : K := p * c

/-- Pack energy (Wh). -/
def energy (s p : ℕ) (v c : K) : K := voltage s v * capacity p c

/-- Hours of use at a current `I` (A). -/
def runtime (p : ℕ) (c I : K) : K := capacity p c / I

/-- **The energy depends only on the number of cells.** -/
theorem energy_eq (s p : ℕ) (v c : K) : energy s p v c = ((s * p : ℕ) : K) * (v * c) := by
  unfold energy voltage capacity
  push_cast
  ring

/-- The runtime times the current gives back the capacity. -/
theorem runtime_mul (p : ℕ) (c : K) {I : K} (hI : I ≠ 0) : runtime p c I * I = capacity p c := by
  unfold runtime
  field_simp

end BatteryPack

end Englib
