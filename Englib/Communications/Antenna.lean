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
# Antenna size and radiated power

## Main definitions

* `Antenna.dipole`: length of a half-wave dipole, `k c / (2 f)`, with a shortening factor `k`.
* `Antenna.eirp`: radiated power in dBm, `P + G - L`.
* `Antenna.farField`: start of the far field, `2 D² / λ`.

## Main statements

* `Antenna.dipole_double`: twice the frequency, half the length.
* `Antenna.eirp_le_iff`: **within a legal limit exactly when the transmitter power is at most
  `limit - G + L`**.

## Implementation notes

The legal limits are national data (Englib keeps the country as a parameter elsewhere).

## Tags

dipole, EIRP, far field, antennas
-/

namespace Englib

namespace Antenna

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Half-wave dipole length (m): shortening factor `k`, speed of light `c` (m/s), frequency `f`
(Hz). -/
def dipole (k c f : K) : K := k * c / (2 * f)

/-- Radiated power (dBm): transmitter `P` (dBm), antenna gain `G` (dBi), cable loss `L` (dB). -/
def eirp (P G L : K) : K := P + G - L

/-- Start of the far field (m): antenna size `D` (m), wavelength `w` (m). -/
def farField (D w : K) : K := 2 * D ^ 2 / w

/-- Twice the frequency, half the length. -/
theorem dipole_double (k c f : K) : dipole k c (2 * f) = dipole k c f / 2 := by
  unfold dipole
  ring

/-- **Within the limit exactly when the transmitter power is at most `limit - G + L`.** -/
theorem eirp_le_iff {P G L limit : K} : eirp P G L ≤ limit ↔ P ≤ limit - G + L := by
  unfold eirp
  constructor <;> intro h <;> linarith

end Antenna

end Englib
