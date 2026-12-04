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
# Photodiodes

Each photon of wavelength `λ` carries `h c / λ`; a share `η` of the photons gives one electron.

## Main definitions

* `Photodiode.responsivity`: `η e λ / (h c)` (A/W).
* `Photodiode.current`: responsivity times optical power.

## Main statements

* `Photodiode.responsivity_mono`: **same efficiency, longer wavelength, more current per watt**.
* `Photodiode.current_double`: twice the light, twice the current.

## Implementation notes

Below the cut-off wavelength of the material; dark current is not included.

## Tags

photodiode, responsivity, quantum efficiency
-/

namespace Englib

namespace Photodiode

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Responsivity (A/W): quantum efficiency `η`, elementary charge `e` (C), wavelength `w` (m),
Planck constant `h` (J s), speed of light `c` (m/s). -/
def responsivity (η e w h c : K) : K := η * e * w / (h * c)

/-- Current (A) for a responsivity `R` and an optical power `P` (W). -/
def current (R P : K) : K := R * P

/-- **Longer wavelength, more current per watt.** -/
theorem responsivity_mono {η e w w' h c : K} (hηe : 0 ≤ η * e) (hhc : 0 < h * c) (hw : w ≤ w') :
    responsivity η e w h c ≤ responsivity η e w' h c :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hηe) hhc.le

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the light, twice the current. -/
theorem current_double (R P : K) : current R (2 * P) = 2 * current R P := by
  unfold current
  ring

end Photodiode

end Englib
