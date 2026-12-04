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
# CO₂ from combustion

Burning a fuel of mass `m` with carbon fraction `c` turns all its carbon into CO₂. Each mole of
carbon (molar mass `M_C`) gives one mole of CO₂ (molar mass `M_CO₂`), so the CO₂ mass is
`m c M_CO₂ / M_C`.

## Main definitions

* `Combustion.co2`: CO₂ mass `m c M_CO₂ / M_C`.

## Main statements

* `Combustion.co2_add`: emissions of two loads of the same fuel add up.
* `Combustion.le_cap_iff`: **within the cap `E` exactly when `m ≤ E M_C / (c M_CO₂)`**.

## Implementation notes

Complete combustion. The molar masses are inputs (IUPAC standard atomic weights give about 12.011
for carbon and 44.009 for CO₂).

## Tags

emissions, carbon dioxide, combustion
-/

namespace Englib

namespace Combustion

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- CO₂ mass `m c M_CO₂ / M_C`: fuel mass `m`, carbon fraction `c`, molar masses as inputs. -/
def co2 (m c Mco2 Mc : K) : K := m * c * Mco2 / Mc

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Emissions of two loads of the same fuel add up. -/
theorem co2_add (m m' c Mco2 Mc : K) :
    co2 (m + m') c Mco2 Mc = co2 m c Mco2 Mc + co2 m' c Mco2 Mc := by
  unfold co2
  ring

/-- **Within the cap `E` exactly when `m ≤ E M_C / (c M_CO₂)`.** -/
theorem le_cap_iff {m c Mco2 Mc E : K} (hc : 0 < c) (hM : 0 < Mco2) (hMc : 0 < Mc) :
    co2 m c Mco2 Mc ≤ E ↔ m ≤ E * Mc / (c * Mco2) := by
  unfold co2
  rw [div_le_iff₀ hMc, le_div_iff₀ (mul_pos hc hM), mul_assoc]

end Combustion

end Englib
