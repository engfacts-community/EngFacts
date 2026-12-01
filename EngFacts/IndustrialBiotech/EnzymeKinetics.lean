/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Saturation

/-!
# Enzyme kinetics: Michaelis–Menten and competitive inhibition

The initial rate of an enzyme-catalysed reaction at substrate concentration
`S` is `v = V_max S / (K_m + S)` (Michaelis–Menten). A competitive inhibitor
at concentration `I`, with inhibition constant `K_i`, raises the apparent
Michaelis constant to `K_m (1 + I / K_i)` and leaves `V_max` unchanged.

## Main definitions

* `Enzyme`: `V_max`, `K_m`; `Enzyme.rate`, `Enzyme.inhibitedRate`.

## Main statements

* `Enzyme.rate_lt_vmax`, `Enzyme.rate_Km`: `v < V_max`, and `v = V_max / 2`
  at `S = K_m`.
* `Enzyme.substrate_for_fraction`: the fraction `p < 1` of `V_max` needs
  `S = K_m p / (1 − p)` (e.g. `9 K_m` for 90 %).
* `Enzyme.lineweaver_burk`: `1/v = (K_m / V_max)(1/S) + 1/V_max`.
* `Enzyme.inhibitedRate_le`: a competitive inhibitor never increases the rate.

## Implementation notes

Quasi-steady-state kinetics of a single substrate; the rate is a function of
the concentrations, not a dynamic model of the reactor. The formulas are
those of `EngFacts.saturation` (`Core.Saturation`).

## References

* [L. Michaelis and M. L. Menten, *Die Kinetik der Invertinwirkung*][michaelis1913]
* [H. Lineweaver and D. Burk, *The determination of enzyme dissociation constants*][lineweaver1934]

## Tags

Michaelis–Menten, enzyme kinetics, Lineweaver–Burk, competitive inhibition
-/

namespace EngFacts

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- An enzyme with maximum rate `V_max` and Michaelis constant `K_m`. -/
structure Enzyme (F : Type) where
  /-- Maximum rate. -/
  Vmax : F
  /-- Michaelis constant (substrate concentration at half the maximum rate). -/
  Km : F

namespace Enzyme

variable {e : Enzyme F} {S : F}

/-- Michaelis–Menten rate. -/
def rate (e : Enzyme F) (S : F) : F := saturation e.Vmax e.Km S

/-- Rate with a competitive inhibitor at concentration `I` (constant `K_i`). -/
def inhibitedRate (e : Enzyme F) (I Ki S : F) : F := saturation e.Vmax (e.Km * (1 + I / Ki)) S

/-- The rate stays below `V_max`. -/
theorem rate_lt_vmax (hV : 0 < e.Vmax) (hK : 0 < e.Km) (hS : 0 ≤ S) : e.rate S < e.Vmax :=
  saturation_lt hV hK hS

/-- Half the maximum rate at `S = K_m`. -/
theorem rate_Km (hK : 0 < e.Km) : e.rate e.Km = e.Vmax / 2 := saturation_half hK

/-- The fraction `p` of `V_max` (`0 ≤ p < 1`) is reached at `S = K_m p / (1 − p)`. -/
theorem substrate_for_fraction {p : F} (hV : 0 < e.Vmax) (hK : 0 < e.Km) (hp : 0 ≤ p)
    (hp1 : p < 1) : e.rate (e.Km * p / (1 - p)) = p * e.Vmax := by
  have h := saturation_inverse (a := e.Vmax) hK (mul_nonneg hp hV.le) (by nlinarith)
  have e1 : e.Km * (p * e.Vmax) / (e.Vmax - p * e.Vmax) = e.Km * p / (1 - p) := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp
  unfold rate
  rwa [e1] at h

/-- **Lineweaver–Burk**: `1/v` is affine in `1/S`. -/
theorem lineweaver_burk (hV : 0 < e.Vmax) (hK : 0 < e.Km) (hS : 0 < S) :
    1 / e.rate S = e.Km / e.Vmax * (1 / S) + 1 / e.Vmax :=
  inv_saturation hV hK hS

/-- A competitive inhibitor never increases the rate. -/
theorem inhibitedRate_le {I Ki : F} (hV : 0 ≤ e.Vmax) (hK : 0 < e.Km) (hI : 0 ≤ I) (hKi : 0 < Ki)
    (hS : 0 ≤ S) : e.inhibitedRate I Ki S ≤ e.rate S := by
  apply saturation_anti_K hV hK _ hS
  have : 0 ≤ I / Ki := div_nonneg hI hKi.le
  nlinarith

end Enzyme

end EngFacts
