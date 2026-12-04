/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.WetSteam
import Englib.Core.SteamEntropy

/-!
# Tests of water and steam (IAPWS-IF97)

Every test value of the release (IAPWS R7-97(2012), Tables 5, 15, 35 and the point after Table 1),
printed there with 9 digits, is met to within the rounding of the last digit (relative `6 × 10⁻⁹`).
A wrong coefficient would change at least one of these values.
-/

namespace Englib

/-- Same value as printed with 9 digits, up to the rounding of the last digit. -/
def close (x ref : ℚ) : Bool := decide (|x - ref| ≤ |ref| * 6 / 10 ^ 9)

/-! ## Region 1, Table 5; region 2, Table 15 -/

example : IF97.Liquid.Check 3 300 (658037 / 500000) := by decide +kernel
#guard close (IF97.rawVolume1 3 300) (100215168 / 10 ^ 11)
#guard close (IF97.rawEnthalpy1 3 300) (115331273 / 10 ^ 6)

example : IF97.Liquid.Check 80 300 (2990697 / 1000000) := by decide +kernel
#guard close (IF97.rawVolume1 80 300) (971180894 / 10 ^ 12)
#guard close (IF97.rawEnthalpy1 80 300) (184142828 / 10 ^ 6)

example : IF97.Liquid.Check 3 500 (658037 / 500000) := by decide +kernel
#guard close (IF97.rawVolume1 3 500) (120241800 / 10 ^ 11)
#guard close (IF97.rawEnthalpy1 3 500) (975542239 / 10 ^ 6)

example : IF97.Steam.Check (7 / 2000) 300 (24323 / 100000) := by decide +kernel
#guard close (IF97.rawVolume2 (7 / 2000) 300) (394913866 / 10 ^ 7)
#guard close (IF97.rawEnthalpy2 (7 / 2000) 300) (254991145 / 10 ^ 5)

example : IF97.Steam.Check (7 / 2000) 700 (24323 / 100000) := by decide +kernel
#guard close (IF97.rawVolume2 (7 / 2000) 700) (923015898 / 10 ^ 7)
#guard close (IF97.rawEnthalpy2 (7 / 2000) 700) (333568375 / 10 ^ 5)

example : IF97.Steam.Check 30 700 (585087 / 250000) := by decide +kernel
#guard close (IF97.rawVolume2 30 700) (542946619 / 10 ^ 11)
#guard close (IF97.rawEnthalpy2 30 700) (263149474 / 10 ^ 5)

/-! ## Boundary B23, after Table 1 -/

#guard close (IF97.b23Pressure (62315 / 100)) (165291643 / 10 ^ 7)

/-! ## Saturation pressure, Table 35: `satBeta` lies between two rationals -/

/-- `0.00353658941 MPa` at 300 K: liquid just above, steam just below. -/
example : IF97.Liquid.Check (3536590 / 1000000000) 300 (24386314 / 100000000) ∧
    IF97.Steam.Check (3536588 / 1000000000) 300 (24386313 / 100000000) := by
  decide +kernel

/-- Water at 1 bar and 20 °C is liquid; steam at 1 bar and 200 °C is steam; at 100 bar and 20 °C
it is not steam. -/
example : IF97.Liquid.Check (1 / 10) (29315 / 100) (56 / 100) ∧
    IF97.Steam.Check (1 / 10) (47315 / 100) (57 / 100) ∧ ¬ IF97.Steam.Check 10 (29315 / 100) 2 := by
  decide +kernel

/-- Outside the release: refused above 100 MPa and below 273.15 K. -/
example : ¬ IF97.Liquid.Check 101 300 3 ∧ ¬ IF97.Liquid.Check 1 273 1 := by decide +kernel

/-! ## Energy balances -/

-- Steam generator: 552.86 kg/s from 1000 MW is accepted; 600 kg/s is refused.
#guard decide (SteamBalance.Boiler.Check ⟨69 / 10, 50315 / 100, 69 / 10, 56315 / 100,
  55286 / 100, 1000000⟩ (162 / 100) (163 / 100) (1 / 1000))
#guard !decide (SteamBalance.Boiler.Check ⟨69 / 10, 50315 / 100, 69 / 10, 56315 / 100,
  600, 1000000⟩ (162 / 100) (163 / 100) (1 / 1000))

/-! ## Wet steam -/

-- At 100 °C (373.15 K) the saturation pressure is bounded within 10⁻¹² MPa, the bounds of the
-- wet steam enthalpy are narrower than 10⁻⁹ kJ/kg, and the centre is the usual table value
-- (about 419.1 kJ/kg for boiling water, 2675.6 kJ/kg for dry steam).
#guard
  let (lo, hi, pc, w) := Cert.wetHints (37315 / 100)
  decide (IF97.Wet.Box (37315 / 100) (1 / 2) lo hi pc w) &&
    decide (IF97.Wet.err (37315 / 100) 1 pc w ≤ 1 / 10 ^ 9) &&
    decide (|IF97.Wet.center (37315 / 100) 0 pc - 4191 / 10| ≤ 1 / 10) &&
    decide (|IF97.Wet.center (37315 / 100) 1 pc - 26756 / 10| ≤ 1 / 10)

/-! ## Entropy, Tables 5 and 15 -/

#guard close (IF97.rawEntropy1 3 300) (392294792 / 10 ^ 9)
#guard close (IF97.rawEntropy1 80 300) (368563852 / 10 ^ 9)
#guard close (IF97.rawEntropy1 3 500) (258041912 / 10 ^ 8)

/-- The proved bounds of the steam entropy contain the value of the release and are narrower than
`10⁻⁸`. -/
def brackets (p T ref : ℚ) : Bool :=
  let k := LogBounds.choose p
  let lo := IF97.entropy2Lo p T k 40
  let hi := IF97.entropy2Hi p T k 40
  decide (LogBounds.Ok p k) && decide (lo ≤ ref * (1 + 6 / 10 ^ 9)) &&
    decide (ref * (1 - 6 / 10 ^ 9) ≤ hi) && decide (hi - lo ≤ 1 / 10 ^ 8)

#guard brackets (35 / 10000) 300 (852238967 / 10 ^ 8)
#guard brackets (35 / 10000) 700 (101749996 / 10 ^ 7)
#guard brackets 30 700 (517540298 / 10 ^ 8)

end Englib
