/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.SteamBalance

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

end Englib
