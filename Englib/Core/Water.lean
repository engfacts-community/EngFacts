/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Water and steam (IAPWS-IF97, regions 1, 2 and 4)

Properties of liquid water and of steam, from the formulas of the international industrial standard:

IAPWS R7-97(2012), *Revised Release on the IAPWS Industrial Formulation 1997 for the Thermodynamic
Properties of Water and Steam*, International Association for the Properties of Water and Steam,
August 2007, <http://www.iapws.org>. Coefficients from Tables 1, 2, 10, 11 and 34; equations (1),
(5), (7), (15) to (17), (29) and (30); ranges of validity from Sections 5, 6 and 8. Publication is
allowed with attribution to IAPWS. Every coefficient was copied from the release and checked
against all its test values (Tables 5, 15 and 35, and the point after Table 1): see
`Tests/Water.lean`.

## Main definitions

* `IF97.Liquid p T`: the point is in region 1 (liquid). `IF97.Steam p T`: it is in region 2.
* `IF97.Liquid.Check`, `IF97.Steam.Check`: exact checks, given a rational bound `b` of `p ^ (1/4)`.
* `IF97.volume1`, `IF97.enthalpy1`, `IF97.volume2`, `IF97.enthalpy2`: **only with a proof that the
  point is in the region**.

## Main statements

* `IF97.Liquid.Check.valid`, `IF97.Steam.Check.valid`: what the checks prove.
* `IF97.satBeta_le`, `IF97.le_satBeta`: which side of the saturation line, from rationals only.
* `IF97.Liquid.eq_of_steam`: the two regions meet only on the saturation line.

## Implementation notes

Units: pressure in MPa, temperature in K, volume in m³/kg, enthalpy in kJ/kg. The formulas use only
`+ - * /` and whole powers, so the values are **exact rationals**: no rounding error is added. The
formulas themselves differ from the best scientific values (IAPWS-95) by the small amounts given in
Section 12 of the release. Regions 3 and 5 (near the critical point, and above 1073.15 K) are not
included: their points are refused. Entropy needs a logarithm and is not included.

## Tags

water, steam, IAPWS-IF97, thermodynamic properties
-/

namespace Englib

namespace IF97

/-- One term of a table: exponents `I`, `J` and the coefficient `0.m × 10^e`, where `m` holds the
14 digits printed in the release. -/
structure Term where
  /-- Exponent `I`. -/
  I : ℤ
  /-- Exponent `J`. -/
  J : ℤ
  /-- The 14 printed digits, with the sign. -/
  m : ℤ
  /-- Power of ten. -/
  e : ℤ

/-- The number `0.m × 10^e`, for the 14 printed digits `m`. -/
def sci (m e : ℤ) : ℚ := m * (10 : ℚ) ^ (e - 14)

/-- Coefficient of a term. -/
def Term.n (t : Term) : ℚ := sci t.m t.e

/-- Specific gas constant of water, Eq. (1): 0.461526 kJ/(kg K). -/
def gasConstant : ℚ := 461526 / 1000000

/-- Table 2: the 34 terms of region 1. -/
def region1 : List Term := [
  ⟨0, -2, 14632971213167, 0⟩,
  ⟨0, -1, -84548187169114, 0⟩,
  ⟨0, 0, -37563603672040, 1⟩,
  ⟨0, 1, 33855169168385, 1⟩,
  ⟨0, 2, -95791963387872, 0⟩,
  ⟨0, 3, 15772038513228, 0⟩,
  ⟨0, 4, -16616417199501, -1⟩,
  ⟨0, 5, 81214629983568, -3⟩,
  ⟨1, -9, 28319080123804, -3⟩,
  ⟨1, -7, -60706301565874, -3⟩,
  ⟨1, -1, -18990068218419, -1⟩,
  ⟨1, 0, -32529748770505, -1⟩,
  ⟨1, 1, -21841717175414, -1⟩,
  ⟨1, 3, -52838357969930, -4⟩,
  ⟨2, -3, -47184321073267, -3⟩,
  ⟨2, 0, -30001780793026, -3⟩,
  ⟨2, 1, 47661393906987, -4⟩,
  ⟨2, 3, -44141845330846, -5⟩,
  ⟨2, 17, -72694996297594, -15⟩,
  ⟨3, -4, -31679644845054, -4⟩,
  ⟨3, 0, -28270797985312, -5⟩,
  ⟨3, 6, -85205128120103, -9⟩,
  ⟨4, -5, -22425281908000, -5⟩,
  ⟨4, -2, -65171222895601, -6⟩,
  ⟨4, 10, -14341729937924, -12⟩,
  ⟨5, -8, -40516996860117, -6⟩,
  ⟨8, -11, -12734301741641, -8⟩,
  ⟨8, -6, -17424871230634, -9⟩,
  ⟨21, -29, -68762131295531, -18⟩,
  ⟨23, -31, 14478307828521, -19⟩,
  ⟨29, -38, 26335781662795, -22⟩,
  ⟨30, -39, -11947622640071, -22⟩,
  ⟨31, -40, 18228094581404, -23⟩,
  ⟨32, -41, -93537087292458, -25⟩]

/-- Table 10: the 9 terms of the ideal-gas part of region 2 (`I` is not used). -/
def region2Ideal : List Term := [
  ⟨0, 0, -96927686500217, 1⟩,
  ⟨0, 1, 10086655968018, 2⟩,
  ⟨0, -5, -56087911283020, -2⟩,
  ⟨0, -4, 71452738081455, -1⟩,
  ⟨0, -3, -40710498223928, 0⟩,
  ⟨0, -2, 14240819171444, 1⟩,
  ⟨0, -1, -43839511319450, 1⟩,
  ⟨0, 2, -28408632460772, 0⟩,
  ⟨0, 3, 21268463753307, -1⟩]

/-- Table 11: the 43 terms of the residual part of region 2. -/
def region2 : List Term := [
  ⟨1, 0, -17731742473213, -2⟩,
  ⟨1, 1, -17834862292358, -1⟩,
  ⟨1, 2, -45996013696365, -1⟩,
  ⟨1, 3, -57581259083432, -1⟩,
  ⟨1, 6, -50325278727930, -1⟩,
  ⟨2, 1, -33032641670203, -4⟩,
  ⟨2, 2, -18948987516315, -3⟩,
  ⟨2, 4, -39392777243355, -2⟩,
  ⟨2, 7, -43797295650573, -1⟩,
  ⟨2, 36, -26674547914087, -4⟩,
  ⟨3, 0, 20481737692309, -7⟩,
  ⟨3, 1, 43870667284435, -6⟩,
  ⟨3, 3, -32277677238570, -4⟩,
  ⟨3, 6, -15033924542148, -2⟩,
  ⟨3, 35, -40668253562649, -1⟩,
  ⟨4, 1, -78847309559367, -9⟩,
  ⟨4, 2, 12790717852285, -7⟩,
  ⟨4, 3, 48225372718507, -6⟩,
  ⟨5, 7, 22922076337661, -5⟩,
  ⟨6, 3, -16714766451061, -10⟩,
  ⟨6, 16, -21171472321355, -2⟩,
  ⟨6, 35, -23895741934104, 2⟩,
  ⟨7, 0, -59059564324270, -17⟩,
  ⟨7, 11, -12621808899101, -5⟩,
  ⟨7, 25, -38946842435739, -1⟩,
  ⟨8, 8, 11256211360459, -10⟩,
  ⟨8, 36, -82311340897998, 1⟩,
  ⟨9, 13, 19809712802088, -7⟩,
  ⟨10, 4, 10406965210174, -18⟩,
  ⟨10, 10, -10234747095929, -12⟩,
  ⟨10, 14, -10018179379511, -8⟩,
  ⟨16, 29, -80882908646985, -10⟩,
  ⟨16, 50, 10693031879409, 0⟩,
  ⟨18, 57, -33662250574171, 0⟩,
  ⟨20, 20, 89185845355421, -24⟩,
  ⟨20, 35, 30629316876232, -12⟩,
  ⟨20, 48, -42002467698208, -5⟩,
  ⟨21, 21, -59056029685639, -25⟩,
  ⟨22, 53, 37826947613457, -5⟩,
  ⟨23, 39, -12768608934681, -14⟩,
  ⟨24, 26, 73087610595061, -28⟩,
  ⟨24, 40, 55414715350778, -16⟩,
  ⟨24, 58, -94369707241210, -6⟩]

/-- Table 34: coefficients `n₁` to `n₁₀` of the saturation line. -/
def sat : ℕ → ℚ
  | 1 => sci 11670521452767 4
  | 2 => sci (-72421316703206) (6)
  | 3 => sci (-17073846940092) (2)
  | 4 => sci 12020824702470 5
  | 5 => sci (-32325550322333) (7)
  | 6 => sci 14915108613530 2
  | 7 => sci (-48232657361591) (4)
  | 8 => sci 40511340542057 6
  | 9 => sci (-23855557567849) (0)
  | 10 => sci 65017534844798 3
  | _ => 0

/-- Table 1: coefficients `n₁` to `n₅` of the boundary between regions 2 and 3. -/
def b23 : ℕ → ℚ
  | 1 => sci 34805185628969 3
  | 2 => sci (-11671859879975) (1)
  | 3 => sci 10192970039326 (-2)
  | 4 => sci 57254459862746 3
  | 5 => sci 13918839778870 2
  | _ => 0

/-! ### Region 1: liquid, Eq. (7) -/

/-- Derivative of the dimensionless Gibbs energy of region 1 in `π` (Table 4). -/
def gammaPi1 (p T : ℚ) : ℚ :=
  let a := 71 / 10 - p / (1653 / 100)
  let b := 1386 / T - 1222 / 1000
  (region1.map fun t => -t.n * t.I * a ^ (t.I - 1) * b ^ t.J).sum

/-- Derivative of the dimensionless Gibbs energy of region 1 in `τ` (Table 4). -/
def gammaTau1 (p T : ℚ) : ℚ :=
  let a := 71 / 10 - p / (1653 / 100)
  let b := 1386 / T - 1222 / 1000
  (region1.map fun t => t.n * a ^ t.I * t.J * b ^ (t.J - 1)).sum

/-- Volume of region 1 (Table 3) at any point. Use `volume1`, which checks the range. -/
def rawVolume1 (p T : ℚ) : ℚ := p / (1653 / 100) * gammaPi1 p T * gasConstant * T / (1000 * p)

/-- Enthalpy of region 1 (Table 3) at any point. Use `enthalpy1`, which checks the range. -/
def rawEnthalpy1 (p T : ℚ) : ℚ := 1386 / T * gammaTau1 p T * gasConstant * T

/-! ### Region 2: steam, Eqs. (15) to (17) -/

/-- Derivative in `π` of the Gibbs energy of region 2 (Tables 13 and 14). -/
def gammaPi2 (p T : ℚ) : ℚ :=
  1 / p + (region2.map fun t => t.n * t.I * p ^ (t.I - 1) * (540 / T - 1 / 2) ^ t.J).sum

/-- Derivative in `τ` of the Gibbs energy of region 2 (Tables 13 and 14). -/
def gammaTau2 (p T : ℚ) : ℚ :=
  (region2Ideal.map fun t => t.n * t.J * (540 / T) ^ (t.J - 1)).sum +
    (region2.map fun t => t.n * p ^ t.I * t.J * (540 / T - 1 / 2) ^ (t.J - 1)).sum

/-- Volume of region 2 at any point. Use `volume2`, which checks the range. -/
def rawVolume2 (p T : ℚ) : ℚ := p * gammaPi2 p T * gasConstant * T / (1000 * p)

/-- Enthalpy of region 2 at any point. Use `enthalpy2`, which checks the range. -/
def rawEnthalpy2 (p T : ℚ) : ℚ := 540 / T * gammaTau2 p T * gasConstant * T

/-! ### Region 4: the saturation line, Eqs. (29) and (30) -/

/-- `ϑ` of Eq. (29b). -/
def theta (T : ℚ) : ℚ := T + sat 9 / (T - sat 10)

/-- `A` of Eq. (30). -/
def coefA (T : ℚ) : ℚ := theta T ^ 2 + sat 1 * theta T + sat 2

/-- `B` of Eq. (30). -/
def coefB (T : ℚ) : ℚ := sat 3 * theta T ^ 2 + sat 4 * theta T + sat 5

/-- `C` of Eq. (30). -/
def coefC (T : ℚ) : ℚ := sat 6 * theta T ^ 2 + sat 7 * theta T + sat 8

/-- `B² - 4 A C`, under the square root of Eq. (30). -/
def disc (T : ℚ) : ℚ := coefB T ^ 2 - 4 * coefA T * coefC T

/-- Fourth root of the saturation pressure, Eq. (30). -/
noncomputable def satBeta (T : ℚ) : ℝ := 2 * coefC T / (-coefB T + √(disc T))

/-- **Saturation pressure** at the temperature `T`, Eq. (30), in MPa. -/
noncomputable def satPressure (T : ℚ) : ℝ := satBeta T ^ 4

/-- Exact conditions under which Eq. (30) is well formed and not negative. -/
def SatOk (T : ℚ) : Prop := 0 ≤ disc T ∧ (coefB T < 0 ∨ coefB T ^ 2 < disc T) ∧ 0 ≤ coefC T

instance (T : ℚ) : Decidable (SatOk T) := by unfold SatOk; infer_instance

/-- The denominator of Eq. (30) is positive. -/
lemma den_pos {T : ℚ} (h : SatOk T) : (0 : ℝ) < -coefB T + √(disc T) := by
  have hs := Real.sqrt_nonneg (disc T : ℝ)
  rcases h.2.1 with hB | hB
  · have : (coefB T : ℝ) < 0 := by exact_mod_cast hB
    linarith
  · have hB' : ((coefB T ^ 2 : ℚ) : ℝ) < disc T := by exact_mod_cast hB
    push_cast at hB'
    have : (coefB T : ℝ) < √(disc T) := Real.lt_sqrt_of_sq_lt hB'
    linarith

/-- The fourth root of the saturation pressure is not negative. -/
lemma satBeta_nonneg {T : ℚ} (h : SatOk T) : 0 ≤ satBeta T := by
  have : (0 : ℝ) ≤ coefC T := by exact_mod_cast h.2.2
  exact div_nonneg (by linarith) (den_pos h).le

/-- From `x² ≤ y²` and `0 ≤ y`: `x ≤ y`. -/
lemma le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

/-- **Liquid side**, from rationals only: `satBeta T ≤ b`. -/
theorem satBeta_le {T b : ℚ} (h : SatOk T) (hb : 0 ≤ b)
    (hc : 2 * coefC T + b * coefB T ≤ 0 ∨ (2 * coefC T + b * coefB T) ^ 2 ≤ b ^ 2 * disc T) :
    satBeta T ≤ b := by
  have hd := den_pos h
  have hD : (0 : ℝ) ≤ disc T := by exact_mod_cast h.1
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (disc T : ℝ)
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  rw [satBeta, div_le_iff₀ hd]
  have hbs : 0 ≤ (b : ℝ) * √(disc T) := mul_nonneg hb' hs0
  rcases hc with hc | hc
  · have hc' : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hc
    push_cast at hc'
    nlinarith
  · have hc' : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ^ 2 ≤ ((b ^ 2 * disc T : ℚ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hc'
    have e : (b : ℝ) ^ 2 * disc T = ((b : ℝ) * √(disc T)) ^ 2 := by rw [mul_pow, hs]
    rw [e] at hc'
    have := le_of_sq_le_sq hc' hbs
    nlinarith

/-- **Steam side**, from rationals only: `b ≤ satBeta T`. -/
theorem le_satBeta {T b : ℚ} (h : SatOk T) (hb : 0 ≤ b) (hc : 0 ≤ 2 * coefC T + b * coefB T)
    (hc2 : b ^ 2 * disc T ≤ (2 * coefC T + b * coefB T) ^ 2) : (b : ℝ) ≤ satBeta T := by
  have hd := den_pos h
  have hD : (0 : ℝ) ≤ disc T := by exact_mod_cast h.1
  have hs := Real.sq_sqrt hD
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  rw [satBeta, le_div_iff₀ hd]
  have hcr : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ≥ 0 := by exact_mod_cast hc
  have hc' : ((b ^ 2 * disc T : ℚ) : ℝ) ≤ ((2 * coefC T + b * coefB T : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast hc2
  push_cast at hc' hcr
  have e : (b : ℝ) ^ 2 * disc T = ((b : ℝ) * √(disc T)) ^ 2 := by rw [mul_pow, hs]
  rw [e] at hc'
  have := le_of_sq_le_sq hc' hcr
  nlinarith

/-! ### The regions -/

/-- **Region 1**, Section 5: `273.15 K ≤ T ≤ 623.15 K` and `p_s(T) ≤ p ≤ 100 MPa`. -/
def Liquid (p T : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ satPressure T ≤ p ∧ p ≤ 100

/-- Pressure on the boundary between regions 2 and 3, Eq. (5), in MPa. -/
def b23Pressure (T : ℚ) : ℚ := b23 1 + b23 2 * T + b23 3 * T ^ 2

/-- **Region 2**, Section 6: steam up to the saturation line (to 623.15 K), the boundary B23 (to
863.15 K) or 100 MPa (to 1073.15 K). -/
def Steam (p T : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 107315 / 100 ∧ 0 < p ∧
    (T ≤ 62315 / 100 → p ≤ satPressure T) ∧
    (62315 / 100 < T → T ≤ 86315 / 100 → p ≤ b23Pressure T) ∧ p ≤ 100

/-- Exact check of region 1, given a rational `b` with `b ^ 4 ≤ p`. -/
def Liquid.Check (p T b : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ p ≤ 100 ∧ SatOk T ∧ 0 ≤ b ∧ b ^ 4 ≤ p ∧
    (2 * coefC T + b * coefB T ≤ 0 ∨ (2 * coefC T + b * coefB T) ^ 2 ≤ b ^ 2 * disc T)

instance (p T b : ℚ) : Decidable (Liquid.Check p T b) := by unfold Liquid.Check; infer_instance

/-- **What the check of region 1 proves.** -/
theorem Liquid.Check.valid {p T b : ℚ} (h : Liquid.Check p T b) : Liquid p T := by
  obtain ⟨h1, h2, h3, hs, hb, h4, hc⟩ := h
  refine ⟨h1, h2, ?_, h3⟩
  have hb4 : ((b ^ 4 : ℚ) : ℝ) ≤ p := by exact_mod_cast h4
  push_cast at hb4
  exact (pow_le_pow_left₀ (satBeta_nonneg hs) (satBeta_le hs hb hc) 4).trans hb4

/-- Exact check of region 2, given a rational `b` with `p ≤ b ^ 4` (used only up to 623.15 K). -/
def Steam.Check (p T b : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 107315 / 100 ∧ 0 < p ∧ p ≤ 100 ∧
    (T ≤ 62315 / 100 → SatOk T ∧ 0 ≤ b ∧ p ≤ b ^ 4 ∧ 0 ≤ 2 * coefC T + b * coefB T ∧
      b ^ 2 * disc T ≤ (2 * coefC T + b * coefB T) ^ 2) ∧
    (62315 / 100 < T → T ≤ 86315 / 100 → p ≤ b23Pressure T)

instance (p T b : ℚ) : Decidable (Steam.Check p T b) := by unfold Steam.Check; infer_instance

/-- **What the check of region 2 proves.** -/
theorem Steam.Check.valid {p T b : ℚ} (h : Steam.Check p T b) : Steam p T := by
  obtain ⟨h1, h2, h3, h4, hl, hm⟩ := h
  refine ⟨h1, h2, h3, fun hT => ?_, hm, h4⟩
  obtain ⟨hs, hb, hp, hc, hc2⟩ := hl hT
  have hp' : (p : ℝ) ≤ ((b ^ 4 : ℚ) : ℝ) := by exact_mod_cast hp
  push_cast at hp'
  exact hp'.trans (pow_le_pow_left₀ (by exact_mod_cast hb) (le_satBeta hs hb hc hc2) 4)

/-- **The regions meet only on the saturation line**: a point in both has `p = p_s(T)`. -/
theorem Liquid.eq_of_steam {p T : ℚ} (h1 : Liquid p T) (h2 : Steam p T) :
    (p : ℝ) = satPressure T :=
  le_antisymm (h2.2.2.2.1 h1.2.1) h1.2.2.1

/-! ### Properties, only inside the regions -/

/-- **Specific volume of liquid water**, m³/kg. Needs a proof that the point is in region 1. -/
def volume1 (p T : ℚ) (_ : Liquid p T) : ℚ := rawVolume1 p T

/-- **Specific enthalpy of liquid water**, kJ/kg. Needs a proof that the point is in region 1. -/
def enthalpy1 (p T : ℚ) (_ : Liquid p T) : ℚ := rawEnthalpy1 p T

/-- **Specific volume of steam**, m³/kg. Needs a proof that the point is in region 2. -/
def volume2 (p T : ℚ) (_ : Steam p T) : ℚ := rawVolume2 p T

/-- **Specific enthalpy of steam**, kJ/kg. Needs a proof that the point is in region 2. -/
def enthalpy2 (p T : ℚ) (_ : Steam p T) : ℚ := rawEnthalpy2 p T

end IF97

end Englib
