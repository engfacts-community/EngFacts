/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Physlib.Units.ISQDimensionBase

/-!
# Dimensional analysis at the type level

Physical dimensions come from [Physlib](https://github.com/leanprover-community/physlib):
`Dim` is Physlib's `Dimension` over the seven base quantities of the
International System of Quantities (length, mass, time, electric current,
temperature, amount of substance, luminous intensity), with rational
exponents. EngFacts adds the derived dimensions engineers use and `Quantity`.

A `Quantity d α` is a value of carrier type `α` tagged with a dimension `d`
over **any** Physlib basis. Addition and subtraction only typecheck between
quantities of the **same** dimension; multiplication and division combine
dimensions.

## Main definitions

* `Dim` and the named dimensions `Dim.length`, `Dim.force`, `Dim.voltage`, …
* `Quantity d α` and the abbreviations `Length`, `Force`, `Stiffness`,
  `Time`, `Moment`.
* `hooke`: Hooke's law `F = k · x`, typed `Stiffness → Length → Force`.
* `MeasureUnit`, `MeasureUnit.ofUnit`, `MeasureUnit.toUnit`: conversion from and
  to non-SI units through a scale factor.

## Main statements

* `Dim.euler_load`, `Dim.stress_mul_area`: the member checks of
  `EngFacts.Civil.Truss.Strength` compare forces with forces.
* `Dim.stiffness_mul_length`, `Dim.voltage_mul_current`, …: dimension
  identities. The group laws (`mul_comm`, …) are those of Physlib.

## Implementation notes

Physlib has its own quantity type, `WithDim`, whose products are defined over
`ℝ` only. EngFacts checks exact rationals, so `Quantity` allows any carrier.

## Tags

units, dimensional analysis, physical quantity
-/

namespace EngFacts

open Dimension

/-- Dimensions over the seven ISQ base quantities, from Physlib. -/
abbrev Dim := Dimension ISQDimensionBase

namespace Dim

/-- Length `L`. -/
def length : Dim := single .length
/-- Mass `M`. -/
def mass : Dim := single .mass
/-- Time `T`. -/
def time : Dim := single .time
/-- Electric current `I`. -/
def current : Dim := single .current
/-- Thermodynamic temperature `Θ`. -/
def temperature : Dim := single .temperature
/-- Amount of substance `N`. -/
def amount : Dim := single .amount
/-- Area `L²`. -/
def area : Dim := length * length
/-- Volume `L³`. -/
def volume : Dim := area * length
/-- Velocity `L T⁻¹`. -/
def velocity : Dim := length / time
/-- Acceleration `L T⁻²`. -/
def acceleration : Dim := velocity / time
/-- Force `M L T⁻²` (newton). -/
def force : Dim := mass * acceleration
/-- Axial / spring stiffness `M T⁻²` (N/m). -/
def stiffness : Dim := force / length
/-- Moment / torque `M L² T⁻²` (N·m). -/
def moment : Dim := force * length
/-- Stress / pressure `M L⁻¹ T⁻²` (Pa). -/
def stress : Dim := force / area
/-- Second moment of area (bending, buckling) `L⁴`. -/
def secondMoment : Dim := area * area
/-- Energy `M L² T⁻²` (joule); the same dimension as `moment`. -/
def energy : Dim := force * length
/-- Power `M L² T⁻³` (watt). -/
def power : Dim := energy / time
/-- Electric charge `I T` (coulomb). -/
def charge : Dim := current * time
/-- Voltage `M L² T⁻³ I⁻¹` (volt). -/
def voltage : Dim := power / current
/-- Electric resistance (ohm). -/
def resistance : Dim := voltage / current
/-- Heat flux `M T⁻³` (W/m²). -/
def heatFlux : Dim := power / area
/-- Molar concentration `N L⁻³`. -/
def concentration : Dim := amount / volume

/-- Hooke's law is consistent: stiffness × length = force. -/
theorem stiffness_mul_length : stiffness * length = force := by decide

/-- Force × length = moment. -/
theorem force_mul_length : force * length = moment := by decide

/-- Force / area = stress. -/
theorem force_div_area : force / area = stress := by decide

/-- The Euler load `π² E I / L²` is a force (`π²` is dimensionless). -/
theorem euler_load : stress * secondMoment / (length * length) = force := by decide

/-- Stress times area is a force (`N = σ A`). -/
theorem stress_mul_area : stress * area = force := by decide

/-- Voltage × current = power. -/
theorem voltage_mul_current : voltage * current = power := by decide

/-- Ohm's law is consistent: resistance × current = voltage. -/
theorem resistance_mul_current : resistance * current = voltage := by decide

/-- Heat flux × area = power. -/
theorem heatFlux_mul_area : heatFlux * area = power := by decide

end Dim

/-- A value of carrier `α` carrying the physical dimension `d` in its type. -/
structure Quantity {B : Type} [DimensionBasis B] (d : Dimension B) (α : Type) where
  /-- The underlying numerical value (in coherent SI units). -/
  val : α

/-- Show the value (the dimension is in the type). -/
instance {B : Type} [DimensionBasis B] {d : Dimension B} {α : Type} [Repr α] :
    Repr (Quantity d α) := ⟨fun q n => reprPrec q.val n⟩

/-- Two quantities of the same dimension are equal when their values are. -/
instance {B : Type} [DimensionBasis B] {d : Dimension B} {α : Type} [DecidableEq α] :
    DecidableEq (Quantity d α) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => by cases a; cases b; cases h; rfl, fun h => h ▸ rfl⟩

namespace Quantity

variable {B : Type} [DimensionBasis B] {α : Type} {d d₁ d₂ : Dimension B}

/-- Same-dimension addition. Adding a force to a length does not typecheck. -/
instance [Add α] : Add (Quantity d α) := ⟨fun a b => ⟨a.val + b.val⟩⟩
/-- Same-dimension subtraction. -/
instance [Sub α] : Sub (Quantity d α) := ⟨fun a b => ⟨a.val - b.val⟩⟩
/-- Negation preserves dimension. -/
instance [Neg α] : Neg (Quantity d α) := ⟨fun a => ⟨-a.val⟩⟩
/-- The zero quantity of any dimension. -/
instance [Zero α] : Zero (Quantity d α) := ⟨⟨0⟩⟩

/-- Multiplication combines dimensions. -/
instance [Mul α] : HMul (Quantity d₁ α) (Quantity d₂ α) (Quantity (d₁ * d₂) α) :=
  ⟨fun a b => ⟨a.val * b.val⟩⟩

/-- Division combines dimensions. -/
instance [Div α] : HDiv (Quantity d₁ α) (Quantity d₂ α) (Quantity (d₁ / d₂) α) :=
  ⟨fun a b => ⟨a.val / b.val⟩⟩

/-- Scaling by a dimensionless scalar keeps the dimension. -/
instance [Mul α] : HSMul α (Quantity d α) (Quantity d α) := ⟨fun c a => ⟨c * a.val⟩⟩

@[simp] theorem val_add [Add α] (a b : Quantity d α) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_sub [Sub α] (a b : Quantity d α) : (a - b).val = a.val - b.val := rfl
@[simp] theorem val_neg [Neg α] (a : Quantity d α) : (-a).val = -a.val := rfl
@[simp] theorem val_zero [Zero α] : (0 : Quantity d α).val = 0 := rfl
@[simp] theorem val_mul [Mul α] (a : Quantity d₁ α) (b : Quantity d₂ α) :
    (a * b).val = a.val * b.val := rfl
@[simp] theorem val_div [Div α] (a : Quantity d₁ α) (b : Quantity d₂ α) :
    (a / b).val = a.val / b.val := rfl

/-- Reinterpret a quantity along a *proved* dimension equality
(e.g. `Dim.stiffness_mul_length`). Zero-cost: only the type index changes. -/
def cast (_h : d₁ = d₂) (q : Quantity d₁ α) : Quantity d₂ α := ⟨q.val⟩

@[simp] theorem val_cast (h : d₁ = d₂) (q : Quantity d₁ α) : (q.cast h).val = q.val := rfl

end Quantity

/-- Length quantity. -/
abbrev Length (α : Type) := Quantity Dim.length α
/-- Force quantity. -/
abbrev Force (α : Type) := Quantity Dim.force α
/-- Stiffness quantity. -/
abbrev Stiffness (α : Type) := Quantity Dim.stiffness α
/-- Time quantity. -/
abbrev Time (α : Type) := Quantity Dim.time α
/-- Moment quantity. -/
abbrev Moment (α : Type) := Quantity Dim.moment α

/-- Hooke's law `F = k · δ`, with the output dimension checked by a proof. -/
def hooke {α : Type} [Mul α] (k : Stiffness α) (δ : Length α) : Force α :=
  (k * δ).cast Dim.stiffness_mul_length

/-- A unit of measure for dimension `d`: a name and a scale factor to SI
(e.g. `mm` has `toSI = 1/1000`). Positivity of the factor lives in
`EngFacts.Core.Bounds`, which needs an ordered field. -/
structure MeasureUnit {B : Type} [DimensionBasis B] (d : Dimension B) (α : Type) where
  /-- Display symbol, e.g. `"mm"`. -/
  symbol : String
  /-- Multiplicative factor converting a value in this unit to SI. -/
  toSI : α

namespace MeasureUnit

variable {B : Type} [DimensionBasis B] {α : Type} {d : Dimension B}

/-- Interpret a raw number expressed in unit `u` as an SI quantity. -/
def ofUnit [Mul α] (u : MeasureUnit d α) (x : α) : Quantity d α := ⟨x * u.toSI⟩

/-- Express an SI quantity in unit `u`. -/
def toUnit [Div α] (u : MeasureUnit d α) (q : Quantity d α) : α := q.val / u.toSI

end MeasureUnit

end EngFacts
