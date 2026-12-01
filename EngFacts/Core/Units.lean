/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
/-!
# Dimensional analysis at the type level

A `Dim` records the integer exponents of the SI base dimensions used in
mechanics (length `L`, mass `M`, time `T`). A `Quantity d α` is a value of
carrier type `α` tagged with dimension `d`. Addition and subtraction only
typecheck between quantities of the **same** dimension; multiplication and
division combine dimensions, so a stiffness times a length is
*definitionally* a force.

## Main definitions

* `Dim`, with `Dim.mul`, `Dim.div` and the named dimensions `Dim.length`,
  `Dim.force`, `Dim.stiffness`, `Dim.stress`, …
* `Quantity d α` and the abbreviations `Length`, `Force`, `Stiffness`,
  `Time`, `Moment`.
* `hooke`: Hooke's law `F = k · x`, typed `Stiffness → Length → Force`.
* `MeasureUnit`, `MeasureUnit.ofUnit`, `MeasureUnit.toUnit`: conversion from and
  to non-SI units through a scale factor.

## Main statements

* `Dim.mul_comm`, `Dim.mul_assoc`, `Dim.one_mul`, `Dim.div_self`: the
  dimension algebra.
* `Dim.euler_load`, `Dim.stress_mul_area`: the member checks of
  `EngFacts.Civil.Truss.Strength` compare forces with forces.
* `Dim.stiffness_mul_length`, `Dim.force_mul_length`, `Dim.force_div_area`:
  dimension identities used in mechanics.

## Implementation notes

Only Lean core (`Init`) is imported, so this module builds in seconds. Only
the mechanical base dimensions are covered; electrical, thermal and amount
of substance dimensions will be added when the energy domains need them
(see `docs/organization.md`).

## Tags

units, dimensional analysis, physical quantity
-/

namespace EngFacts

/-- Exponents of the mechanical base dimensions: length, mass, time. -/
structure Dim where
  /-- Exponent of length `L`. -/
  L : Int
  /-- Exponent of mass `M`. -/
  M : Int
  /-- Exponent of time `T`. -/
  T : Int
  deriving DecidableEq, Repr

namespace Dim

/-- The dimensionless dimension `L⁰ M⁰ T⁰`. -/
def one : Dim := ⟨0, 0, 0⟩

/-- Product of dimensions: exponents add. -/
def mul (a b : Dim) : Dim := ⟨a.L + b.L, a.M + b.M, a.T + b.T⟩

/-- Quotient of dimensions: exponents subtract. -/
def div (a b : Dim) : Dim := ⟨a.L - b.L, a.M - b.M, a.T - b.T⟩

instance : Mul Dim := ⟨mul⟩
instance : Div Dim := ⟨div⟩
instance : One Dim := ⟨one⟩

/-- Length `L`. -/
def length : Dim := ⟨1, 0, 0⟩
/-- Mass `M`. -/
def mass : Dim := ⟨0, 1, 0⟩
/-- Time `T`. -/
def time : Dim := ⟨0, 0, 1⟩
/-- Area `L²`. -/
def area : Dim := ⟨2, 0, 0⟩
/-- Velocity `L T⁻¹`. -/
def velocity : Dim := ⟨1, 0, -1⟩
/-- Force `M L T⁻²` (newton). -/
def force : Dim := ⟨1, 1, -2⟩
/-- Axial / spring stiffness `M T⁻²` (N/m). -/
def stiffness : Dim := ⟨0, 1, -2⟩
/-- Moment / torque `M L² T⁻²` (N·m). -/
def moment : Dim := ⟨2, 1, -2⟩
/-- Stress / pressure `M L⁻¹ T⁻²` (Pa). -/
def stress : Dim := ⟨-1, 1, -2⟩

@[simp] theorem mul_def (a b : Dim) : a * b = ⟨a.L + b.L, a.M + b.M, a.T + b.T⟩ := rfl
@[simp] theorem div_def (a b : Dim) : a / b = ⟨a.L - b.L, a.M - b.M, a.T - b.T⟩ := rfl

/-- Dimension multiplication is commutative. -/
theorem mul_comm (a b : Dim) : a * b = b * a := by
  simp only [mul_def, Int.add_comm]

/-- Dimension multiplication is associative. -/
theorem mul_assoc (a b c : Dim) : a * b * c = a * (b * c) := by
  simp only [mul_def, Int.add_assoc]

/-- `1` is a left identity for dimension multiplication. -/
theorem one_mul (a : Dim) : 1 * a = a := by
  show Dim.mul one a = a
  cases a; simp [Dim.mul, one]

/-- Dividing a dimension by itself gives the dimensionless dimension. -/
theorem div_self (a : Dim) : a / a = 1 := by
  show Dim.div a a = one
  simp [Dim.div, one, Int.sub_self]

/-- Hooke's law is dimensionally consistent: stiffness × length = force. -/
theorem stiffness_mul_length : stiffness * length = force := by decide

/-- Force × length = moment. -/
theorem force_mul_length : force * length = moment := by decide

/-- Force / area = stress. -/
theorem force_div_area : force / area = stress := by decide

/-- Second moment of area `I` (bending, buckling): `L⁴`. -/
def secondMoment : Dim := ⟨4, 0, 0⟩

/-- The Euler load `π² E I / L²` is a force (`π²` is dimensionless). -/
theorem euler_load : stress * secondMoment / (length * length) = force := by decide

/-- Stress times area is a force (`N = σ A`). -/
theorem stress_mul_area : stress * area = force := by decide

end Dim

/-- A value of carrier `α` carrying the physical dimension `d` in its type. -/
structure Quantity (d : Dim) (α : Type) where
  /-- The underlying numerical value (in coherent SI units). -/
  val : α
  deriving DecidableEq, Repr

namespace Quantity

variable {α : Type} {d d₁ d₂ : Dim}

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
structure MeasureUnit (d : Dim) (α : Type) where
  /-- Display symbol, e.g. `"mm"`. -/
  symbol : String
  /-- Multiplicative factor converting a value in this unit to SI. -/
  toSI : α

namespace MeasureUnit

variable {α : Type} {d : Dim}

/-- Interpret a raw number expressed in unit `u` as an SI quantity. -/
def ofUnit [Mul α] (u : MeasureUnit d α) (x : α) : Quantity d α := ⟨x * u.toSI⟩

/-- Express an SI quantity in unit `u`. -/
def toUnit [Div α] (u : MeasureUnit d α) (q : Quantity d α) : α := q.val / u.toSI

end MeasureUnit

end EngFacts
