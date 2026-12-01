/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Reaction stoichiometry: element and mass balance

A chemical reaction is described by the composition of its species (how many
atoms of each element one molecule of each species contains) and by its
stoichiometric coefficients `ν` (negative for reactants, positive for
products). The reaction is **balanced** when every element is conserved,
`Σₛ cₑₛ νₛ = 0` for each element `e`; for example
`CH₄ + 2 O₂ → CO₂ + 2 H₂O` has `ν = (−1, −2, 1, 2)`.

## Main definitions

* `Reaction E S`: composition matrix (elements `E` × species `S`, integers)
  and stoichiometric coefficients.
* `Reaction.Balanced`: element balance (decidable).
* `Reaction.molarMass m s`: molar mass of species `s` from the atomic masses
  `m`.

## Main statements

* `Reaction.Balanced.mass_conserved`: a balanced reaction conserves mass,
  `Σₛ νₛ Mₛ = 0`, whatever the atomic masses.
* `Reaction.Balanced.elements_conserved`: species amounts that change along
  the reaction, `n = n₀ + ξ ν` (extent of reaction `ξ`), leave the amount of
  every element unchanged.

## Implementation notes

Elements and species are finite types; the balance is checked exactly over
`ℤ` by `decide`. Thermochemistry (heats of reaction), equilibrium and kinetics
are not covered.

## References

* [H. S. Fogler, *Elements of Chemical Reaction Engineering*][fogler2016]

## Tags

stoichiometry, element balance, conservation of mass, extent of reaction
-/

open Matrix Finset

namespace EngFacts

/-- A chemical reaction: atoms of each element (`E`) in one molecule of each
species (`S`), and the stoichiometric coefficient of each species (negative
for reactants, positive for products). -/
structure Reaction (E S : Type) where
  /-- `composition e s`: atoms of element `e` in one molecule of species `s`. -/
  composition : Matrix E S ℤ
  /-- Stoichiometric coefficients. -/
  nu : S → ℤ

namespace Reaction

variable {E S : Type} [Fintype S] (r : Reaction E S)

/-- **Element balance**: every element appears in equal amounts on both sides. -/
def Balanced : Prop := r.composition *ᵥ r.nu = 0

instance [Fintype E] : Decidable r.Balanced := inferInstanceAs (Decidable (_ = _))

/-- Molar mass of species `s` from the atomic (molar) masses `m` of the
elements. -/
def molarMass [Fintype E] {R : Type} [CommRing R] (m : E → R) (s : S) : R :=
  ∑ e, (r.composition e s : R) * m e

variable {r}

/-- The balance of a single element, cast to any commutative ring. -/
theorem Balanced.element {R : Type} [CommRing R] (h : r.Balanced) (e : E) :
    ∑ s, (r.composition e s : R) * (r.nu s : R) = 0 := by
  have := congrFun h e
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  have := congrArg (Int.cast : ℤ → R) this
  push_cast at this
  exact this

/-- **Conservation of mass**: in a balanced reaction the reactants and the
products have the same mass, `Σₛ νₛ Mₛ = 0`, whatever the atomic masses. -/
theorem Balanced.mass_conserved [Fintype E] {R : Type} [CommRing R] (h : r.Balanced) (m : E → R) :
    ∑ s, (r.nu s : R) * r.molarMass m s = 0 := by
  simp only [molarMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  calc ∑ s, (r.nu s : R) * ((r.composition e s : R) * m e)
      = (∑ s, (r.composition e s : R) * (r.nu s : R)) * m e := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
    _ = 0 := by rw [h.element e, zero_mul]

/-- **Element amounts are invariant** along a balanced reaction: with species
amounts `n₀ + ξ ν` (extent of reaction `ξ`), the amount of every element is
that of `n₀`. -/
theorem Balanced.elements_conserved {R : Type} [CommRing R] (h : r.Balanced) (n₀ : S → R)
    (ξ : R) (e : E) :
    ∑ s, (r.composition e s : R) * (n₀ s + ξ * r.nu s) = ∑ s, (r.composition e s : R) * n₀ s := by
  have h0 := h.element (R := R) e
  calc ∑ s, (r.composition e s : R) * (n₀ s + ξ * r.nu s)
      = ∑ s, (r.composition e s : R) * n₀ s +
          ξ * ∑ s, (r.composition e s : R) * (r.nu s : R) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [h0, mul_zero, add_zero]

end Reaction

end EngFacts
