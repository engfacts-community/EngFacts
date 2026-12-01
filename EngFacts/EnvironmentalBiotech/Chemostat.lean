/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Saturation

/-!
# Chemostat with Monod kinetics: steady state and washout

A continuous stirred bioreactor (chemostat, or an activated-sludge tank
without recycle) is fed at dilution rate `D` with substrate (pollutant)
concentration `S_in`. Biomass `X` grows on substrate `S` at the Monod rate
`μ(S) = μ_max S / (K_s + S)` with yield `Y`:

`dS/dt = D (S_in − S) − μ(S) X / Y`,   `dX/dt = (μ(S) − D) X`.

Besides the washout state `(S_in, 0)`, there is a state with biomass,
`S* = K_s D / (μ_max − D)`, `X* = Y (S_in − S*)`, and `X* > 0` exactly when
`D < μ(S_in)`: feeding faster than the organisms can grow on the incoming
substrate washes them out.

## Main definitions

* `Chemostat`: parameters; `Chemostat.dS`, `Chemostat.dX`: right-hand sides.
* `Chemostat.sStar`, `Chemostat.xStar`: the steady state with biomass.

## Main statements

* `Chemostat.washout_steady`: `(S_in, 0)` is a steady state.
* `Chemostat.star_steady`: `(S*, X*)` is a steady state.
* `Chemostat.xStar_pos_iff`: `X* > 0 ↔ D < μ(S_in)` (no washout).

## Implementation notes

Stability of the steady states, maintenance, decay and recycle are not
covered. The Monod function is `EngFacts.saturation` (`Core.Saturation`).

## References

* [J. Monod, *The growth of bacterial cultures*][monod1949]
* [H. L. Smith and P. Waltman, *The Theory of the Chemostat*][smith1995]

## Tags

chemostat, Monod kinetics, washout, biological treatment
-/

namespace EngFacts

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Parameters of a chemostat with Monod kinetics. -/
structure Chemostat (F : Type) where
  /-- Maximum specific growth rate. -/
  muMax : F
  /-- Half-saturation constant. -/
  Ks : F
  /-- Yield (biomass per substrate). -/
  Y : F
  /-- Dilution rate (flow / volume). -/
  D : F
  /-- Feed substrate concentration. -/
  Sin : F

namespace Chemostat

variable (c : Chemostat F)

/-- Specific growth rate `μ(S)`. -/
def mu (S : F) : F := saturation c.muMax c.Ks S

/-- Substrate balance `D (S_in − S) − μ(S) X / Y`. -/
def dS (S X : F) : F := c.D * (c.Sin - S) - c.mu S * X / c.Y

/-- Biomass balance `(μ(S) − D) X`. -/
def dX (S X : F) : F := (c.mu S - c.D) * X

/-- Substrate at the steady state with biomass, `K_s D / (μ_max − D)`. -/
def sStar : F := c.Ks * c.D / (c.muMax - c.D)

/-- Biomass at the steady state with biomass, `Y (S_in − S*)`. -/
def xStar : F := c.Y * (c.Sin - c.sStar)

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **Washout** is always a steady state. -/
theorem washout_steady : c.dS c.Sin 0 = 0 ∧ c.dX c.Sin 0 = 0 := by
  simp [dS, dX]

variable {c}

/-- At `S*` the organisms grow exactly at the dilution rate. -/
theorem mu_sStar (hK : 0 < c.Ks) (hD : 0 ≤ c.D) (hDm : c.D < c.muMax) : c.mu c.sStar = c.D :=
  saturation_inverse hK hD hDm

/-- `(S*, X*)` is a steady state. -/
theorem star_steady (hK : 0 < c.Ks) (hD : 0 ≤ c.D) (hDm : c.D < c.muMax) (hY : c.Y ≠ 0) :
    c.dS c.sStar c.xStar = 0 ∧ c.dX c.sStar c.xStar = 0 := by
  have hm := mu_sStar hK hD hDm
  refine ⟨?_, ?_⟩
  · simp only [dS, xStar, hm]
    field_simp
    ring
  · simp [dX, hm]

/-- **No washout iff the organisms outgrow the flow**: `X* > 0` exactly when
`D < μ(S_in)` (for a positive yield and feed). -/
theorem xStar_pos_iff (hK : 0 < c.Ks) (hD : 0 ≤ c.D) (hDm : c.D < c.muMax) (hY : 0 < c.Y)
    (hS : 0 ≤ c.Sin) : 0 < c.xStar ↔ c.D < c.mu c.Sin := by
  have hs0 : 0 ≤ c.sStar := by
    unfold sStar
    exact div_nonneg (mul_nonneg hK.le hD) (by linarith)
  rw [← mu_sStar hK hD hDm]
  unfold mu
  rw [saturation_lt_saturation_iff (by linarith) hK hs0 hS]
  unfold xStar
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hY (by linarith)

end Chemostat

end EngFacts
