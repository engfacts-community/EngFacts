/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import EngFacts.Core.FlowNetwork

/-!
# DC power flow

The DC approximation of AC power flow, used in transmission planning,
security analysis and electricity markets: voltage magnitudes are taken as
`1` p.u., resistances and angle differences as small, so the active power on
line `e = (u, v)` with susceptance `b e > 0` is

`f e = b e · (θ u − θ v)`,

and Kirchhoff's current law holds at every bus: the net power leaving a bus
through its lines equals its injection (generation minus load). One **slack**
bus has angle `0` and takes whatever injection balances the system.

The model is linear, so states are checked **exactly** over `ℚ`.

## Main definitions

* `DCGrid n K`: lines, susceptances, thermal limits, slack bus, injections.
* `DCGrid.State`: bus angles; `State.flow`, `State.slackInjection`.
* `DCGrid.State.Valid` (power flow solution) and `State.WithinLimits`
  (every line within its thermal limit), both decidable over `ℚ`.
* Contingencies: `State.flowWithout k` (line `k` out of service),
  `State.ValidWithout k`, `State.WithinLimitsWithout k F`, and
  `DCGrid.N1Secure`: the base case is valid and within normal limits, and
  for **every** single line outage there is a valid post-contingency state
  within the emergency limits (decidable over `ℚ`).
* Generator outages: `DCGrid.Generator` (bus, output, participation factor,
  capacity); `DCGrid.postOutput` and `DCGrid.redispatch`: when generator `k`
  trips, the others pick up its output in proportion to their participation
  factors; `State.ValidFor P` (power flow with injections `P`);
  `DCGrid.GenSecure`: after every single generator outage, a valid power
  flow with the redispatched injections, every line within its emergency
  limit and every remaining generator within its capacity.

## Main statements

* `State.Valid.slack_balance`: the slack injection is minus the sum of the
  other injections (generation equals load in the lossless model).
* `State.Valid.angle_power`: `Σᵢ θ i · P i = Σₑ (f e)² / b e`, hence `≥ 0`
  (`State.Valid.angle_power_nonneg`), Tellegen's theorem for the DC model.
* `slack_balance_of`: the same balance for any flow pattern satisfying
  Kirchhoff's law at the other buses; hence
  `State.ValidWithout.slack_balance` after an outage.
* `N1Secure.post_within_limits`: after the outage of any line `k`, every
  remaining line carries at most its emergency limit.
* `sum_redispatch`: redispatch preserves the total injection (the lost
  output is exactly replaced); `GenSecure.within_limits`,
  `GenSecure.within_capacity`.

## Implementation notes

Scope: the DC approximation itself (no losses, no reactive power, no voltage
magnitudes, no AC feasibility), steady state. Contingencies are single line
outages with unchanged injections, and single generator outages with
redispatch by participation factors (no N−2, no ramping limits, no
protection or dynamic behaviour). The base injections are taken as given;
their consistency with the generator outputs is the producer's responsibility
(the redispatch is defined relative to them). An outage that islands part of the grid has no valid
post-contingency state, so such a grid is never certified N−1 secure.
Per-unit values must be coherent.

## References

* [B. Stott, J. Jardim and O. Alsaç, *DC power flow revisited*][stott2009dc]

## Tags

power flow, DC approximation, transmission grid, Kirchhoff, line limits
-/

open Finset

namespace EngFacts

/-- A transmission grid in the DC approximation (see the module docstring). -/
structure DCGrid (n : ℕ) (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  /-- Lines; `e = (u, v)` with flow positive from `u` to `v`. -/
  graph : FinGraph n
  /-- Line susceptances (p.u.). -/
  susceptance : Fin graph.numEdges → K
  /-- Susceptances are positive. -/
  susceptance_pos : ∀ j, 0 < susceptance j
  /-- Thermal limit of each line (p.u.). -/
  limit : Fin graph.numEdges → K
  /-- The slack (reference) bus. -/
  slack : Fin n
  /-- Injection (generation minus load) at every bus; ignored at the slack. -/
  injection : Fin n → K

namespace DCGrid

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : DCGrid n K}

/-- A DC power flow state: the bus voltage angles (radians). -/
structure State (G : DCGrid n K) where
  /-- Voltage angle at each bus. -/
  angle : Fin n → K

namespace State

/-- Active power on line `j`: `b (θ u − θ v)`. -/
def flow (S : G.State) (j : Fin G.graph.numEdges) : K :=
  G.susceptance j * (S.angle (G.graph.edge j).u - S.angle (G.graph.edge j).v)

/-- Power injected at the slack bus: what leaves it through its lines. -/
def slackInjection (S : G.State) : K := G.graph.netOutflow S.flow G.slack

/-- Injections with the slack bus taking `slackInjection`. -/
def injections (S : G.State) (i : Fin n) : K :=
  if i = G.slack then S.slackInjection else G.injection i

/-- A DC power flow solution: slack angle `0` and Kirchhoff's current law at
every other bus. -/
def Valid (S : G.State) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflow S.flow i = G.injection i

/-- Every line within its thermal limit. -/
def WithinLimits (S : G.State) : Prop := ∀ j, |S.flow j| ≤ G.limit j

instance [DecidableEq K] (S : G.State) : Decidable S.Valid := by
  unfold Valid; infer_instance

instance (S : G.State) : Decidable S.WithinLimits := by
  unfold WithinLimits; infer_instance

variable {S : G.State}

/-- A valid state conserves power at every bus. -/
theorem Valid.conserves (h : S.Valid) : G.graph.Conserves S.flow S.injections := by
  intro i
  unfold injections
  by_cases hi : i = G.slack
  · subst hi; simp [slackInjection]
  · simp [hi, h.2 i hi]

/-- **Balance**: the slack injection is minus the sum of all other
injections (generation equals load in the lossless model). -/
theorem Valid.slack_balance (h : S.Valid) :
    S.slackInjection = -∑ i ∈ univ.erase G.slack, G.injection i := by
  have hs := h.conserves.sum_eq_zero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.slack)] at hs
  have : ∑ i ∈ univ.erase G.slack, S.injections i = ∑ i ∈ univ.erase G.slack, G.injection i :=
    Finset.sum_congr rfl fun i hi => by simp [injections, Finset.ne_of_mem_erase hi]
  rw [this] at hs
  have h0 : S.injections G.slack = S.slackInjection := by simp [injections]
  rw [h0] at hs
  linarith

/-- **Tellegen for the DC model**: `Σᵢ θ i · P i = Σₑ (f e)² / b e`. -/
theorem Valid.angle_power (h : S.Valid) :
    ∑ i, S.angle i * S.injections i = ∑ j, S.flow j ^ 2 / G.susceptance j := by
  rw [← h.conserves.tellegen S.angle]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb := (G.susceptance_pos j).ne'
  unfold flow
  field_simp

/-- The angle-weighted injections are nonnegative. -/
theorem Valid.angle_power_nonneg (h : S.Valid) : 0 ≤ ∑ i, S.angle i * S.injections i := by
  rw [h.angle_power]
  exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (G.susceptance_pos j).le

/-- **Balance for any flow pattern**: if `q` satisfies Kirchhoff's law at
every bus except the slack, the slack injection is minus the sum of the
others. -/
theorem slack_balance_of {q : Fin G.graph.numEdges → K}
    (h : ∀ i, i ≠ G.slack → G.graph.netOutflow q i = G.injection i) :
    G.graph.netOutflow q G.slack = -∑ i ∈ univ.erase G.slack, G.injection i := by
  have hs := G.graph.sum_netOutflow q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.slack)] at hs
  have : ∑ i ∈ univ.erase G.slack, G.graph.netOutflow q i =
      ∑ i ∈ univ.erase G.slack, G.injection i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi)
  rw [this] at hs
  linarith

/-- Line flows with line `k` out of service. -/
def flowWithout (S : G.State) (k j : Fin G.graph.numEdges) : K :=
  if j = k then 0 else S.flow j

/-- A post-contingency DC power flow solution with line `k` out of service. -/
def ValidWithout (S : G.State) (k : Fin G.graph.numEdges) : Prop :=
  S.angle G.slack = 0 ∧
    ∀ i, i ≠ G.slack → G.graph.netOutflow (S.flowWithout k) i = G.injection i

/-- After the outage of line `k`, every remaining line is within `F`. -/
def WithinLimitsWithout (S : G.State) (k : Fin G.graph.numEdges)
    (F : Fin G.graph.numEdges → K) : Prop :=
  ∀ j, j ≠ k → |S.flow j| ≤ F j

instance [DecidableEq K] (S : G.State) (k : Fin G.graph.numEdges) :
    Decidable (S.ValidWithout k) := by
  unfold ValidWithout; infer_instance

instance (S : G.State) (k : Fin G.graph.numEdges) (F : Fin G.graph.numEdges → K) :
    Decidable (S.WithinLimitsWithout k F) := by
  unfold WithinLimitsWithout; infer_instance

/-- After an outage the slack generator still balances the other injections. -/
theorem ValidWithout.slack_balance {k : Fin G.graph.numEdges} (h : S.ValidWithout k) :
    G.graph.netOutflow (S.flowWithout k) G.slack =
      -∑ i ∈ univ.erase G.slack, G.injection i :=
  slack_balance_of h.2

end State

/-- **N−1 security** with emergency limits `F`: the base case is a valid power
flow within the normal limits, and for every single line outage `k` the
state `post k` is a valid post-contingency power flow within `F`. -/
def N1Secure (G : DCGrid n K) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → K) : Prop :=
  base.Valid ∧ base.WithinLimits ∧
    ∀ k, (post k).ValidWithout k ∧ (post k).WithinLimitsWithout k F

instance [DecidableEq K] (G : DCGrid n K) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → K) : Decidable (G.N1Secure base post F) := by
  unfold N1Secure; infer_instance

/-- In an N−1 secure grid, after the outage of any line `k`, every remaining
line carries at most its emergency limit. -/
theorem N1Secure.post_within_limits {base : G.State} {post : Fin G.graph.numEdges → G.State}
    {F : Fin G.graph.numEdges → K} (h : G.N1Secure base post F) (k j : Fin G.graph.numEdges)
    (hj : j ≠ k) : |(post k).flow j| ≤ F j :=
  (h.2.2 k).2 j hj

/-! ### Generator outages and redispatch -/

/-- A generator: bus, output, participation factor for redispatch, capacity. -/
structure Generator (n : ℕ) (K : Type) where
  /-- Bus of the generator. -/
  bus : Fin n
  /-- Output in the base case (p.u.). -/
  output : K
  /-- Participation factor `α ≥ 0` in redispatch. -/
  participation : K
  /-- Maximum output (p.u.). -/
  capacity : K

variable {g : ℕ} (gens : Fin g → Generator n K)

/-- Sum of the participation factors of the generators other than `k`. -/
def shareDen (k : Fin g) : K := ∑ j, if j = k then 0 else (gens j).participation

/-- Output of generator `j` after generator `k` trips: `0` for `k`; otherwise
the base output plus its share `α j / Σ_{l ≠ k} α l` of the lost output. -/
def postOutput (k j : Fin g) : K :=
  if j = k then 0
  else (gens j).output + (gens j).participation * ((gens k).output / shareDen gens k)

/-- Injections after the outage of generator `k`: each bus changes by the
change of output of its generators. -/
def redispatch (G : DCGrid n K) (k : Fin g) (i : Fin n) : K :=
  G.injection i + ∑ j, if (gens j).bus = i then postOutput gens k j - (gens j).output else 0

/-- **The lost output is exactly replaced**: if the other generators have
positive total participation, redispatch preserves the total injection. -/
theorem sum_redispatch (G : DCGrid n K) (k : Fin g) (hk : shareDen gens k ≠ 0) :
    ∑ i, redispatch gens G k i = ∑ i, G.injection i := by
  simp only [redispatch, Finset.sum_add_distrib, add_eq_left]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  set c := (gens k).output / shareDen gens k
  have hpt : ∀ j, postOutput gens k j - (gens j).output =
      (if j = k then -(gens k).output else 0) +
        (if j = k then 0 else (gens j).participation * c) := by
    intro j
    by_cases h : j = k
    · subst h; simp [postOutput]
    · simp [postOutput, h, c]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hsum : ∑ j, (if j = k then (0 : K) else (gens j).participation * c) = (gens k).output := by
    have : ∑ j, (if j = k then (0 : K) else (gens j).participation * c) = shareDen gens k * c := by
      rw [shareDen, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this]
    simp only [c]
    field_simp
  simp only [Finset.mem_univ, ite_true, hsum]
  ring

namespace State

/-- A power flow solution for the injections `P` (slack angle `0`, Kirchhoff's
law at every other bus). -/
def ValidFor (S : G.State) (P : Fin n → K) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflow S.flow i = P i

instance [DecidableEq K] (S : G.State) (P : Fin n → K) : Decidable (S.ValidFor P) := by
  unfold ValidFor; infer_instance

end State

/-- **Generator N−1 security**: after the outage of any generator `k`, the
state `post k` is a valid power flow for the redispatched injections, every
line is within its emergency limit `F`, and every remaining generator is
within its capacity. -/
def GenSecure (G : DCGrid n K) (post : Fin g → G.State) (F : Fin G.graph.numEdges → K) :
    Prop :=
  ∀ k, (post k).ValidFor (redispatch gens G k) ∧ (∀ j, |(post k).flow j| ≤ F j) ∧
    ∀ j, j ≠ k → postOutput gens k j ≤ (gens j).capacity

instance [DecidableEq K] (post : Fin g → G.State) (F : Fin G.graph.numEdges → K) :
    Decidable (G.GenSecure gens post F) := by
  unfold GenSecure; infer_instance

variable {gens}

/-- After any generator outage, every line is within its emergency limit. -/
theorem GenSecure.within_limits {post : Fin g → G.State} {F : Fin G.graph.numEdges → K}
    (h : G.GenSecure gens post F) (k : Fin g) (j : Fin G.graph.numEdges) :
    |(post k).flow j| ≤ F j :=
  (h k).2.1 j

/-- After any generator outage, every remaining generator is within capacity. -/
theorem GenSecure.within_capacity {post : Fin g → G.State} {F : Fin G.graph.numEdges → K}
    (h : G.GenSecure gens post F) (k j : Fin g) (hj : j ≠ k) :
    postOutput gens k j ≤ (gens j).capacity :=
  (h k).2.2 j hj

end DCGrid

end EngFacts
