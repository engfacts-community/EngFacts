# Architecture

## Dependency graph

Module paths below are relative to `Englib/`; see
[organization.md](organization.md) for the layout and its rules.

```
Core (foundations, FORD 1.1 / 1.3)
  Compliance (Init)   Units (Physlib)   Bounds   Graph (Init) ── FlowNetwork   Potential   Saturation   Reliability
  QuadForm ── QuadForm.Deriv
  Dynamics: StateSpace ── Stability ── Lyapunov.{Discrete, Continuous, Disturbance}
                │                │                              │
Domains (FORD fields; each imports Core and its own modules only)
  Civil (2.1)        Truss.{Mesh, Boundary, Equilibrium, Statics, Determinacy, Assembly,
                     Strength};  Beam.{Bending, Section, Buckling, Design};
                     Frame.Equilibrium;  Geotech.{EarthPressure, Seepage, Footing, Consolidation};  Building.HeatLoss;  Concrete.Section;  Cable.Cable;  Plate.Circular;  Seismic.Storeys;
                     Hydrology.Reservoir;  Traffic.Flow;
                     Steel.EN1993Compression;  Hydraulic.{PipeNetwork, OpenChannel}
  Electrical (2.2)   Power.{DCPowerFlow, ThreePhase, Line, Storage, ACGrid};  Machines.{DCMotor, Transformer};  Electronics.{Diode, Amplifier, Filter, Logic};  Signal.Digital;  Control.{Feedback, Delay, Drift, PID, Kalman};
                     Circuits.{Network, Waveform, Transient}
  Mechanical (2.3)   Statics.Wrench;  Nuclear.{KEff, Validation, Plant, SteamGenerator, ...};  Fluid.{Pipe, Turbulent, Pump, Gas};  Strength.{PlaneStress, Shaft};  Wind.Betz;
                     Thermal.{HeatCycle, HeatExchanger, Refrigeration, Engine, Conduction};  Machine.{Parts, Spring, Group, Bearing};
                     Aerospace.Flight;  Marine.Floating;  Robotics.Arm;  Pressure.ThinVessel;
                     Vibration.{Linear, Forced, Decay}
  Chemical (2.4) {Stoichiometry, Reactor, HotReactor, Flash, Equilibrium, Distillation}   Materials (2.5) {Composites, Elasticity, Fatigue, Fracture}   Medical (2.6) {Pharmacokinetics, Dosing, BloodFlow, Imaging}
  Environmental (2.7) {Treatment, River}   EnvironmentalBiotech (2.8) Chemostat ◄── Core.Saturation
  IndustrialBiotech (2.9) {EnzymeKinetics, Growth} ◄── Core.Saturation   Nanotechnology (2.10) SizeEffects
  Other (2.11)       Food.ThermalProcessing;  Industrial.{Schedule, Queue, Quality, Maintenance}
  Economics (5.2)    {DiscountedCashFlow, Loan}

Cert (mirrors the tree above)
  Basic ── Core.Dynamics.Lyapunov, Civil.Truss.{Equilibrium, Design, Stability},
           Civil.Beam.Design, Civil.Frame.Equilibrium, Materials.Fatigue,
           Civil.Hydraulic.PipeNetwork, Electrical.Power.DCPowerFlow,
           Electrical.Circuits.Network,
           Mechanical.Statics.Equilibrium, Mechanical.Vibration.{Frequency, Forced, Decay},
           Mechanical.Fluid.{Pump, Turbulent}, Chemical.Flash, Civil.Building.HeatLoss,
           Civil.Geotech.Footing, Electrical.Control.Drift, Electrical.Power.Storage, Mechanical.Thermal.HeatExchanger,
           Economics.CashFlow

CheckCert.lean (run by scripts/englib-check) imports all Cert.* checkers.
```

The layering is checked in CI by `scripts/check_layers.py`.

`Core.Units` depends only on the dimensions of Physlib, and `Core.Graph` only on Lean core, so they build in
seconds. Other modules import the **specific** Mathlib files they need,
never `import Mathlib`.

## Kinds of claim

Engineering builds on mathematics and physics but is not reducible to them.
Englib keeps three kinds of claim apart, and never turns one into another
without a theorem:

| Claim | Example | What it rests on |
|---|---|---|
| mathematical | a balanced flow conserves mass | Lean |
| about a model | the axial force is below Euler's formula | Lean, and the model being suitable |
| compliance | the case meets clause X of law Y, edition Z | Lean, a faithful transcription, true data, evidence |

In some domains the third kind is the one that counts (`Core.Compliance`).

## Design principles

1. **Types carry the invariants.** Node indices are `Fin n`; edges carry
   `u ≠ v`; meshes carry non-degeneracy; boundaries carry non-emptiness and
   attachment; interconnections share index types so dimensions must match.
2. **Prop for specification, Bool for checking, soundness linking them.**
   Every Bool checker (`connectedFromB`, `checkB`, `checkJson`) has a
   theorem that `true` implies the `Prop`. For finite decidable properties
   the checker *is* `decide`, so soundness is `of_decide_eq_true`.
3. **Exact first.** Equilibrium uses the force-density formulation, which
   is polynomial in the data (no square roots), so it holds over any
   commutative ring and is exactly checkable on rationals.
4. **Generic over the carrier.** `StateSpace R σ ι ο` works over any
   `CommRing` and any `Fintype` index types: `ℤ` for kernel computation,
   `ℚ` for certificates, `ℝ` for analysis (`ContLTI`).
5. **Smart constructors for external data.** `Edge.mk?`, `Mesh.mk?`,
   `Boundary.mk?` return `Option` and discharge proof fields by decision
   procedures; `Mesh.ofDecide` does the same at compile time.

## Certificate flow

```
imperative solver ──► cert.json ──► Cert.verifyJson ──► VerifiedTruss { ..., valid : sol.Valid }
                                        │                        │
                                   Except String           theorems apply
                                   diagnostics             (force_balance, ...)
```

`scripts/englib-check` runs `CheckCert.lean` in the Lean interpreter
against the prebuilt `.olean` files (about 1.4–1.6 s per call on a GitHub-hosted
runner, depending on its CPU; dominated by loading the environment, so pass many certificates per
call; slower on older or busy machines).

For a kernel-level guarantee on a specific design, state
`theorem my_design_valid : mySol.Valid := by decide +kernel` over typed data
(see `Tests/Smoke.lean`). A code generator that emits such a Lean file from
a certificate is on the roadmap.
