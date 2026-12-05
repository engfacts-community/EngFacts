/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Aerospace.StallSpeed
import Englib.Cert.Aerospace.ThinWall
import Englib.Cert.Aerospace.WeightBalance
import Englib.Cert.Automotive.Braking
import Englib.Cert.Automotive.Following
import Englib.Cert.Automotive.Grade
import Englib.Cert.Biomedical.Dosing
import Englib.Cert.Biomedical.Ramp
import Englib.Cert.Biomedical.ScaffoldOxygen
import Englib.Cert.Building.Clash
import Englib.Cert.Building.HeatLoss
import Englib.Cert.Building.Quantities
import Englib.Cert.Building.Reverberation
import Englib.Cert.Chemical.Distillation
import Englib.Cert.Chemical.Equilibrium
import Englib.Cert.Chemical.Flash
import Englib.Cert.Civil.Beam.Design
import Englib.Cert.Civil.Cable.Cable
import Englib.Cert.Civil.Concrete.Section
import Englib.Cert.Civil.Frame.Equilibrium
import Englib.Cert.Civil.Geotech.EarthPressure
import Englib.Cert.Civil.Geotech.Footing
import Englib.Cert.Civil.Hydraulic.PipeNetwork
import Englib.Cert.Civil.Seismic.Storeys
import Englib.Cert.Civil.Timber.Joist
import Englib.Cert.Civil.Truss.Design
import Englib.Cert.Civil.Truss.Stability
import Englib.Cert.Communications.ErlangB
import Englib.Cert.Communications.FibreLink
import Englib.Cert.Communications.Routing
import Englib.Cert.Control.Drift
import Englib.Cert.Control.MotionProfile
import Englib.Cert.Control.PID
import Englib.Cert.Core.Buckling
import Englib.Cert.Core.Combinations
import Englib.Cert.Core.Dynamics.Lyapunov
import Englib.Cert.Core.LinearProgram
import Englib.Cert.Core.LinearSystem
import Englib.Cert.Core.PlasticCollapse
import Englib.Cert.Core.PotentialNetwork
import Englib.Cert.Core.Robust
import Englib.Cert.Core.Root
import Englib.Cert.Core.Trajectory
import Englib.Cert.Core.SteamBalance
import Englib.Cert.Core.Uncertainty
import Englib.Cert.Core.Water
import Englib.Cert.Core.WetSteam
import Englib.Cert.Electrical.Cable.VoltageDrop
import Englib.Cert.Electrical.Circuits.Network
import Englib.Cert.Electrical.Power.ACGrid
import Englib.Cert.Electrical.Power.DCPowerFlow
import Englib.Cert.Electrical.Power.Photovoltaic
import Englib.Cert.Electrical.Power.Storage
import Englib.Cert.Electronics.Amplifier
import Englib.Cert.Electronics.Divider
import Englib.Cert.Electronics.Logic
import Englib.Cert.Environmental.HazardQuotient
import Englib.Cert.Environmental.Recycling
import Englib.Cert.Environmental.Runoff
import Englib.Cert.EnvironmentalBiotech.Biogas
import Englib.Cert.EnvironmentalBiotech.Bioremediation
import Englib.Cert.EnvironmentalBiotech.Compost
import Englib.Cert.Finance.BreakEven
import Englib.Cert.Finance.CashFlow
import Englib.Cert.Finance.Loan
import Englib.Cert.FluidThermal.Fluid.Pump
import Englib.Cert.FluidThermal.Fluid.Turbulent
import Englib.Cert.FluidThermal.Heat.HeatExchanger
import Englib.Cert.Geomatic.Contour
import Englib.Cert.Geomatic.Shoelace
import Englib.Cert.Geomatic.Traverse
import Englib.Cert.IndustrialBiotech.Aeration
import Englib.Cert.IndustrialBiotech.PCR
import Englib.Cert.IndustrialBiotech.Sterilization
import Englib.Cert.Manufacturing.Quality
import Englib.Cert.Manufacturing.Queue
import Englib.Cert.Manufacturing.Schedule
import Englib.Cert.Maritime.Deadweight
import Englib.Cert.Maritime.Floating
import Englib.Cert.Maritime.FreshWater
import Englib.Cert.Materials.Fatigue
import Englib.Cert.Materials.Fracture
import Englib.Cert.Materials.ThermalShock
import Englib.Cert.Mechanical.Machine.Bearing
import Englib.Cert.Mechanical.Machine.Group
import Englib.Cert.Mechanical.Machine.Spring
import Englib.Cert.Mechanical.Pressure.ThinVessel
import Englib.Cert.Mechanical.Statics.Equilibrium
import Englib.Cert.Mechanical.Vibration.Decay
import Englib.Cert.Mechanical.Vibration.Forced
import Englib.Cert.Mechanical.Vibration.Frequency
import Englib.Cert.Nanotechnology.AtomicLayer
import Englib.Cert.Nanotechnology.Bragg
import Englib.Cert.Nanotechnology.Landauer
import Englib.Cert.OtherEngineering.Conveyor
import Englib.Cert.OtherEngineering.Irrigation
import Englib.Cert.OtherEngineering.Sprayer
import Englib.Cert.Practice.Contingency
import Englib.Cert.Practice.Margin
import Englib.Cert.Practice.Risk
import Englib.Cert.Resources.Nuclear.Containment
import Englib.Cert.Resources.Nuclear.CoreCooling
import Englib.Cert.Resources.Nuclear.KEff
import Englib.Cert.Resources.Nuclear.PressureEquipment
import Englib.Cert.Resources.Nuclear.SteamGenerator
import Englib.Cert.Resources.Nuclear.Validation
import Englib.Cert.Resources.Nuclear.WorkerDose

/-!
# `englib-check`: command-line certificate checker

Run through the wrapper (no native build of Mathlib required):

```
scripts/englib-check [--json] CERT.json [CERT.json ...]
```

Twenty certificate kinds are recognised by the `kind` field:
`truss-equilibrium` (the default when `kind` is absent), `truss-design`
(equilibrium plus member strength and buckling, see
`Englib/Cert/Civil/Truss/Design.lean`), `truss-stability`
(see `Englib/Cert/Civil/Truss/Stability.lean`), `dlti-lyapunov` and
`ctlti-lyapunov` (see `Englib/Cert/Core/Dynamics/Lyapunov.lean`), and
`pipe-network` (see `Englib/Cert/Civil/Hydraulic/`), `dc-power-flow` (see
`Englib/Cert/Electrical/Power/`), `vibration-frequency`, `forced-vibration`,
`vibration-decay`, `static-equilibrium`, `k-eff-bounds`,
`k-eff-validation`, `core-cooling`, `steam-generator`, `containment`,
`nuclear-steel`, `main-circuit`, `pump`, `pipe-loss`,
`drift`, `footing`, `heat-loss`, `flash`, `storage`, `tolerance`,
`concrete-section`, `schedule`, `floating`, `cable`, `storeys`, `logic`, `amplifier`, `queue`,
`sampling`, `dosing`, `ac-grid`, `spring`, `joint-group`, `pid`,
`chemical-equilibrium`, `column`, `braking`, `route`, `risk`, `bill`, `water`, `boiler`,
`turbine`, `wet-steam`, `wet-turbine`, `cables`, `pv-string`, `erlang`, `clash`,
`root`, `trajectory`,
`buckling`,
`potential-network`,
`robust`,
`combinations`,
`linear-system`, `plastic-collapse`, `lp-optimal`,
`sprayer`, `stall`, `sterilization`, `deadweight`, `grade`, `biogas`, `contour`, `break-even`,
`scaffold`, `thermal-shock`, `motion-profile`, `divider`, `recycling`, `risk-reserve`, `landauer`,
`traverse`, `runoff`, `compost`, `conveyor`, `torsion-box`, `pcr`, `bragg`,
`following`, `ramp`, `capacity`, `draught`, `loan`,
`weight-balance`, `hazard`, `parcel-area`, `ald`, `irrigation`, `aeration`, `remediation`,
`crack`, `bearing`,
`fibre`, `joists`, `reverberation`, `vessel`, `retaining-wall`,
`heat-exchanger` and `worker-dose` (see `Englib/Cert/Mechanical/`),
`fatigue` (see `Englib/Cert/Materials/`), `circuit` (see `Englib/Cert/Electrical/`),
`beam` and `frame` (see `Englib/Cert/Civil/`), and `cash-flow` (see
`Englib/Cert/Finance/CashFlow.lean`).

Exit status: `0` all certificates verified, `1` at least one rejected,
`2` usage or I/O error.

With `--json`, one JSON object per certificate is printed per line:
`{"file": ..., "ok": true, "kind": ..., "nodes": n, "dim": d, "elements": m}`
(stability certificates add `"verdict"`: `"stable"`, `"determinate"` or
`"mechanism"`; Lyapunov certificates report `"verdict": "exponentially-stable"`,
`"states"` and `"rho"` (discrete time) or `"alpha"` (continuous time); designs report
`"verdict": "design-ok"`, `"nodes"`, `"elements"`, `"bucklingFactor"` and `"bucklingLaw"`; pipe
networks report `"verdict": "steady-state"`, `"nodes"`, `"pipes"`,
`"tolerance"` and `"supply"`; DC power flows report `"verdict": "secure"` or `"n-1-secure"`,
`"buses"`, `"lines"` and `"slackInjection"`; frequency certificates report
`"verdict": "frequency-bound"`, `"dofs"`, `"lambda"` and, with a trial vector,
`"upper"`; forced-vibration
certificates report `"verdict": "amplitude-ok"`, `"dofs"` and `"omega"`;
decay certificates report `"verdict": "decays"`, `"dofs"` and `"alpha"`;
equilibrium certificates report `"verdict": "balanced"`, `"wrenches"`,
`"forceTolerance"` and `"momentTolerance"`; multiplication factors
report `"verdict"` (`"subcritical"`, `"supercritical"` or `"k-bounded"`), `"unknowns"`,
`"lower"` and `"upper"`; validations report
`"verdict": "validated-subcritical"`, `"benchmarks"` and `"evidenceNeeded"`; core cooling reports
`"verdict": "within-limits"`, `"country"`, `"law"` and `"evidenceNeeded"`; worker doses report
`"verdict": "within-limits"`,
`"country"`, `"law"`, `"reading"`, `"months"` and `"evidenceNeeded"`; cash flows report
`"verdict"` (`"irr-bracketed"` or `"npv"`), `"npv"` at the discount rate,
`"irrBracket"` and `"conventional"`), or
`{"file": ..., "ok": false, "error": "..."}`.

The guarantee: on `ok`, a `VerifiedTruss` / `VerifiedStability` value was
built, which contains a proof term of the claimed property for the parsed
data. This statement is about the *mathematical model* in the certificate;
see `DISCLAIMER.md` for what it does not mean.
-/

namespace Englib.Cert.Check

open Lean Englib.Cert

/-- `π` in floating point, used only to print frequencies, never in a check. -/
def piFloat : Float := 3.141592653589793

/-- The help text. -/
def usage : String :=
  "usage: englib-check [--json] CERT.json [CERT.json ...]\n\n" ++
  "Checks Englib truss certificates (exact rationals):\n" ++
  "  kind = truss-equilibrium (default): nodal equilibrium of a claimed solution\n" ++
  "  kind = truss-stability: right inverse of [A | E] (stable / determinate)\n" ++
  "                          or a mechanism mode (cannot carry every load)\n" ++
  "  kind = dlti-lyapunov:   Lyapunov certificate for x[k+1] = A x[k]\n" ++
  "                          (exponential stability with rate rho)\n" ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(first-order, pin-jointed, exact coordinates; exact linear model). " ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

/-- Kinds reported by a verdict, a message and the evidence still needed (1). -/
def simpleKindsA (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  if kind == "route" then some <| do
    let V ← verifyRouteJson contents
    pure ("shortest-route",
      s!"  (length {Englib.Routing.Network.length V.route}; ",
      ["the links and their lengths"])
  else if kind == "risk" then some <| do
    let V ← verifyRiskJson contents
    pure ("below-limit",
      s!"  ({V.n} parts, chance at most {V.data.limit}; ",
      ["chances of the parts", "all causes, independent parts"])
  else if kind == "bill" then some <| do
    let V ← verifyBillJson contents
    pure ("within-budget",
      s!"  ({V.n} items, budget {V.data.budget}; ",
      ["largest quantities", "largest prices"])
  else if kind == "water" then some <| do
    let V ← verifyWaterJson contents
    pure ("iapws-if97",
      s!"  ({if V.liquid then "liquid" else "steam"} at {V.p} MPa, {V.T} K; ",
      ["the measured pressure and temperature"])
  else if kind == "boiler" then some <| do
    let V ← verifyBoilerJson contents
    pure ("heat-balance",
      s!"  ({V.data.flow} kg/s from {V.data.heat} kW; ",
      ["measured pressures, temperatures, flow", "heat losses"])
  else if kind == "turbine" then some <| do
    let V ← verifyTurbineJson contents
    pure ("power-balance",
      s!"  ({V.data.flow} kg/s, {V.data.power} kW; ",
      ["measured pressures, temperatures, flow"])
  else if kind == "wet-steam" then some <| do
    let V ← verifyWetSteamJson contents
    pure ("iapws-if97",
      s!"  (wet steam at {V.T} K, dryness {V.x}; ",
      ["the measured temperature and dryness"])
  else if kind == "wet-turbine" then some <| do
    let V ← verifyWetTurbineJson contents
    pure ("power-balance",
      s!"  ({V.data.flow} kg/s, {V.data.power} kW, wet outlet; ",
      ["measured pressures, temperatures, flow, outlet dryness"])
  else if kind == "cables" then some <| do
    let V ← verifyCablesJson contents
    pure ("within-limit",
      s!"  ({V.n} circuits; ",
      ["resistivity at the working temperature", "lengths", "largest currents"])
  else if kind == "pv-string" then some <| do
    let V ← verifyPVStringJson contents
    pure ("within-limit",
      s!"  ({V.n} modules, limit {V.vmax} V; ",
      ["datasheet values", "coldest cell temperature on site"])
  else if kind == "erlang" then some <| do
    let V ← verifyErlangJson contents
    pure ("enough-lines",
      s!"  ({V.n} lines; ",
      ["measured traffic in the busy hour"])
  else if kind == "clash" then some <| do
    let V ← verifyClashJson contents
    pure ("list-exact",
      s!"  ({V.n} boxes, {V.pairs.length} clashes; ",
      ["boxes taken from the model"])
  else if kind == "fibre" then some <| do
    let V ← verifyFibreJson contents
    pure ("link-works",
      s!"  ({V.L} km; ",
      ["measured losses", "datasheet of the receiver"])
  else if kind == "joists" then some <| do
    let V ← verifyJoistsJson contents
    pure ("within-limit",
      s!"  ({V.k} joists; ",
      ["loads", "modulus of the timber grade", "sections"])
  else if kind == "reverberation" then some <| do
    let V ← verifyReverbJson contents
    pure ("within-target",
      s!"  ({V.n} surfaces, target {V.T} s; ",
      ["absorption coefficients of the materials", "room geometry"])
  else if kind == "vessel" then some <| do
    let V ← verifyVesselJson contents
    pure ("within-allowable",
      s!"  (hoop stress {V.v.hoop}; ",
      ["allowable stress from the design code", "measured thickness"])
  else none

/-- Kinds reported by a verdict, a message and the evidence still needed (2). -/
def simpleKindsB (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  if kind == "retaining-wall" then some <| do
    let V ← verifyRetainingWallJson contents
    pure ("stable",
      s!"  (factor {V.w.factor}; ",
      ["soil tests", "friction under the base"])
  else if kind == "crack" then some <| do
    let V ← verifyCrackJson contents
    pure ("below-critical",
      s!"  (crack {V.c.size} m; ",
      ["toughness test of the material", "inspection that finds cracks of this size"])
  else if kind == "bearing" then some <| do
    let V ← verifyBearingJson contents
    pure ("within-life",
      s!"  ({V.n} loads; ",
      ["catalogue rating", "measured duty"])
  else if kind == "weight-balance" then some <| do
    let V ← verifyWeightBalanceJson contents
    pure ("within-limits",
      s!"  ({V.n} items; ",
      ["weighing report of the aircraft", "limits from the flight manual"])
  else if kind == "hazard" then some <| do
    let V ← verifyHazardJson contents
    pure ("index-below-one",
      s!"  ({V.n} chemicals; ",
      ["measured concentrations", "reference doses and exposure values from the method followed"])
  else if kind == "parcel-area" then some <| do
    let V ← verifyParcelJson contents
    pure ("area-exact",
      s!"  ({V.n} corners, {V.A} m²; ",
      ["surveyed coordinates"])
  else if kind == "ald" then some <| do
    let V ← verifyAldJson contents
    pure ("target-reached",
      s!"  ({V.n} cycles; ",
      ["growth per cycle measured on the tool"])
  else if kind == "irrigation" then some <| do
    let V ← verifyIrrigationJson contents
    pure ("need-covered",
      s!"  ({V.W} mm applied; ",
      ["reference evapotranspiration", "crop coefficient", "effective rain"])
  else if kind == "aeration" then some <| do
    let V ← verifyAerationJson contents
    pure ("enough-oxygen",
      s!"  (kLa {V.kLa} per hour; ",
      ["kLa measured in the tank", "largest uptake of the culture"])
  else if kind == "remediation" then some <| do
    let V ← verifyRemediationJson contents
    pure ("target-reached",
      s!"  (at {V.t} days; ",
      ["decay rate measured on the site", "start level"])
  else if kind == "following" then some <| do
    let V ← verifyFollowingJson contents
    pure ("no-collision",
      s!"  (gap {V.g} m; ",
      ["braking of both cars on this road", "reaction time of the driver"])
  else if kind == "ramp" then some <| do
    let V ← verifyRampJson contents
    pure ("within-slope",
      s!"  ({V.L} m long; ",
      ["largest slope from the accessibility rule that applies"])
  else if kind == "capacity" then some <| do
    let V ← verifyCapacityJson contents
    pure ("within-capacity",
      s!"  ({V.n} items; ",
      ["capacities from the design", "demands from the loads"])
  else if kind == "draught" then some <| do
    let V ← verifyDraughtJson contents
    pure ("within-draught",
      s!"  ({V.T} m measured; ",
      ["draught read at the marks", "density of the water"])
  else if kind == "loan" then some <| do
    let V ← verifyLoanJson contents
    pure ("repaid",
      s!"  ({V.n} payments; ",
      ["loan contract"])
  else if kind == "traverse" then some <| do
    let V ← verifyTraverseJson contents
    pure ("closes",
      s!"  ({V.n} legs; ",
      ["measured angles and distances"])
  else if kind == "runoff" then some <| do
    let V ← verifyRunoffJson contents
    pure ("within-limit",
      s!"  ({V.n} surfaces; ",
      ["runoff coefficients from the method followed", "limit from the drainage rule"])
  else if kind == "compost" then some <| do
    let V ← verifyCompostJson contents
    pure ("in-range",
      s!"  ({V.k} ingredients; ",
      ["carbon and nitrogen measured on the ingredients"])
  else if kind == "conveyor" then some <| do
    let V ← verifyConveyorJson contents
    pure ("enough-flow",
      s!"  ({V.v} m/s; ",
      ["bulk density of the material", "filled cross-section of the belt"])
  else if kind == "torsion-box" then some <| do
    let V ← verifyTorsionBoxJson contents
    pure ("within-allowable",
      s!"  (wall {V.t} m; ",
      ["allowed shear stress of the material", "torque from the load cases"])
  else if kind == "pcr" then some <| do
    let V ← verifyPcrJson contents
    pure ("target-reached",
      s!"  ({V.n} cycles; ",
      ["efficiency measured on the assay"])
  else if kind == "bragg" then some <| do
    let V ← verifyBraggJson contents
    pure ("quarter-wave",
      s!"  ({V.k} layers; ",
      ["refractive indices measured at the wavelength"])
  else if kind == "sprayer" then some <| do
    let V ← verifySprayerJson contents
    pure ("within-rate",
      s!"  ({V.v} m/s; ",
      ["nozzle flow measured on the sprayer", "largest rate from the product label"])
  else if kind == "stall" then some <| do
    let V ← verifyStallJson contents
    pure ("above-stall",
      s!"  ({V.v} m/s; ",
      ["largest lift coefficient from tests", "weight from the weighing report"])
  else if kind == "sterilization" then some <| do
    let V ← verifySterilizationJson contents
    pure ("target-reached",
      s!"  ({V.n} reductions; ",
      ["D-value measured for the organism and the conditions"])
  else if kind == "deadweight" then some <| do
    let V ← verifyDeadweightJson contents
    pure ("cargo-fits",
      s!"  ({V.x} t of cargo; ",
      ["displacement from the hydrostatic tables", "lightship from the inclining test"])
  else if kind == "grade" then some <| do
    let V ← verifyGradeJson contents
    pure ("climbs",
      s!"  (grade {V.s}; ",
      ["force at the wheels from the powertrain data", "rolling coefficient of the tyres"])
  else if kind == "biogas" then some <| do
    let V ← verifyBiogasJson contents
    pure ("enough-energy",
      s!"  ({V.VS} kg fed; ",
      ["methane yield measured on the feed"])
  else if kind == "contour" then some <| do
    let V ← verifyContourJson contents
    pure ("height-exact",
      s!"  ({V.z} m; ",
      ["surveyed heights of the two points"])
  else if kind == "break-even" then some <| do
    let V ← verifyBreakEvenJson contents
    pure ("no-loss",
      s!"  ({V.q} units; ",
      ["prices and costs from the business plan"])
  else if kind == "scaffold" then some <| do
    let V ← verifyScaffoldJson contents
    pure ("oxygen-everywhere",
      s!"  ({V.L} m thick; ",
      ["oxygen consumption of the cells", "diffusivity in the scaffold"])
  else if kind == "thermal-shock" then some <| do
    let V ← verifyThermalShockJson contents
    pure ("survives",
      s!"  (jump {V.ΔT} K; ",
      ["strength from tests of the material", "elastic and thermal data of the material"])
  else if kind == "motion-profile" then some <| do
    let V ← verifyMotionProfileJson contents
    pure ("within-time",
      s!"  ({V.d} m; ",
      ["speed and acceleration limits of the axis"])
  else if kind == "divider" then some <| do
    let V ← verifyDividerJson contents
    pure ("within-window",
      s!"  ({V.Vs} V supply; ",
      ["tolerances from the resistor datasheets"])
  else if kind == "recycling" then some <| do
    let V ← verifyRecyclingJson contents
    pure ("target-reached",
      s!"  ({V.n} streams; ",
      ["weighbridge records of the streams"])
  else if kind == "risk-reserve" then some <| do
    let V ← verifyRiskReserveJson contents
    pure ("covered",
      s!"  ({V.n} risks; ",
      ["risk register with probabilities and costs"])
  else if kind == "landauer" then some <| do
    let V ← verifyLandauerJson contents
    pure ("enough-conductance",
      s!"  ({V.N} channels; ",
      ["transmissions measured or computed for the device"])
  else if kind == "linear-system" then some <| do
    let V ← verifyLinearSystemJson contents
    pure ("error-bounded",
      s!"  ({V.n} unknowns, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
      ["the model K and f describe the real system"])
  else if kind == "plastic-collapse" then some <| do
    let V ← verifyPlasticCollapseJson contents
    pure ("carries-required",
      s!"  (collapse factor between {showDec V.μ 4} and {showDecUp V.upper 4}; ",
      ["capacities of the members", "ductility of the members", "separate buckling checks"])
  else if kind == "lp-optimal" then some <| do
    let V ← verifyLPOptimalJson contents
    pure ("optimal-within-gap",
      s!"  (cost {showDec (V.c ⬝ᵥ V.x) 4}; ",
      ["the model A, b, c describes the real problem"])
  else if kind == "combinations" then some <| do
    let V ← verifyCombinationsJson contents
    pure ("all-combinations",
      s!"  ({V.p} points, {V.a} actions; ",
      ["effects from a linear analysis of the structure",
        "factor ranges from the standard followed",
        "capacities from the design checks"])
  else if kind == "robust" then some <| do
    let V ← verifyRobustJson contents
    pure ("within-limits-for-all-inputs",
      s!"  ({match V.I with
        | some I => s!"formula in [{showDec I.lo 4}, {showDecUp I.hi 4}] on the whole box"
        | none => "checked piece by piece"}; ",
      ["the formula is the right model", "the input ranges cover the real values"])
  else if kind == "potential-network" then some <| do
    let V ← verifyPotentialNetworkJson contents
    pure ("network-within-limits",
      s!"  ({V.n} free nodes, {V.B} branches, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
      ["the network is the right model of the system", "the conductances and sources are right"])
  else if kind == "buckling" then some <| do
    let V ← verifyBucklingJson contents
    pure ("stable-up-to-factor",
      s!"  (stable for every load factor up to {showDec V.factor 4}{
        if V.hasTrial then s!", not stable from {showDecUp (Englib.quadForm V.K V.x /
          Englib.quadForm V.B V.x) 4}" else ""}{
        if V.hasSecond then s!"; at factor {showDec V.level 4} the only displacement is within {
          showDec V.limit 6}" else ""}; ",
      ["K and KG are the right model of the structure",
        "loads keep their direction (no follower loads)",
        if V.hasSecond then "the load includes the imperfections; no yielding or large rotations"
        else "imperfections and plasticity are checked separately"])
  else if kind == "root" then some <| do
    let V ← verifyRootJson contents
    pure (if V.unique then "unique-root-in-range" else "root-in-range",
      s!"  ({if V.unique then "the only root" else "a root"} lies in [{
        showDec (V.box[V.k]'V.hk).lo 9}, {showDecUp (V.box[V.k]'V.hk).hi 9}]; ",
      ["the equation is the right model",
        "the other input ranges cover the real values",
        if V.unique then "a root outside the range is not ruled out"
        else "if several roots exist, the right one was bracketed"])
  else if kind == "trajectory" then some <| do
    let V ← verifyTrajectoryJson contents
    pure ("trajectory-within-limits",
      s!"  (every true solution stays within {showDecUp V.worst 9} of the path in every value{
        if V.coords.isSome then " (errors measured in the new coordinates)" else ""}, from {
        showDec (V.T 0) 6} to {showDecUp (V.T V.N) 6}, and within the limits; ",
      ["the equations are the right model",
        "the true start is within startError of the first state",
        "the parameter ranges cover the real values"])
  else none

/-- Kinds reported by a verdict, a message and the evidence still needed. -/
def simpleKind (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  match simpleKindsA kind contents with
  | some r => some r
  | none => simpleKindsB kind contents

/-- Check the certificate files named in `args` and print one verdict per file. Returns the exit
status: `0` all verified, `1` at least one rejected, `2` usage or I/O error. -/
def run (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.eprintln usage
    return 2
  let json := args.contains "--json"
  let files := args.filter (· != "--json")
  if files.isEmpty then
    IO.eprintln usage
    return 2
  let mut failed := false
  for path in files do
    let contents ← try IO.FS.readFile path catch e => do
      IO.eprintln s!"englib-check: cannot read {path}: {e}"
      return 2
    let report (ok : Bool) (fields : List (String × Json)) (text : String) : IO Unit := do
      if json then
        IO.println <| Json.compress <|
          Json.mkObj ([("file", toJson path), ("ok", toJson ok)] ++ fields)
      else
        IO.println s!"{if ok then "OK  " else "FAIL"} {path}{text}"
    let kind := (certKind contents).toOption.getD "truss-equilibrium"
    if let some r := simpleKind kind contents then
      match r with
      | .ok (verdict, msg, evidence) =>
        report true [("kind", kind), ("verdict", verdict), ("evidenceNeeded", toJson evidence)]
          (msg ++ s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-lyapunov" then
      match verifyLyapunovJson contents with
      | .ok V =>
        let rho := toString V.cert.rho
        match V.disturbance with
        | none =>
          report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
            ("rho", rho)]
            s!"  (exponentially stable: V(x_k) ≤ rho^k V(x_0), rho = {rho}; states = {V.n})"
        | some (_, η, γ) =>
          let ρ' := (1 + η) * V.cert.rho
          let ub := (1 + 1 / η) * γ / ((1 - ρ') * V.cert.eps)
          report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
            ("rho", rho), ("disturbedRate", toString ρ'), ("gamma", toString γ),
            ("ultimateBound", toString ub)]
            (s!"  (exponentially stable, rho = {rho}; with the bounded disturbance " ++
              s!"x_k,i^2 ≤ {ρ'}^k V(x_0)/eps + {ub} ≈ " ++
              s!"{Float.ofInt ub.num / Float.ofNat ub.den}; states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ctlti-lyapunov" then
      match verifyCTLyapunovJson contents with
      | .ok V =>
        let alpha := toString V.cert.alpha
        report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
          ("alpha", alpha)]
          (s!"  (exponentially stable: V(x(t)) ≤ exp(-2 alpha t) V(x(0)), alpha = {alpha}; " ++
            s!"states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "truss-design" then
      match verifyDesignJson contents with
      | .ok V =>
        let γ := toString V.params.factor
        let law := s!"{V.law.name} v{V.law.version}"
        report true [("kind", kind), ("verdict", "design-ok"), ("nodes", V.truss.n),
          ("dim", V.truss.d), ("elements", V.truss.mesh.numElements), ("bucklingFactor", γ),
          ("bucklingLaw", law)]
          (s!"  (design ok: equilibrium, member strength and buckling law {law} " ++
            s!"(factor {γ}) verified; nodes = {V.truss.n}, elements = {V.truss.mesh.numElements})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dc-power-flow" then
      match verifyDCPowerFlowJson contents with
      | .ok V =>
        let ps := toString V.state.slackInjection
        let verdict := if V.n1 || V.genN1 then "n-1-secure" else "secure"
        report true [("kind", kind), ("verdict", verdict), ("buses", V.n),
          ("lines", V.grid.graph.numEdges), ("slackInjection", ps)]
          (s!"  ({verdict}: DC power flow exact, every line within its limit" ++
            (if V.n1 then ", and within its emergency limit after any single line outage"
              else "") ++
            (if V.genN1 then ", and after any single generator outage with redispatch"
              else "") ++
            s!"; slack injection = {ps}; buses = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "vibration-frequency" then
      match verifyFrequencyJson contents with
      | .ok V =>
        let lam := toString V.cert.lam
        let fmin := Float.sqrt (Float.ofInt V.cert.lam.num / Float.ofNat V.cert.lam.den) /
          (2 * piFloat)
        let upper := V.upper.map toString
        let fmax := V.upper.map fun μ =>
          Float.sqrt (Float.ofInt μ.num / Float.ofNat μ.den) / (2 * piFloat)
        report true ([("kind", toJson kind), ("verdict", toJson "frequency-bound"),
          ("dofs", toJson V.n), ("lambda", toJson lam)] ++
          (upper.map fun u => [("upper", toJson u)]).getD [])
          (s!"  (every natural frequency satisfies ω² ≥ {lam}, i.e. f ≥ {fmin} Hz" ++
            (match upper, fmax with
              | some u, some f => s!"; Rayleigh bracket ω₁² ≤ {u}, i.e. f₁ ≤ {f} Hz"
              | _, _ => "") ++
            s!" (floating-point display); dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "cash-flow" then
      match verifyCashFlowJson contents with
      | .ok V =>
        let verdict := if V.bracket.isSome then "irr-bracketed" else "npv"
        let npvS := V.rate.map fun r => toString (Englib.npv r V.cf)
        let brS := V.bracket.map fun (lo, hi) => s!"[{lo}, {hi}]"
        report true ([("kind", toJson kind), ("verdict", toJson verdict),
          ("periods", toJson V.n), ("conventional", toJson V.conventional)] ++
          (npvS.map fun v => [("npv", toJson v)]).getD [] ++
          (brS.map fun b => [("irrBracket", toJson b)]).getD [])
          (s!"  ({verdict}:" ++
            (match V.rate, npvS with
              | some r, some v => s!" NPV at {r} = {v} (exact);" | _, _ => "") ++
            (match brS with
              | some b => s!" an IRR lies in {b}" ++
                (if V.conventional then " and is unique (conventional cash flows);" else ";")
              | none => "") ++
            s!" periods = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "k-eff-bounds" then
      match verifyKEffJson contents with
      | .ok V =>
        let verdict := if V.hi < 1 then "subcritical" else
          if 1 < V.lo then "supercritical" else "k-bounded"
        report true [("kind", kind), ("verdict", verdict), ("unknowns", V.n),
          ("lower", toString V.lo), ("upper", toString V.hi)]
          s!"  ({verdict}: {V.lo} ≤ k ≤ {V.hi} for the discrete model; unknowns = {V.n})"
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "k-eff-validation" then
      match verifyValidationJson contents with
      | .ok V =>
        let n := V.code.benchmarks.length
        let evidence := ["in range, the code errs no more than on the benchmarks",
          "the margin is sufficient"]
        report true [("kind", kind), ("verdict", "validated-subcritical"), ("benchmarks", n),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (subcritical, in the range of {n} benchmarks; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "core-cooling" then
      match verifyCoolingJson contents with
      | .ok V =>
        let evidence := V.regulation.evidence.map fun r => s!"{r.identifier} {r.clause}"
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "steam-generator" then
      match verifySteamGeneratorJson contents with
      | .ok V =>
        let evidence := ["in range, the model and its conductance are right"]
        report true [("kind", kind), ("verdict", "enough-heat"), ("tests", V.tests.length),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (enough heat, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pump" then
      match verifyPumpJson contents with
      | .ok V =>
        let evidence := ["the head falls with the flow, and the pipes ask for more",
          "the errors of the two curves at the ends of the bracket",
          "the suction head required and the efficiency are bounds in the bracket"]
        report true [("kind", kind), ("verdict", "operating-point-ok"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (flow between {V.pump.lo} and {V.pump.hi}, in the range of " ++
            s!"{V.tests.length} tests; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "heat-exchanger" then
      match verifyHeatExchangerJson contents with
      | .ok V =>
        let evidence := ["the conductance is at least the stated one, dirt included",
          "steady state, constant properties, no loss, no boiling"]
        report true [("kind", kind), ("verdict", "enough-heat"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (at least {V.needed} of heat, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "fatigue" then
      match verifyFatigueJson contents with
      | .ok V =>
        let evidence := ["the curve is a safe one for this part (welds, corrosion, mean stress)",
          "the history contains every load", "the damage rule (Palmgren-Miner) and its limit"]
        report true [("kind", kind), ("verdict", "damage-within-limit"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (damage within {V.limit}, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "drift" then
      match verifyDriftJson contents with
      | .ok V =>
        let evidence :=
          ["the real machine follows the model, matrix tolerance and disturbances included",
          "nothing is claimed between two steps"]
        report true [("kind", kind), ("verdict", "drift-bounded"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} states never go beyond their limits; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "footing" then
      match verifyFootingJson contents with
      | .ok V =>
        let evidence := ["the allowed pressure comes from a soil study (it is an input here)",
          "stiffness of the layers, and loads"]
        report true [("kind", kind), ("verdict", "footing-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (pressure and settlement within limits, {V.n} layers; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "heat-loss" then
      match verifyHeatLossJson contents with
      | .ok V =>
        let evidence := ["conductivities, joints and air changes",
          "coldest outside temperature"]
        report true [("kind", kind), ("verdict", "heating-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (loss within {V.house.heating}, {V.house.walls.length} parts; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "flash" then
      match verifyFlashJson contents with
      | .ok V =>
        let evidence := ["equilibrium numbers at this temperature and pressure"]
        report true [("kind", kind), ("verdict", "share-in-bracket"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (share of vapour in [{V.feed.lo}, {V.feed.hi}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "storage" then
      match verifyStorageJson contents with
      | .ok V =>
        let evidence := ["there is at least as much sun and at most as much demand as forecast",
          "efficiencies of the battery"]
        report true [("kind", kind), ("verdict", "demand-met"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (demand met in {V.plant.hours.length} steps; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "tolerance" then
      match verifyToleranceJson contents with
      | .ok V =>
        let evidence := ["every part is within its tolerance"]
        report true [("kind", kind), ("verdict", "sum-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (sum within [{V.stack.low}, {V.stack.high}], {V.n} parts; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "concrete-section" then
      match verifyConcreteSectionJson contents with
      | .ok V =>
        let evidence :=
          ["strengths and numbers of the concrete block", "shear, cracks and deflection"]
        report true [("kind", kind), ("verdict", "section-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (moment {V.data.moment} carried, steel yields first; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "schedule" then
      match verifyScheduleJson contents with
      | .ok V =>
        let evidence := ["durations, and enough workers and machines"]
        report true [("kind", kind), ("verdict", "shortest-plan"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (shortest plan: {V.finish}, {V.n} tasks; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "floating" then
      match verifyFloatingJson contents with
      | .ok V =>
        let evidence := ["masses and their position", "calm water, fixed cargo"]
        report true [("kind", kind), ("verdict", "stable"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (stable up to the tilt {V.barge.tilt}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "cable" then
      match verifyCableJson contents with
      | .ok V =>
        let evidence := ["loads and strength", "wind, temperature and anchors"]
        report true [("kind", kind), ("verdict", "cable-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  (span {V.data.span}, sag at most {V.data.sag}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "storeys" then
      match verifyStoreysJson contents with
      | .ok V =>
        let evidence := ["side forces from a standard", "stiffness and strength"]
        report true [("kind", kind), ("verdict", "storeys-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.floors} floors; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic" then
      match verifyLogicJson contents with
      | .ok V =>
        let evidence := ["the circuits are the ones built", "delays"]
        report true [("kind", kind), ("verdict", "same-outputs"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.inputs} inputs; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "amplifier" then
      match verifyAmplifierJson contents with
      | .ok V =>
        let evidence := ["gain and resistances", "frequency and noise"]
        report true [("kind", kind), ("verdict", "gain-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (gain within [{V.data.low}, {V.data.high}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "queue" then
      match verifyQueueJson contents with
      | .ok V =>
        let evidence := ["rates, random arrivals and services"]
        report true [("kind", kind), ("verdict", "few-lost"), ("evidenceNeeded", toJson evidence)]
          (s!"  (share lost at most {V.data.lost}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "sampling" then
      match verifySamplingJson contents with
      | .ok V =>
        let evidence := ["parts are independent, the batch is large"]
        report true [("kind", kind), ("verdict", "risks-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (sample {V.data.size}, {V.data.allowed} bad allowed; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dosing" then
      match verifyDosingJson contents with
      | .ok V =>
        let evidence := ["share kept, measured on people", "medical judgement"]
        report true [("kind", kind), ("verdict", "dosing-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  (between {V.data.low} and {V.data.high}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ac-grid" then
      match verifyACGridJson contents with
      | .ok V =>
        let evidence :=
          ["impedances, powers and limits", "stability and protections"]
        report true [("kind", kind), ("verdict", "grid-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} buses, powers within {V.data.tolerance}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "spring" then
      match verifySpringJson contents with
      | .ok V =>
        let evidence :=
          ["allowed stress and correction factor", "repeated loads"]
        report true [("kind", kind), ("verdict", "spring-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (force up to {V.data.force}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "joint-group" then
      match verifyJointGroupJson contents with
      | .ok V =>
        let evidence :=
          ["load and allowed stress", "a rigid plate"]
        report true [("kind", kind), ("verdict", "joint-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} pieces, stress at most {V.allowed}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pid" then
      match verifyPIDJson contents with
      | .ok V =>
        let evidence :=
          ["model of the plant", "delays, limits and noise"]
        report true [("kind", kind), ("verdict", "stable"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (mass from {V.data.massLow} to {V.data.massHigh}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "chemical-equilibrium" then
      match verifyChemicalEquilibriumJson contents with
      | .ok V =>
        let evidence :=
          ["equilibrium constant", "ideal mixture"]
        report true [("kind", kind), ("verdict", "inside-bracket"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (extent within [{V.data.lo}, {V.data.hi}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "column" then
      match verifyColumnJson contents with
      | .ok V =>
        let evidence :=
          ["volatility", "efficiency of real stages"]
        report true [("kind", kind), ("verdict", "enough-stages"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.stages} ideal stages; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "braking" then
      match verifyBrakingJson contents with
      | .ok V =>
        let evidence := ["grip, reaction time and speed"]
        report true [("kind", kind), ("verdict", "stops"), ("evidenceNeeded", toJson evidence)]
          (s!"  (stops within {V.data.distance}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pipe-loss" then
      match verifyPipeLossJson contents with
      | .ok V =>
        let evidence := ["in range, the friction factor is at most the stated one",
          "steady flow in a full round pipe; bends and valves are counted elsewhere"]
        report true [("kind", kind), ("verdict", "loss-allowed"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (head loss at most {V.pipe.allowed}, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "circuit" then
      match verifyElectricCircuitJson contents with
      | .ok V =>
        let evidence := ["linear parts in steady state, at one frequency",
          "resistances, reactances and sources are the right ones",
          "the limits (peak values) are the right ones"]
        report true [("kind", kind), ("verdict", "within-limits"), ("nodes", V.n),
          ("branches", V.circuit.graph.numEdges), ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.circuit.graph.numEdges} currents and {V.n} voltages within the limits; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "beam" then
      match verifyBeamJson contents with
      | .ok V =>
        let evidence := ["small elastic deflections, straight beam of constant section",
          "the loads and limits are the right ones",
          "shear, sideways and local buckling, and supports are checked elsewhere"]
        report true [("kind", kind), ("verdict", "within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (stress and deflection within the limits {V.design.stress} and " ++
            s!"{V.design.deflection}; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "frame" then
      match verifyFrameJson contents with
      | .ok V =>
        let evidence := ["ductile members and joints (static theorem), or an elastic state",
          "the loads and strengths are the right ones",
          "buckling, deflections and second-order effects are checked elsewhere"]
        report true [("kind", kind), ("verdict", "balanced-and-strong"),
          ("nodes", V.n), ("members", V.m), ("evidenceNeeded", toJson evidence)]
          (s!"  (equilibrium and strength of {V.m} members; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "containment" then
      match verifyContainmentJson contents with
      | .ok V =>
        let evidence := ["in range, the model does not underestimate the pressure",
          "steam mass and temperature are the largest possible"]
        report true [("kind", kind), ("verdict", "within-design-pressure"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (within the design pressure, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "nuclear-steel" then
      match verifySteelJson contents with
      | .ok V =>
        let evidence := ["the steel is in the scope of the rule", "the measured properties"]
        report true [("kind", kind), ("verdict", "complies"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (complies with {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "main-circuit" then
      match verifyCircuitJson contents with
      | .ok V =>
        let evidence :=
          [s!"{V.regulation.remainingRef.identifier} {V.regulation.remainingRef.clause}"]
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "worker-dose" then
      match verifyWorkerDoseJson contents with
      | .ok V =>
        let reading := match V.reading with
          | .calendarMonths => "calendar-months"
          | .anyDay => "any-day"
        let months := V.totals.wholeBody.length
        let evidence := if V.unborn.isSome then
          V.regulation.evidence.map (·.clause) else []
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("reading", reading), ("months", months), ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} " ++
            s!"{V.regulation.name}, reading {reading}, for the recorded doses; " ++
            s!"evidence still needed: {evidence}; months = {months})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "static-equilibrium" then
      match verifyEquilibriumJson contents with
      | .ok V =>
        report true [("kind", kind), ("verdict", "balanced"), ("wrenches", V.n),
          ("forceTolerance", toString V.τF), ("momentTolerance", toString V.τM)]
          (s!"  (balanced: |ΣF| ≤ {V.τF} and |ΣM_O| ≤ {V.τM} per axis, hence about any point " ++
            s!"with the propagated tolerance; wrenches = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "vibration-decay" then
      match verifyDecayJson contents with
      | .ok V =>
        let al := toString V.cert.alpha
        report true [("kind", kind), ("verdict", "decays"), ("dofs", V.n), ("alpha", al)]
          (s!"  (decays: every free vibration decays at least like exp(-{al} t); " ++
            s!"dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "forced-vibration" then
      match verifyForcedJson contents with
      | .ok V =>
        let om := toString V.cert.Ω
        report true [("kind", kind), ("verdict", "amplitude-ok"), ("dofs", V.n), ("omega", om)]
          (s!"  (amplitude ok: exact steady-state response at Ω = {om}, every displacement " ++
            s!"within its limit at all times; dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pipe-network" then
      match verifyPipeNetworkJson contents with
      | .ok V =>
        let tol := toString V.tol
        let supply := toString (∑ i, V.state.supply i)
        report true [("kind", kind), ("verdict", "steady-state"), ("nodes", V.n),
          ("pipes", V.net.graph.numEdges), ("tolerance", tol), ("supply", supply)]
          (s!"  (steady state: continuity exact, energy within {tol} per pipe; " ++
            s!"total supply = total demand = {supply}; nodes = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "truss-stability" then
      match verifyStabilityJson contents with
      | .ok (.stable V) =>
        let verdict := if V.determinate then "determinate" else "stable"
        report true [("kind", kind), ("verdict", verdict), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          (s!"  ({verdict}: carries every load; nodes = {V.n}, dim = {V.d}, " ++
            s!"elements = {V.mesh.numElements})")
      | .ok (.mechanism V) =>
        report true [("kind", kind), ("verdict", "mechanism"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          (s!"  (mechanism: some load cannot be carried; nodes = {V.n}, dim = {V.d}, " ++
            s!"elements = {V.mesh.numElements})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind != "truss-equilibrium" then
      failed := true
      report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
        s!": unknown certificate kind {kind}"
    else
      match verifyJson contents with
      | .ok V =>
        report true [("kind", "truss-equilibrium"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          s!"  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
      | .error e =>
        failed := true
        report false [("kind", "truss-equilibrium"), ("error", e)] s!": {e}"
  return if failed then 1 else 0

end Englib.Cert.Check
