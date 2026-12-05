# Changelog

All notable changes to Englib are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (pre-1.0: minor versions may break).

## [Unreleased]

### Added
- Certificate kinds `root` (root of an equation).
- Certificate kinds `root` (root of an equation).
- Certificate kinds `buckling` (buckling load factor).
- [Advanced checks by field](docs/advanced-checks.md): at least three advanced examples in every
  field, 78 in all (medicine, chemistry, radio, electronics, rivers, ships, mines and more).
- Certificate kinds `potential-network` (networks from solver output).
- Certificate kinds `robust` (robust formula check).
- Certificate kinds `combinations` (load combinations).
- Certificate kinds `linear-system` (linear system error bound), `plastic-collapse` (plastic collapse), `lp-optimal` (optimal plan).
- Foundations for realistic checks: `Core.VerifiedSolve` (error bound of an approximate linear solve, as
  computed in floating point), `Core.LinearProgram` (optimality certificates), `Core.Energy`
  (Maxwell–Betti, minimum potential energy, Clapeyron), `Core.LimitAnalysis` (bound theorems of plastic
  collapse).
- `Core.Envelope` (worst case over all load combinations, reached by one of them; superposition) and
  `Core.Interval` (interval arithmetic with proofs).
- `Core.Formula` and the certificate kind `robust`: a design formula checked for every value of its
  inputs in their ranges, with examples in eight fields.
- `robust` formulas can use square roots, `exp` and `log`, and the proof covers every real input
  value. `Core.ExpBounds` gives exact fractions just below and above `exp` and `log`.
- `robust` cuts the input ranges into smaller pieces when the first range is too wide (optional
  `split`, default 12 levels, at most 4096 pieces), with a proof that this is sound.
- `Core.Root` and the certificate kind `root`: a solver's answer to a nonlinear equation (friction
  factor, rate of return, balance temperature) lies in a proved range.
- `Core.Stability` (energy criterion; positive definiteness by an exact `LDLᵀ` factorisation) and
  the certificate kind `buckling`, which brackets the critical load factor.
- `robust` and `root` formulas can use `sin`, `cos` and `π`. `Core.TrigBounds` gives exact
  fractions within about `10⁻¹⁹` of `sin`, `cos` and `π`, with proofs.
- `Core.Derivative`: the derivative of a formula, by the usual rules, with a proof that it is the
  derivative. A `root` certificate with `"unique": true` uses it to prove that the root is the
  only one in its range.
- `buckling` has an optional second-order check: the sway under a side load or an initial
  crookedness at a load level, which is the only solution since the structure is stable there.
- `Core.Table`: tables read by linear interpolation, with exact ranges and a proof that the
  interpolation is continuous. `robust` and `root` formulas can read tables; a range outside the
  table is refused.
- The checker starts about six times faster (from about 15 s to about 2.5 s on a slow machine):
  its code moved from `CheckCert.lean` to `Englib/Cert/Check.lean`, compiled once by
  `lake build` instead of at every run.
- `root` with `"unique": true` no longer gives up when the slope range on the whole box contains
  0: it cuts the box into pieces (up to `split` times in half, default 12) and shows the same sign
  on every piece, from the slope or the derivative. Proved: the formula then only rises (or only
  falls) across all the pieces. Example: the food level at which bacteria grow fast enough (Monod
  curve), for wide ranges of the growth constants.
- `Core.MeanValue`: a second range for formulas, from the value at the centre of the box plus
  each input's slope range times its distance from the centre. When an input appears twice, it is
  much tighter: `x − x` gets exactly `0`, and `x (1 − x) ≤ 0.2501` now passes with 256 pieces
  instead of about 5,000. `robust` keeps the overlap of both ranges.
- `Core.Table2`: tables of two inputs (a chart with one curve per value of a second input), read
  by straight lines along each row and between rows. Proved: the value stays within the ranges of
  the rows in use, and it is continuous in both inputs. Its slopes are bounded too (along each row,
  and between neighbouring rows), so `root` can prove a root is the only one, and `trajectory` and
  the mean-value range can use these tables. Examples: a heat pump's power by outdoor and water
  temperature, and where a fan settles on its duct at any speed.
- `robust` now cuts the input whose cut narrows the result most, not the widest one.
- `atan` and `asin` in formulas, with proved bounds (`tan` and `acos` in Python). Tighter ranges
  for `sin` and `cos` near their peaks.
- `Core.Slope`: the range of the rise over run of a formula between any two points, with a proof
  (mean value theorem; tables use their segment slopes). A `root` certificate with tables can now
  prove its root is the only one.
- `Core.ODE`, `Core.ODECheck`: every true solution of `x' = F(t, x, p)` stays within the
  Grönwall bound of a solver's path. Two versions: a Lipschitz bound for any norm, and a one-sided
  rate for the largest-component norm, which lets errors shrink in systems that damp them. The
  defect and the rate of each step come from formula ranges and slope ranges.
- `Core.ODEEuclid`, `Core.ODECoord`: trajectories measured as one length (Pythagoras), in new
  coordinates `x = P w` given by the solver and checked (`P Q = I`); formulas can be rewritten in
  them (`Formula.subst`). Errors of systems that swing now shrink when the swing dies out.
- `Core.ODEPath`: paths drawn as parabolas through the start, middle and end of each step. The
  miss of the path shrinks with the square of the step, so far fewer steps are needed (the damped
  spring: 100 checked steps instead of 1,000). A parabola stays within its ends widened by a
  quarter of its bend, on the side it bends to.
- Certificate kind `trajectory`: a solver's path checked for a whole range of parameters, with
  limits on the state, optional new coordinates for systems that swing, and optional middle states (examples: a draining
  tank, a spent-fuel pool heating up, a house cooling at night, a damped spring).
- Fifteen new examples (angles, inverse angles, unique roots, sway, tables).

## [0.6.0] - 2026-12-04

Every field of engineering in the ANZSRC 2020 classification (229 fields) now has at least one
model. Each of the 24 groups has at least ten models and three certificate kinds. In all: 1460
theorems (522 in 0.5.0) and 103 certificate kinds (25 in 0.5.0). **No independent engineer has
reviewed the new models.**

### Changed
- The folders now follow ANZSRC 2020 instead of OECD FORD. 42 modules moved: change their
  `import` lines. The names inside them are the same, and certificates for 0.5.0 still work.
  - `Englib.Medical.Pharmacokinetics` → `Englib.Biomedical.Pharmacokinetics`
  - `Englib.Cert.Economics.CashFlow` → `Englib.Cert.Finance.CashFlow`
  - `Englib.Cert.Mechanical.Fluid.Pump` → `Englib.Cert.FluidThermal.Fluid.Pump`
  - `Englib.Cert.Mechanical.Thermal.HeatExchanger` → `Englib.Cert.FluidThermal.Heat.HeatExchanger`
  - `Englib.Cert.Mechanical.Nuclear.Containment` → `Englib.Cert.Resources.Nuclear.Containment`
  - `Englib.Cert.Mechanical.Nuclear.CoreCooling` → `Englib.Cert.Resources.Nuclear.CoreCooling`
  - `Englib.Cert.Mechanical.Nuclear.KEff` → `Englib.Cert.Resources.Nuclear.KEff`
  - `Englib.Cert.Mechanical.Nuclear.PressureEquipment` → `Englib.Cert.Resources.Nuclear.PressureEquipment`
  - `Englib.Cert.Mechanical.Nuclear.SteamGenerator` → `Englib.Cert.Resources.Nuclear.SteamGenerator`
  - `Englib.Cert.Mechanical.Nuclear.Validation` → `Englib.Cert.Resources.Nuclear.Validation`
  - `Englib.Cert.Mechanical.Nuclear.WorkerDose` → `Englib.Cert.Resources.Nuclear.WorkerDose`
  - `Englib.Other.Food.ThermalProcessing` → `Englib.Chemical.Food.ThermalProcessing`
  - `Englib.Environmental.Treatment` → `Englib.Chemical.WaterTreatment`
  - `Englib.Electrical.Control.Delay` → `Englib.Control.Delay`
  - `Englib.Electrical.Control.Feedback` → `Englib.Control.Feedback`
  - `Englib.Mechanical.Thermal.HeatCycle` → `Englib.Core.HeatCycle`
  - `Englib.Economics.DiscountedCashFlow` → `Englib.Finance.DiscountedCashFlow`
  - `Englib.Mechanical.Fluid.Pipe` → `Englib.FluidThermal.Fluid.Pipe`
  - `Englib.Mechanical.Fluid.Pump` → `Englib.FluidThermal.Fluid.Pump`
  - `Englib.Mechanical.Thermal.HeatExchanger` → `Englib.FluidThermal.Heat.HeatExchanger`
  - `Englib.Mechanical.Nuclear.Containment` → `Englib.Resources.Nuclear.Containment`
  - `Englib.Mechanical.Nuclear.ContainmentTests` → `Englib.Resources.Nuclear.ContainmentTests`
  - `Englib.Mechanical.Nuclear.CoreCooling` → `Englib.Resources.Nuclear.CoreCooling`
  - `Englib.Mechanical.Nuclear.CoreDesign` → `Englib.Resources.Nuclear.CoreDesign`
  - `Englib.Mechanical.Nuclear.CriticalitySafety` → `Englib.Resources.Nuclear.CriticalitySafety`
  - `Englib.Mechanical.Nuclear.DecayHeat` → `Englib.Resources.Nuclear.DecayHeat`
  - `Englib.Mechanical.Nuclear.DoseLimits` → `Englib.Resources.Nuclear.DoseLimits`
  - `Englib.Mechanical.Nuclear.FuelRod` → `Englib.Resources.Nuclear.FuelRod`
  - `Englib.Mechanical.Nuclear.FuelUse` → `Englib.Resources.Nuclear.FuelUse`
  - `Englib.Mechanical.Nuclear.KEff` → `Englib.Resources.Nuclear.KEff`
  - `Englib.Mechanical.Nuclear.LatticeBenchmarks` → `Englib.Resources.Nuclear.LatticeBenchmarks`
  - `Englib.Mechanical.Nuclear.Multiplication` → `Englib.Resources.Nuclear.Multiplication`
  - `Englib.Mechanical.Nuclear.Plant` → `Englib.Resources.Nuclear.Plant`
  - `Englib.Mechanical.Nuclear.PointKinetics` → `Englib.Resources.Nuclear.PointKinetics`
  - `Englib.Mechanical.Nuclear.PressureEquipment` → `Englib.Resources.Nuclear.PressureEquipment`
  - `Englib.Mechanical.Nuclear.PublishedBenchmarks` → `Englib.Resources.Nuclear.PublishedBenchmarks`
  - `Englib.Mechanical.Nuclear.RodBenchmarks` → `Englib.Resources.Nuclear.RodBenchmarks`
  - `Englib.Mechanical.Nuclear.Shielding` → `Englib.Resources.Nuclear.Shielding`
  - `Englib.Mechanical.Nuclear.SteamGenerator` → `Englib.Resources.Nuclear.SteamGenerator`
  - `Englib.Mechanical.Nuclear.ThermalBenchmarks` → `Englib.Resources.Nuclear.ThermalBenchmarks`
  - `Englib.Mechanical.Nuclear.Validation` → `Englib.Resources.Nuclear.Validation`
  - `Englib.Mechanical.Nuclear.Xenon` → `Englib.Resources.Nuclear.Xenon`

### Added
- Certificate kinds `sprayer` (sprayer application rate), `stall` (stall speed), `sterilization` (sterilization), `deadweight` (deadweight and cargo), `grade` (climbing a grade), `biogas` (biogas energy), `contour` (height by interpolation), `break-even` (break-even quantity), `scaffold` (oxygen in a tissue scaffold), `thermal-shock` (thermal shock), `motion-profile` (trapezoidal move), `divider` (voltage divider tolerance), `recycling` (recycling rate), `risk-reserve` (risk contingency), `landauer` (quantum conductance).
- 17 models so that every group has at least ten: `OtherEngineering.Sprayer`, `Calibration`, `Packing`; `Aerospace.StallSpeed`, `Glide`; `IndustrialBiotech.Recovery`, `Sterilization`; `Maritime.Deadweight`, `Passage`; `Building.Ventilation`, `Egress`; `Automotive.Grade`; `Environmental.Recycling`; `EnvironmentalBiotech.Biogas`; `Geomatic.Scale`; `Practice.Contingency`; `Communications.Nyquist`.
- Certificate kinds `traverse` (traverse closure), `runoff` (runoff coefficient), `compost` (compost C:N ratio), `conveyor` (belt conveyor), `torsion-box` (torsion of a thin-walled box), `pcr` (PCR amplification), `bragg` (Bragg mirror layers).
- 15 models for the thinnest groups: `OtherEngineering.Conveyor`, `Drying`, `Wheatstone`; `Maritime.SlowSteaming`, `Trim`; `Environmental.Runoff`, `Combustion`; `EnvironmentalBiotech.Compost`, `Lagoon`; `Geomatic.Traverse`, `Contour`; `Automotive.Gearing`, `RoadLoad`; `Practice.Estimate`, `Decision`.
- Certificate kinds `following` (following distance), `ramp` (wheelchair ramp), `capacity` (capacity and demand), `draught` (draught in fresh water), `loan` (loan repayment).
- Certificate kinds `weight-balance` (aircraft weight and balance), `hazard` (hazard index), `parcel-area` (parcel area), `ald` (atomic layer deposition), `irrigation` (irrigation), `aeration` (aeration), `remediation` (remediation time).
- 24 more models fill the last empty fields: nanotechnology, biosensors, PCR, lighting, bank capital,
  break-even, ore blending, molecular junctions and more. Every field of the classification now has a model.
- 26 models in empty fields: weight and balance, tyres, stairs, ramps, resilience, OEE, yarn,
  lithography, bioprinting, heart rate and more.
- Certificate kinds `crack` (crack size), `bearing` (bearing life).
- Certificate kinds `fibre` (fibre link budget), `joists` (joist deflection), `reverberation` (room reverberation), `vessel` (thin pressure vessel), `retaining-wall` (retaining wall).
- Certificate kinds `cables` (voltage drop of each circuit), `pv-string` (solar string on the
  coldest day), `erlang` (enough telephone lines) and `clash` (the clash list of a building model is
  exactly right).
- Fifth batch: `FluidThermal.Fluid.Murray`, `Osmosis`, `Venturi`, `VortexShedding`, `LapseRate`,
  `FluidThermal.Numerics.Upwind`, `Chemical.CostScaling`, `CarbonCapture`, `Mixing`,
  `Environmental.EnergyPayback`, `PlanetBalance`, `HazardQuotient`, `Geomatic.Shoelace`, `Helmert`,
  `Materials.Piezo`, `Vegard`, `Nanotechnology.Scherrer`, `Resources.Washing`, `Ellingham`,
  `Building.Clash`, `Finance.Savings`, `Parity`, `CarbonPrice`, `Communications.ErlangB`,
  `Diffusion`, `Aerospace.AirData`, `Stagnation`, `OtherEngineering.Similitude`,
  `EnvironmentalBiotech.Bioremediation`.
- Fourth batch, practical tools in empty fields: `Civil.Materials.ConcreteMix`,
  `Civil.Timber.Joist`, `Building.Reverberation`, `Mechanical.Numerics.Quadrature`,
  `Mechanical.Flywheel`, `Manufacturing.Turning`, `Casting`, `Bezier`,
  `Electrical.Cable.VoltageDrop`, `Electronics.Divider`, `QuantumGates`, `Control.Interlock`,
  `MotionProfile`, `GearRatio`, `DiffDrive`, `Biomedical.StressShielding`, `ScaffoldOxygen`,
  `StrengthDuration`.
- Third batch of everyday models: `Aerospace.Range`, `ThinWall`, `LightTie`;
  `Automotive.FuelUse`, `Following`; `Maritime.Propulsion`, `HullGirder`; `Materials.GrainSize`,
  `Viscoelastic`, `ThermalShock`, `WoodMoisture`; `Geomatic.Photogrammetry`, `Mercator`;
  `Control.PurePursuit`; `Biomedical.Infusion`; `IndustrialBiotech.Aeration`; `Finance.Bond`,
  `Insurance`; `Practice.Margin`, `WaterSupply`; `Communications.FibreLink`, `Window`, `Orbit`,
  `Antenna`; `Electronics.Photodiode`, `SolarCell`, `TestCoverage`.
- More everyday models in empty fields: `Civil.Construction.Earthwork`, `Civil.Fire.SteelHeating`,
  `Civil.Dynamics.Spectrum`, `Civil.Asset.Depreciation`, `Chemical.Combustion`,
  `Chemical.BatteryPack`, `Chemical.PackedBed`, `Chemical.Sludge`, `Chemical.FirstOrder`,
  `Resources.Petroleum.Inflow`, `Resources.Geomechanics.Slope`, `Resources.Mining.Cutoff`,
  `Resources.Electrowinning`, `Environmental.Plume`, `Environmental.Landfill`,
  `FluidThermal.Fluid.Drag`, `FluidThermal.Fluid.PowerLaw`, `FluidThermal.Fluid.Microchannel`,
  `FluidThermal.Heat.Radiation`, `OtherEngineering.Irrigation`.
- Everyday models in empty fields: `Electrical.Circuits.MaxPower`, `Electrical.Power.Photovoltaic`,
  `Electrical.Generation.Hydro`, `Electrical.Electromagnetics`, `Electronics.Matching`,
  `Electronics.Parallel`, `Electronics.Quantizer`, `Electronics.Switching`,
  `Electronics.CurrentLoop`, `Manufacturing.Inventory`, `Manufacturing.Additive`,
  `Manufacturing.Precision`, `Manufacturing.Packaging`, `Mechanical.MEMS`, `Mechanical.Acoustics`,
  `Mechanical.Asset`.
- `Core.Reliability`; `Civil.Geotech.EarthPressure`; `Civil.Hydraulic.OpenChannel`;
  `Electrical.Power.ThreePhase`; `Mechanical.Strength` (plane stress, torsion);
  `Mechanical.Wind.Betz`; `Chemical.Reactor`; `Materials.Fatigue` and `Materials.Fracture`;
  `Economics.Loan`.
- `Mechanical.Fluid.Turbulent`; `Civil.Geotech.Seepage`; `Electrical.Power.Line`.
- `Electrical.Control.Drift`; `Civil.Geotech.Footing`; `Civil.Building.HeatLoss`;
  `Chemical.HotReactor` and `Chemical.Flash`; `Electrical.Power.Storage`.
- `Core.Uncertainty`; `Materials.Elasticity`; `Civil.Concrete`, `Civil.Hydrology`, `Civil.Traffic`;
  `Mechanical.Machine`, `Mechanical.Aerospace`, `Mechanical.Marine`, `Mechanical.Robotics`,
  `Mechanical.Thermal.Refrigeration`; `Electrical.Machines`, `Electrical.Signal`;
  `Environmental.River`; `Other.Industrial`.
- `Core.Calculus`; `Civil.Cable`, `Civil.Plate`, `Civil.Seismic`; `Mechanical.Fluid.Gas`,
  `Mechanical.Thermal.Engine` and `Conduction`; `Electrical.Electronics`; `Medical.Dosing`,
  `BloodFlow` and `Imaging`; `IndustrialBiotech.Growth`; `Other.Industrial.Queue`, `Quality` and
  `Maintenance`.
- `Civil.Geotech.Consolidation`; `Mechanical.Machine.Spring`, `Group` and `Bearing`;
  `Electrical.Power.ACGrid`; `Electrical.Machines.Transformer`; `Electrical.Control.PID` and
  `Kalman`; `Chemical.Equilibrium` and `Distillation`.
- **Finer classification**: ANZSRC 2020 (division, group, field) instead of OECD FORD. Folders are
  groups, and every model has a six-digit field (`docs/classification.json`, with a generated page).
  **Import paths change**; names of theorems and kinds of certificates do not:
  `Mechanical/Nuclear` is now `Resources/Nuclear`; `Mechanical/Fluid` is `FluidThermal/Fluid`;
  `Mechanical/Thermal/{HeatExchanger, Conduction}` are in `FluidThermal/Heat`;
  `Mechanical/Thermal/HeatCycle` is `Core/HeatCycle`; `Mechanical/Robotics` is `Control/Robotics`;
  `Mechanical/Aerospace`, `Mechanical/Marine`, `Electrical/Control`, `Electrical/Electronics` and
  `Civil/Building` are `Aerospace`, `Maritime`, `Control`, `Electronics` and `Building`;
  `Electrical/Signal` is `Communications/Signal`; `Medical` is `Biomedical`;
  `Environmental/Treatment` is `Chemical/WaterTreatment`; `Other/Food` is `Chemical/Food`;
  `Other/Industrial` is `Manufacturing`; `Economics` is `Finance`.
- First models in the empty groups, and 18 new models in total: `Automotive.Braking`,
  `Communications.Radio` and `Routing`, `Geomatic.Position`, `Practice.Risk`,
  `Resources.Mining.Balance`, `Aerospace.Transfer`, `Maritime.Waves`, `Electronics.Converter` and
  `Sensor`, `Materials.Semiconductor` and `Ceramics`, `Mechanical.Machine.Belt`,
  `FluidThermal.Fluid.Settling`, `Manufacturing.Machining`, `Environmental.LifeCycle`,
  `Biomedical.Biomechanics`, `OtherEngineering.Silo`.
- **Water and steam** (`Core.Water`): IAPWS-IF97 regions 1, 2 and 4, with exact rationals.
  Volume and enthalpy are given only with a proof that the point is in its region; which side of
  the saturation line is decided from rationals only. All test values of the release are met
  (`Tests/Water.lean`). Certificate kind `water`.
- **Energy balances with real water values** (`Core.SteamBalance`): boilers and turbines, with
  water states proved in range; the nuclear steam generator gets `steamFlowWater` and
  `SteamGenerator.covers`. Certificate kinds `boiler` and `turbine`.
- **Wet steam** (`Core.WetSteam`): boiling water, dry steam and their mix on the saturation line,
  with exact bounds although the saturation pressure is irrational (a proved Lipschitz bound of the
  formulas). Turbines with a wet outlet (`SteamBalance.WetTurbine`). Certificate kinds `wet-steam`
  and `wet-turbine`.
- **Entropy and the second law** (`Core.SteamEntropy`, `Core.LogBounds`): entropy of water, steam
  and wet steam with exact bounds (the logarithm in the steam formula is bounded by proved
  rationals). The `turbine` and `wet-turbine` checks now also refuse a turbine whose steam would
  lose entropy: such a machine cannot exist.
- Certificate kinds `braking`, `route` and `risk`.
- Second and third models in the thin groups: `Automotive.Electric` and `Cornering`,
  `Geomatic.Levelling` and `Satellite`, `Practice.Tolerance` and `Pareto`, `Nanotechnology.Box`,
  `Cantilever` and `Tunneling`, `Building.EarnedValue` and `Quantities`,
  `OtherEngineering.Instrument`; certificate kind `bill`.
- Certificate kinds `ac-grid`, `spring`, `joint-group`, `pid`, `chemical-equilibrium` and
  `column`.
- Workflow `fresh-install.yml`: installs Englib on a new machine and uses it from another project.
- Certificate kinds `cable`, `storeys`, `logic`, `amplifier`, `queue`, `sampling` and `dosing`.
- Certificate kinds `tolerance`, `concrete-section`, `schedule` and `floating`.
- Certificate kinds `fatigue` and `pipe-loss`, refused outside the tests.
- Certificate kinds `drift`, `footing`, `heat-loss`, `flash` and `storage`.

## [0.5.0] - 2026-12-03

Everyday engineering: beams, frames, pipes, pumps, heat exchangers and electric circuits, with
five more certificate kinds (twenty-five in all), and a beginner's guide. Nothing breaks: files and
Lean code for 0.4.0 still work. **No independent engineer has reviewed the new models.**

### Added
- `Civil.Beam`: bending of beams on two supports or held at one end, bending stress, buckling of
  pinned columns (Euler load), exact check of stress and deflection.
- `Civil.Frame`: plane frames, global balance, strength everywhere in every member.
- `Mechanical.Fluid`: laminar flow in pipes (Hagen-Poiseuille), pipes in series and in parallel,
  pumps (flow, suction, motor).
- `Mechanical.Thermal.HeatExchanger`: parallel and counterflow, logarithmic mean difference, exact
  lower bound of the heat.
- Beginner's guide (`docs/beginners-guide.md`); its code is proved by `lake test`.
- `Electrical.Circuits`: linear circuits in direct and alternating current (one answer only, power
  balance), values in time, switching on and off.
- Certificate kinds `beam`, `frame`, `circuit`, `pump` and `heat-exchanger`; the last
  two are refused outside the tests.

## [0.4.0] - 2026-12-03

Nuclear engineering, compliance with laws and standards by country, proofs that are refused
outside the range of the tests, and eight more certificate kinds (twenty in all). **No nuclear
safety expert has reviewed the nuclear modules or the transcribed rules.**

### Added
- One first module for every second-level field of FORD 2 (Engineering and
  technology) that had none, each with tests:
  - 2.4 `Chemical.Stoichiometry`: element balance, conservation of mass;
  - 2.5 `Materials.Composites`: Voigt and Reuss bounds;
  - 2.6 `Medical.Pharmacokinetics`: accumulation under repeated dosing;
  - 2.7 `Environmental.Treatment`: removal in series, log removal values;
  - 2.8 `EnvironmentalBiotech.Chemostat`: Monod steady state and washout;
  - 2.9 `IndustrialBiotech.EnzymeKinetics`: Michaelis–Menten,
    Lineweaver–Burk, competitive inhibition;
  - 2.10 `Nanotechnology.SizeEffects`: quantum confinement,
    surface-to-volume ratio;
  - 2.11 `Other.Food.ThermalProcessing`: D, z and F values.
- `Core.Saturation`: saturation kinetics shared by 2.8 and 2.9.
- `scripts/check_layers.py` registers all eleven FORD 2 fields.
- `Core.Graph`: the connectivity checker is complete (`connectedFromB_iff`);
  `Reach`, `ConnectedFrom` and `Connected` are decidable.
- `lakefile.toml`: description, keywords, license and homepage for Reservoir.
- `CLAUDE.md`: guide for coding agents.

- `Mechanical.Nuclear`: reactor physics (`KEff`, `PointKinetics`, `FuelRod`,
  `DecayHeat`, `Shielding`), code validation, emergency core cooling criteria by
  country (United States); certificate kind `k-eff-bounds` with a Python producer.
- `Core.Compliance`: `RuleRef.force` (binding, recommendation or standard).
- `Mechanical.Nuclear`: `CoreDesign` (French guide 22), `Xenon`, `FuelUse`,
  `PublishedBenchmarks`.
- Certificate kinds `steam-generator`, `containment`, `nuclear-steel` and `main-circuit`.
- `Mechanical.Nuclear.{RodBenchmarks, ContainmentTests}`: published experiments with their range.
- Core cooling criteria: France (technical guidelines of 2000), with strict limits.
- `Mechanical.Nuclear.LatticeBenchmarks`: 34 published experiments with their range.
- `Mechanical.Nuclear.{SteamGenerator, Containment, PressureEquipment}`.
- `Core.Validity`: validated models need a proof that they are used in range;
  kind `k-eff-validation` refuses anything outside its benchmarks.
- The rest of a nuclear plant: `Mechanical.Nuclear.Plant`, `Mechanical.Thermal.HeatCycle`,
  `Mechanical.Pressure.ThinVessel`, `Core.Redundancy`; kind `core-cooling`.
- `Mechanical.Nuclear.ThermalBenchmarks`: 140 published experiments.
- `Core.Country`: ISO 3166 country codes; `RuleRef.jurisdiction` is now typed.
- `Mechanical.Nuclear`: neutron generations; criticality and worker dose regulations
  as `Rule`s, with the country as data (France so far); new certificate kind
  `worker-dose` with a Python producer.
- `Civil.Steel.EN1993Compression`: Eurocode 3 clauses for members in axial
  compression, as a `Rule`.
- `Core.Compliance`: compliance with laws, regulations and standards, separate
  from claims about models.
- Fortran example producer (`examples/fortran`).
- Buckling laws with a name and a version: `euler` 1, `johnson-parabola` 1.
- Electrical, thermal and chemical dimensions.

### Changed (breaking)
- **The project is now called Englib** (it was EngFacts): the library and namespace are
  `Englib`, the Lake package `englib`, the Python module `englib_cert`, the command
  `englib-check`, the variable `ENGLIB_HOME`, and the repository
  https://github.com/englib-community/Englib. Certificate files do not change.
- `truss-design` certificates must name `strengthLaw` and `bucklingLaw` and give
  `effectiveLengthFactor`, `piSqLower` and each member's `yieldStress`. The
  built-in `9.869` is gone. Python: `design_certificate` takes a `Buckling`.
- `Core.Units`: dimensions come from Physlib (new dependency); `Dim.mul_comm`,
  `Dim.mul_assoc`, `Dim.one_mul` and `Dim.div_self` are now the group lemmas.
- `Thermal.*` and `Treatment.logRemoval_prod`: the base of the logarithm is a
  parameter.

### Removed
- Python build outputs that were committed by mistake.

## [0.3.0] - 2026-12-01

Mechanics, power grids and economics join structures and control; the
library is organised by the OECD fields of research (FORD); EngFacts can now
be used from other software (Python package, GitHub Action).

### Highlights
- **Truss design**: member strength and Euler buckling, proved over `ℝ` from
  exact checks (`truss-design`).
- **Power grids**: DC power flow with line limits and N−1 security for line
  and generator outages with redispatch (`dc-power-flow`).
- **Mechanics**: global 3D equilibrium with tolerances (`static-equilibrium`),
  two-sided natural-frequency bounds (`vibration-frequency`), forced harmonic
  response with amplitude bounds (`forced-vibration`), certified decay rates
  (`vibration-decay`).
- **Economics**: NPV and IRR (`cash-flow`).
- **Implementation effects in control**: bounded disturbances (rounding,
  quantisation) with an explicit ultimate bound, and one-sample computation
  delay.
- **Integration**: `engfacts-cert` Python package and a reusable GitHub
  Action (`uses: engfacts-community/EngFacts@v0.3.0`).
- **Layout**: `Core` (shared foundations) plus one folder per FORD field;
  domains never import each other (`scripts/check_layers.py`).

### Changed
- **New layout, by OECD FORD field** (docs/organization.md). Import paths
  change; declaration names, certificate kinds, JSON and the Python package
  do not:

  | 0.2.0 | 0.3.0 |
  |---|---|
  | `Control.StateSpace`, `Control.Stability` | `Core.Dynamics.StateSpace`, `Core.Dynamics.Stability` |
  | `Control.Lyapunov.{Discrete, Continuous}` | `Core.Dynamics.Lyapunov.{Discrete, Continuous}` |
  | `Control.Feedback` | `Electrical.Control.Feedback` |
  | `Energy.Hydraulic.PipeNetwork` | `Civil.Hydraulic.PipeNetwork` |
  | `Cert.Truss.*`, `Cert.Control.Lyapunov`, `Cert.Energy.PipeNetwork` | `Cert.Civil.Truss.*`, `Cert.Core.Dynamics.Lyapunov`, `Cert.Civil.Hydraulic.PipeNetwork` |

  Modules new in 0.3.0 are listed under their new paths below. `Energy` is
  no longer a folder: energy is a theme across fields (grids in
  `Electrical.Power`, water networks in `Civil.Hydraulic`).
- `quadForm` and the PSD certificates (`PSDCert`, `PSDCert.nonneg`,
  `PSDCert.map_rat`, `quadForm_*` lemmas) moved from `EngFacts.StateSpace`
  (`Control.Stability`, `Control.Lyapunov.Basic` in 0.2.0) to `EngFacts`
  (`Core.QuadForm`), and `hasDerivAt_quadForm` to `Core.QuadForm.Deriv`,
  because Control and Mechanics share them. Code inside `EngFacts.StateSpace`
  is unaffected; external code must drop the `StateSpace.` prefix.

### Added
- `Core.Potential`: potential arguments on any step map: amortised cost
  bound, ranking (iteration) bound, geometric contraction.
- `Core.FlowNetwork`: directed walks (`IsWalk`, decidable) are unit flows;
  potentials telescope along them, and edge costs bounded by potential drops
  bound the cost of every walk (weak duality, as in IPET timing analysis).
- `Core.Dynamics.Lyapunov.Disturbance`: `x[k+1] = A x[k] + w[k]` with bounded `w`
  (rounding, quantisation): input-to-state stability with an explicit
  ultimate bound, from the unchanged Lyapunov certificate of `A`.
- `Electrical.Control.Delay`: sampled-data loop with a one-sample computation
  delay, as a Lyapunov certificate for the augmented matrix.
- `dlti-lyapunov`: optional `disturbance` field; `engfacts-check` reports the
  proved `ultimateBound`. Python: `lyapunov_certificate(..., disturbance=,
  eta=)`, `ultimate_bound`.
- Example `examples/python/digital_controller.py`: a controller with a
  one-sample delay and actuator quantisation.
- `scripts/check_layers.py` (run in CI): registered FORD domains, layering
  `Core` ← domains ← `Cert`, `Cert/` mirroring the source tree.
- `Mechanical.Statics.Wrench`: 3D wrench systems, cross product, transfer of
  moments, `Balanced` within force/moment tolerances, moment balance about
  any point with the propagated tolerance. JSON kind `static-equilibrium`,
  schema, Python `static_equilibrium_certificate` (exact float conversion,
  residuals as tolerances) and `examples/python/equilibrium.py`.
- Two-sided natural-frequency bounds: Rayleigh quotient, `IsRayleighBound`,
  `rayleighBound_le`, `FreqCert.Valid.lam_le_rayleigh`; optional
  `trialVector` in `vibration-frequency` certificates (CLI reports the
  bracket); Python `frequency_certificate(trial_iterations=…)` by exact
  inverse iteration. The identification of the greatest Rayleigh lower bound
  with `ω₁²` (Rayleigh–Ritz) is classical and documented as not formalised.
- `Economics.DiscountedCashFlow`: NPV, continuity, IRR existence in a bracket
  (intermediate value theorem), conventional cash flows (strictly decreasing
  NPV, unique IRR, profitable iff rate < IRR). JSON kind `cash-flow`, schema,
  Python `cash_flow_certificate` (exact NPV, IRR bracket by exact
  bisection) and `examples/python/cash_flow.py`.
- Python producers packaged as `engfacts-cert` (`python/`, pip-installable,
  standard library only); examples, notebook and benchmark import it.
- `action.yml`: the repository is a reusable GitHub Action that checks
  certificates without a local Lean installation (CI job tests it).
- Generator outages with redispatch for DC power flow: `DCGrid.Generator`,
  `redispatch` by participation factors, `sum_redispatch` (lost output exactly
  replaced), `State.ValidFor`, `DCGrid.GenSecure` (power flow, emergency line
  limits, generator capacities after every single generator outage);
  optional `generators` and `generatorContingencies` in `dc-power-flow`
  certificates; Python `redispatch`, `generator_contingencies`.
- `Mechanical.Vibration.Decay`: first-order form `ż = A z` of a damped system
  (`firstOrder`, checked `M⁻¹`), every mechanical solution solves it, and a
  continuous-time Lyapunov certificate gives exponential decay of every
  displacement and velocity at a certified rate. JSON kind `vibration-decay`,
  schema, Python `vibration_decay_certificate` (energy weighting, largest
  certifiable rate by exact bisection: within a few percent of the true
  rate) and `examples/python/vibration_decay.py`, kernel-checked test.
- `ct_lyapunov_certificate` accepts a weighting `Q` and `maximize_alpha`.
- N−1 security for DC power flow: post-contingency states with one line out
  of service (`State.flowWithout`, `State.ValidWithout`), emergency limits,
  `DCGrid.N1Secure`, `slack_balance_of`; optional `emergencyLimits` and
  `contingencies` in `dc-power-flow` certificates (verdict `n-1-secure`);
  Python `n1_contingencies`; the 5-bus example is shown not N−1 secure and a
  reinforced variant certified.
- `Mechanical.Vibration.Forced`: harmonic steady state of
  `M ẍ + C ẋ + K x = F cos(Ω t)` from two linear equations, proved to solve
  the equation of motion over `ℝ`, amplitude bounds `|xᵢ(t)| ≤ Aᵢ`, and
  `IsForcedSolution.sub` (deviations are free vibrations). JSON kind
  `forced-vibration`, schema, Python `forced_vibration_certificate` and
  `examples/python/forced_vibration.py` (machine foundation at 1500 rpm
  certified, at 300 rpm near resonance rejected), kernel-checked test.
- `Electrical.Power.DCPowerFlow`: transmission grids in the DC approximation;
  exact power flow solutions and line limits, slack balance,
  `Σ θ P = Σ f²/b ≥ 0`. JSON kind `dc-power-flow`, schema, Python producer
  (exact solve) and `examples/python/dc_power_flow.py` (5-bus grid, peak
  overload rejected), kernel-checked test.
- First Mechanics module, `Mechanical.Vibration.Linear`: the energy of
  `M ẍ + C ẋ + K x = 0` never increases with dissipative damping and is
  conserved without; natural-frequency certificates `ω² ≥ λ` from an exact
  `LDLᵀ` of `K − λ M` (Rayleigh bound), transported to `ℝ`. JSON kind
  `vibration-frequency`, schema, Python producer (bisection with exact
  factorisations, no eigenvalue solver) and `examples/python/vibration.py`
  (shear frame, machine foundation), kernel-checked test.
- `Civil.Truss.Strength`: member strength `|N| ≤ A σ_allow` and Euler
  buckling `|N| ≤ π² E I / (γ L²)` checks, decided exactly over `ℚ`
  (without square roots, with the rational bound `9.869 ≤ π²`) and proved
  over `ℝ`; `TrussSolution.DesignOK`. `Core.Units`: `secondMoment`,
  `euler_load`, `stress_mul_area`.
- JSON kind `truss-design` (`Cert.Civil.Truss.Design`): equilibrium plus member
  checks; schema, CLI verdict, Python `design_certificate` and
  `examples/python/truss_design.py` (steel Warren truss), corpus,
  kernel-checked test.

## [0.2.0] - 2026-12-01

First public release. Four disciplines, five certificate kinds, a website
with the API reference of every module, and producers in four languages.

### Highlights
- **Structural statics of trusses**: virtual work, Maxwell's rule proved
  necessary, stability/mechanism certificates with completeness (Fredholm
  alternative), static determinacy, and assembly-sequence (Henneberg type I)
  certificates that scale linearly.
- **Exact Lyapunov certificates** in discrete and continuous time, checked
  over `ℚ`; the continuous-time results hold for every real solution.
- **First Energy module**: flow networks with Tellegen's theorem, and water
  distribution networks certified with exact continuity and an explicit
  energy tolerance.
- **Organised and documented like Mathlib**, with a website:
  https://engfacts-community.github.io/EngFacts/.

### Added
- Civil (`EngFacts/Civil/Truss/`):
  - `Statics`: equilibrium matrix `A` and statics matrix `[A | E]`, principle
    of virtual work, Maxwell's rule necessary over any field, mechanism
    detection when the count fails.
  - `Determinacy`: right-inverse (stability) and mechanism certificates,
    mutually exclusive and, over a field, complete
    (`loadCarrying_iff_no_mechanism`, `exists_rightInverse_iff`);
    `determinate_iff` (carries every load ∧ `m + r = d n`).
  - `Assembly`: assembly sequences from the ground or relative to a rigid
    base (`Mesh.RigidBase`), proving that no mechanism exists.
- Control (`EngFacts/Control/Lyapunov/`):
  - `Basic`: exact positive-semidefiniteness certificates (`LDLᵀ`), transfer
    from `ℚ` to any ordered field.
  - `Discrete`: `x[k+1] = A x[k]`; exponential decay, transient bounds,
    convergence to 0.
  - `Continuous`: `ẋ = A x`; `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))`, transient
    bounds and convergence for every real solution.
- Networks and energy:
  - `Core.FlowNetwork`: continuity on graphs, global balance, Tellegen's
    theorem (any commutative ring).
  - `Energy.Hydraulic.PipeNetwork`: reservoirs, demands, head loss
    `r Q |Q|`; mass balance, power balance, dissipation bound, certified
    flow direction for states with an explicit energy tolerance.
- Certificates (`EngFacts/Cert/`): kinds `truss-stability` (right inverse,
  mechanism, or assembly sequence with optional rigid base), `dlti-lyapunov`,
  `ctlti-lyapunov` and `pipe-network`, with JSON schemas, CLI verdicts,
  specific diagnostics and corpus files; sparse stability checking
  (`Cert.mul_eq_sum_support`); unknown kinds are rejected.
- Producers: Python (`stability_certificate`, `assembly_certificate`,
  `lyapunov_certificate`, `ct_lyapunov_certificate`,
  `pipe_network_certificate` and example scripts); C++, Java and Rust produce
  equilibrium, stability (inverse and assembly) and discrete-time Lyapunov
  certificates, content-identical to Python.
- Tooling: axiom audit of every declaration (`scripts/CheckAxioms.lean`),
  Batteries linters (`scripts/Lint.lean`) and Mathlib style linters on every
  build, generated import file (`scripts/mk_all.py`), module statistics
  (`scripts/module_stats.py`), CI-equivalent script (`scripts/ci_local.sh`),
  benchmarks (`scripts/benchmark.py`, weekly workflow).
- Website on GitHub Pages: homepage from the README and guides
  (`scripts/build_site.py`) and the doc-gen4 API reference (`Docs` workflow).
- Docs: `docs/organization.md` (layout, planned Mechanics and Energy folders,
  module conventions), `docs/state-of-the-art.md`, `docs/references.bib`;
  every module docstring follows Mathlib's structure. Paper updated.
- Community: `SECURITY.md` (private reporting of soundness issues),
  `CODEOWNERS`, updated PR template, starter issues.

### Changed
- Library reorganised by discipline: truss modules in
  `EngFacts/Civil/Truss/`, checkers in `EngFacts/Cert/{Truss,Control,Energy}/`,
  shared JSON helpers in `EngFacts/Cert/Basic`. Declaration names are
  unchanged; **import paths changed**.
- Lake package renamed `engfacts` (library and namespace stay `EngFacts`).
- Repository moved to https://github.com/engfacts-community/EngFacts.
- Copyright of the existing code: Alter Ego Engineering; contributors keep
  theirs (no CLA, Developer Certificate of Origin sign-off). Affiliation in
  `CITATION.cff` and the paper.

### Fixed
- Docs: the Java example needs Java 17+ (records), not 11.

## [0.1.0] - 2026-11-30 (internal milestone, not tagged)

### Added
- `Core`: type-level dimensions (`Dim`, `Quantity`), positivity refinements,
  finite graphs with a sound connectivity checker.
- `Control`: LTI state-space systems, superposition and free/forced
  decomposition, invariant sets, Lyapunov and ranking-function lemmas,
  quadratic Lyapunov test, series/parallel/output-feedback realisations.
- `Civil`: non-degenerate meshes, supports and boundary conditions,
  force-density equilibrium with global force and 2D moment balance.
- `Cert`: JSON truss certificate format, proof-carrying `VerifiedTruss`,
  `scripts/engfacts-check` CLI with `--json` output.
- Examples in Python (incl. Jupyter notebook), C++, Java and Rust.
- Documentation, disclaimer, citation metadata and paper draft.

[Unreleased]: https://github.com/englib-community/Englib/compare/v0.6.0...HEAD
[0.6.0]: https://github.com/englib-community/Englib/compare/v0.5.0...v0.6.0
[0.5.0]: https://github.com/englib-community/Englib/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/englib-community/Englib/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/englib-community/Englib/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/englib-community/Englib/releases/tag/v0.2.0
