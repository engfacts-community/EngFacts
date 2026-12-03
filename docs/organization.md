# How Englib is organised

Englib follows the conventions of [Mathlib](https://leanprover-community.github.io/contribute/index.html):
one folder per field, small focused modules, a structured docstring at the
top of every file, a docstring on every definition, and linters that CI
enforces. This page is the map of the library and the rules for growing it.

## Layout

The library has two layers and a set of domains.

* **`Core`: foundations.** Mathematics and physics that engineering
  disciplines share: units, graphs and flows, quadratic forms, potentials,
  dynamical systems and Lyapunov theory. In the OECD classification below
  these belong to the natural sciences (1.1 Mathematics, 1.3 Physical
  sciences), not to an engineering field.
* **Domains: one folder per field of the OECD *Fields of Research and
  Development* (FORD)** classification of the Frascati Manual, the
  classification used by research funders, statistics offices and
  bibliographic databases. An engineer who knows which field their problem
  belongs to knows which folder to open.
* **`Cert`: certificate checkers**, in a folder tree that mirrors the
  modules they check.

Namespaces follow the objects (`Englib.Mesh`, `Englib.StateSpace`,
`Englib.LinearVibration`), not the folders, as in Mathlib: moving a file
changes its import path, never the names of its declarations.

### Domains

| Folder | FORD field | Contents | Since |
|---|---|---|---|
| `Englib/Civil/` | 2.1 Civil engineering | `Truss/`: pin-jointed trusses (meshes, supports, equilibrium, statics matrix and virtual work, stability and determinacy, assembly sequences, member strength and Euler buckling); `Beam/`: bending, sections, column buckling, design check; `Frame/`: plane frames (equilibrium and strength); `Geotech/`: earth pressure, slopes, retaining walls, water in soil, footings, slow sinking of clay; `Concrete/`: sections in bending; `Cable/`: cables and arches; `Plate/`: round plates; `Seismic/`: buildings shaken sideways; `Hydrology/`: reservoirs; `Traffic/`: road traffic; `Building/`: insulation and heat loss (`HeatLoss`); `Hydraulic/OpenChannel`: critical depth, hydraulic jump; `Steel/`: Eurocode 3 clauses (`EN1993Compression`); `Hydraulic/`: water distribution networks (`PipeNetwork`: continuity, head loss, mass and power balance) | v0.2 |
| `Englib/Electrical/` | 2.2 Electrical, electronic and information engineering | `Circuits/`: linear circuits in direct and alternating current, values in time, switching (`Network`, `Waveform`, `Transient`); `Power/`: transmission grids, DC power flow, line limits, N−1 security for line and generator outages (`DCPowerFlow`), grids in alternating current (`ACGrid`), solar power and batteries (`Storage`); `Control/`: automation and control systems, i.e. interconnections (`Feedback`), limits of drift (`Drift`), controllers (`PID`), filters of measurements (`Kalman`), motors (`Machines/`), diodes, amplifiers, filters and logic (`Electronics/`), digital signals (`Signal/`) and sampled-data loops with a computation delay (`Delay`) | v0.2 |
| `Englib/Mechanical/` | 2.3 Mechanical engineering | `Statics/`: rigid-body statics, wrench systems (`Wrench`); `Strength/`: plane stress, torsion; `Wind/`: Betz limit; `Machine/`: gears, bolts, welds, springs, bearings; `Aerospace/`: rockets, orbits, flight; `Marine/`: floating boxes; `Robotics/`: two-link arm; `Fluid/`: pipes, pumps and fast gas (`Pipe`, `Turbulent`, `Pump`, `Gas`); `Thermal/` also holds heat exchangers (`HeatExchanger`), engines (`Engine`) and fins (`Conduction`); `Nuclear/`: reactor physics (`Multiplication`, `KEff`, `PointKinetics`, `Xenon`, `FuelUse`), heat (`FuelRod`, `DecayHeat`), `Shielding`, `Validation` against experiments (`PublishedBenchmarks`, `ThermalBenchmarks`, `LatticeBenchmarks`, `RodBenchmarks`, `ContainmentTests`), the rest of the plant (`Plant`, `SteamGenerator`, `Containment`, `PressureEquipment`), regulations by country (`CoreDesign`, `CriticalitySafety`, `CoreCooling`, `DoseLimits`); `Thermal/`: heat cycles (`HeatCycle`); `Pressure/`: thin vessels (`ThinVessel`); `Vibration/`: linear vibrations, natural frequencies (`Linear`), harmonic response (`Forced`), decay rates (`Decay`) | v0.3 |
| `Englib/Chemical/` | 2.4 Chemical engineering | reaction stoichiometry: element balance, conservation of mass, extent of reaction (`Stoichiometry`); tanks and tubes (`Reactor`), reactors that heat up (`HotReactor`), separation (`Flash`, `Distillation`), equilibrium (`Equilibrium`) | v0.4 |
| `Englib/Materials/` | 2.5 Materials engineering | composites: Voigt and Reuss bounds, rule of mixtures (`Composites`); fatigue (`Fatigue`) and cracks (`Fracture`) | v0.4 |
| `Englib/Medical/` | 2.6 Medical engineering | pharmacokinetics of repeated dosing, accumulation bound (`Pharmacokinetics`), dose check (`Dosing`), blood flow (`BloodFlow`), imaging (`Imaging`) | v0.4 |
| `Englib/Environmental/` | 2.7 Environmental engineering | treatment trains: removal in series, log removal values (`Treatment`); oxygen and noise (`River`) | v0.4 |
| `Englib/EnvironmentalBiotech/` | 2.8 Environmental biotechnology | chemostat with Monod kinetics: steady state and washout (`Chemostat`) | v0.4 |
| `Englib/IndustrialBiotech/` | 2.9 Industrial biotechnology | enzyme kinetics: Michaelis–Menten, Lineweaver–Burk, competitive inhibition (`EnzymeKinetics`); growth of cells (`Growth`) | v0.4 |
| `Englib/Nanotechnology/` | 2.10 Nano-technology | size effects: quantum confinement, surface-to-volume ratio (`SizeEffects`) | v0.4 |
| `Englib/Other/` | 2.11 Other engineering and technologies | `Food/`: thermal processing, D, z and F values (`ThermalProcessing`); `Industrial/`: project planning (`Schedule`), waiting lines (`Queue`), quality control (`Quality`), breakdowns (`Maintenance`) | v0.4 |
| `Englib/Economics/` | 5.2 Economics and business | engineering economics: discounted cash flow, NPV, IRR (`DiscountedCashFlow`) | v0.3 |

Every second-level field of FORD 2 (Engineering and technology), 2.1 to
2.11, has a folder with at least one real module; the folder names are
registered in `scripts/check_layers.py`. A field outside FORD 2 (such as
5.2) gets a folder only when its first module lands; no empty placeholder
folders or files are created. Folder names shorten the FORD names
(`EnvironmentalBiotech` for 2.8, `Other` for 2.11), and 2.11 is split by
topic (`Other/Food/`).

Inside a domain, subfolders name engineering topics (`Truss`, `Power`,
`Vibration`). FORD fixes only the fields (Table 2.2 of the Frascati Manual),
not the topics inside them, so placing a topic that could fit several fields
is an Englib decision, recorded here:

| Topic | Field | Why |
|---|---|---|
| control systems (`Electrical/Control`) | 2.2 | control and automation are traditionally part of electrical and information engineering |
| water distribution networks (`Civil/Hydraulic`) | 2.1 | municipal and hydraulic engineering |
| nuclear engineering (`Mechanical/Nuclear`) | 2.3 | reactor kinetics and thermal hydraulics of plants; nuclear physics itself is 1.3 |
| fuels and energy resources (planned) | 2.7 | environmental engineering |

### Core

| Module | Contents |
|---|---|
| `Core.Units`, `Core.Bounds` | physical dimensions and units; positivity and range refinements |
| `Core.Validity`, `Core.Redundancy`, `Core.Reliability` | range of validity of a model; redundancy and single failure; probability that a system works |
| `Core.Country` | ISO 3166 country codes, jurisdictions |
| `Core.Compliance` | compliance with laws, regulations and standards |
| `Core.Graph`, `Core.FlowNetwork` | finite graphs and connectivity; flows, continuity, Tellegen's theorem, walks as unit flows |
| `Core.QuadForm`, `Core.QuadForm.Deriv` | quadratic forms, exact positive-semidefiniteness certificates, derivatives along trajectories |
| `Core.Potential` | potential, ranking and Lyapunov functions on any step map |
| `Core.Saturation` | saturation (hyperbolic) kinetics `a s / (K + s)`, shared by enzyme (2.9) and microbial (2.8) kinetics |
| `Core.Dynamics.*` | state-space systems (`StateSpace`), invariance and Lyapunov arguments (`Stability`), exact Lyapunov certificates in discrete and continuous time and under bounded disturbances (`Lyapunov/`) |

### Where does a new module go?

1. If it is specific to one engineering field, it goes in that field's
   folder, even if it uses mathematics from `Core`. A model of a pump is
   mechanical engineering; a model of a pumping network for drinking water
   is civil (municipal) engineering.
2. If a second domain needs it, it moves to `Core` (or the shared part
   does). This is how state-space systems and Lyapunov theory came to be in
   `Core/Dynamics/`: control (2.2) and vibrations (2.3) both use them.
3. If it is mathematics or physics with no engineering content, it belongs
   upstream, in [Mathlib](https://github.com/leanprover-community/mathlib4) or
   [Physlib](https://github.com/leanprover-community/physlib), not here.
4. If the field is unclear, use the field of the journals where the model is
   usually published (FORD is the classification those journals are
   indexed under), and say so in the pull request.

### Themes across fields

Some subjects span several FORD fields. They are indexes, not folders:

| Theme | Where it lives |
|---|---|
| **Energy** | `Electrical/Power` (grids; later solar PV and AC power flow), `Civil/Hydraulic` (water networks; later hydropower), `Mechanical` (later wind turbines, thermal machines and nuclear engineering), `Environmental` (later fuels and energy resources) |
| **Dynamics and stability** | `Core/Dynamics`, `Electrical/Control`, `Mechanical/Vibration` |
| **Networks** | `Core/FlowNetwork`, `Civil/Hydraulic`, `Electrical/Power` |

### Planned content

| Folder (planned) | Examples of first content |
|---|---|
| `Civil/Geotech/` | exact bearing capacity, consolidation in time |
| `Civil/Hydraulic/` | pumps and valves, pressure requirements, hydropower |
| `Electrical/Power/` | AC power flow, N−2, ramping limits |
| `Electrical/Circuits/` | transformers, diodes and transistors, circuits without resistance |
| `Mechanical/Strength/` | strain, stress in three dimensions, contact |
| `Mechanical/Wind/` | power curves, rotor loads |
| `Mechanical/Nuclear/` | decay chains, burnup of many nuclides, transport; benchmarks of power reactor fuel with published parameters; more countries |
| `Mechanical/Thermo/` | cycles and heat exchangers |
| `Chemical/` (2.4) | reactor mass and energy balances, chemical equilibrium |

`Core.Units` takes its dimensions from Physlib: the seven base quantities of
the International System, including current, temperature and amount.

### Dependencies

Checked in CI by `scripts/check_layers.py`:

* `Core` imports `Core` only (plus Lean core, Batteries, Mathlib and Physlib).
* A domain imports `Core` and its own modules only. Domains never import
  each other: shared material moves to `Core`.
* `Cert/<path>/` checks the modules under `<path>/`; it imports `Cert.Basic`,
  checkers of the same domain, `Core` and the domains it checks. Nothing
  outside `Cert` imports `Cert`.
* Every top-level folder is `Core`, `Cert`, or a domain registered with its
  FORD code.

Import the specific Mathlib files you need, never `import Mathlib`.
`Englib.lean` imports every module. It is generated: run
`python3 scripts/mk_all.py` after adding a file (CI checks it with
`--check`).

### Reference

OECD (2015), *Frascati Manual 2015: Guidelines for Collecting and Reporting
Data on Research and Experimental Development*, Table 2.2, "Fields of R&D
classification" (known as FORD), page 59,
<https://doi.org/10.1787/9789264239012-en>. The field codes and names used
here (1.1 Mathematics, 1.3 Physical sciences, 2.1 Civil engineering,
2.2 Electrical engineering, electronic engineering, information engineering,
2.3 Mechanical engineering, 2.4 Chemical engineering, 2.5 Materials
engineering, 2.6 Medical engineering, 2.7 Environmental engineering,
5.2 Economics and business) were checked against that table.

## Writing a module

Every file starts with the copyright header, then imports, then a module
docstring with these sections (omit empty ones):

```lean
/-
Copyright (c) 2026 Your Name (or your employer). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Your Name
-/
import Mathlib.Data.Matrix.Basic
import Englib.Core.Graph

/-!
# Title in plain engineering language

One or two paragraphs: the engineering problem and the model.

## Main definitions

* `Foo`: what it means for an engineer.

## Main statements

* `Foo.bar`: the result, in words.

## Implementation notes

Modelling choices, scope limits, why the definition looks the way it does.

## References

* [Author, *Title*][bibkey]   -- entries in docs/references.bib

## Tags

keyword, keyword
-/
```

Rules, all checked or reviewed:

1. **Naming** as in Mathlib: `snake_case` theorems, `UpperCamelCase` types
   and `Prop`-valued definitions (`IsMechanism`, `LoadCarrying`), and
   `lowerCamelCase` functions (`verifyStability`).
2. **A docstring on every definition and theorem**, saying in engineering
   terms what it means (Batteries' `docBlame` linter).
3. **Lines of at most 100 characters**, standard header (Mathlib's style
   linters, enabled in `lakefile.toml`).
4. **No `sorry`, `admit` or `native_decide`**; only the standard axioms
   (`scripts/CheckAxioms.lean`).
5. **`Prop` for specifications, `Bool` or `Decidable` for checking**, with a
   soundness theorem linking them.
6. **Scope in the docstring**: say what the model does *not* cover (see
   [DISCLAIMER.md](../DISCLAIMER.md)). Engineering can bite.

## Documentation map

| Document | For |
|---|---|
| [README](../README.md) | overview, module table, quick start |
| [beginner's guide](beginners-guide.md) | add your own work, from zero |
| [tutorial](tutorial.md) | first steps with the library |
| [certificate format](certificate-format.md) | writing a certificate producer in any language |
| [architecture](architecture.md) | dependency graph and design principles |
| this page | layout and conventions for contributors |
| [roadmap](roadmap.md), [state of the art](state-of-the-art.md) | where the project is going and why |
| [references.bib](references.bib) | bibliography of the library and of the paper |
| module docstrings | the authoritative description of each module, browsable in the [API reference](https://englib-community.github.io/Englib/docs/) |

The website (<https://englib-community.github.io/Englib/>) is built from these
files by `scripts/build_site.py` and the `Docs` workflow, which also runs
doc-gen4 on every push to `main`.
