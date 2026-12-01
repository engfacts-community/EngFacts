# How EngFacts is organised

EngFacts follows the conventions of [Mathlib](https://leanprover-community.github.io/contribute/index.html):
one folder per field, small focused modules, a structured docstring at the
top of every file, a docstring on every definition, and linters that CI
enforces. This page is the map of the library and the rules for growing it.

## Layout

The folder tree mirrors engineering disciplines. Namespaces follow the
objects (`EngFacts.Mesh`, `EngFacts.Boundary`, `EngFacts.StateSpace`), not the
folders, as in Mathlib.

| Folder | Contents | Status |
|---|---|---|
| `EngFacts/Core/` | foundations shared by every discipline: physical dimensions and units (`Units`), positivity refinements (`Bounds`), finite graphs (`Graph`), flows on networks and Tellegen's theorem (`FlowNetwork`), quadratic forms and exact PSD certificates (`QuadForm`, `QuadForm/Deriv`), potential and ranking functions on step maps (`Potential`) | v0.2 |
| `EngFacts/Control/` | state-space models (`StateSpace`), invariance and Lyapunov arguments (`Stability`), interconnections (`Feedback`), exact Lyapunov certificates (`Lyapunov/Discrete`, `Lyapunov/Continuous`), bounded disturbances and computation delay (`Lyapunov/Disturbance`, `Lyapunov/Delay`) | v0.2 |
| `EngFacts/Civil/Truss/` | pin-jointed trusses: meshes, supports, equilibrium, statics matrix and virtual work, stability and determinacy, assembly sequences, member strength and Euler buckling | v0.2 |
| `EngFacts/Energy/Hydraulic/` | water distribution networks (`PipeNetwork`): continuity, head loss, mass and power balance | v0.2 |
| `EngFacts/Energy/Grid/` | transmission grids, DC power flow, line limits, N−1 security for line and generator outages (`DCPowerFlow`) | v0.3 |
| `EngFacts/Mechanics/Statics/` | rigid-body statics: wrench systems, moment transfer (`Wrench`) | v0.3 |
| `EngFacts/Mechanics/Vibration/` | linear vibrations: energy balance, natural-frequency certificates (`Linear`), harmonic steady state and amplitude bounds (`Forced`), decay rates of free vibrations (`Decay`) | v0.3 |
| `EngFacts/Economics/` | discounted cash flow: NPV, IRR (`DiscountedCashFlow`) | v0.3 |
| `EngFacts/Cert/` | certificate checkers: shared JSON helpers (`Basic`), then one subfolder per discipline (`Truss/`, `Control/`, `Energy/`, `Mechanics/`, `Economics/`) | v0.2 |

### Planned disciplines

Each new discipline gets a top-level folder; nothing is created before it has
real content (no empty placeholder files).

| Folder (planned) | Examples of first content |
|---|---|
| `EngFacts/Mechanics/` | rigid bodies and kinematics, strength of materials (stress, strain, beam theory), fatigue |
| `EngFacts/Civil/Frame/`, `EngFacts/Civil/Geotech/` | frames with rotational DOFs, soil mechanics |
| `EngFacts/Energy/Hydraulic/` | pumps and valves, pressure requirements, hydropower |
| `EngFacts/Energy/Wind/` | power curves, Betz limit, rotor loads |
| `EngFacts/Energy/Solar/` | irradiance geometry, PV energy balance |
| `EngFacts/Energy/Nuclear/` | point kinetics, decay chains, criticality (`k_eff`) |
| `EngFacts/Energy/Grid/` | AC power flow, N−2, ramping limits |

Hydraulics needs only the mechanical dimensions. `Core.Units` will gain
electric current, temperature and amount of substance before the first
electrical, thermal or nuclear module lands. Network models share
`Core.FlowNetwork` (continuity, global balance, Tellegen's theorem).
Physics that is not specific to engineering (e.g. general thermodynamics,
electromagnetism) should come from [Physlib](https://github.com/leanprover-community/physlib)
or Mathlib when available, not be duplicated here.

### Dependencies

* `Core` depends on Lean core or Mathlib only.
* A discipline depends on `Core`, Mathlib, and other disciplines only when
  the engineering does (e.g. `Energy.Hydraulic` may use `Core.Graph`;
  `Control` must not depend on `Civil`).
* `Cert` depends on the disciplines it checks; disciplines never depend on
  `Cert`. Every certificate kind lives in `Cert/<Discipline>/`.
* Import the specific Mathlib files you need, never `import Mathlib`.

`EngFacts.lean` imports every module. It is generated: run
`python3 scripts/mk_all.py` after adding a file (CI checks it with
`--check`).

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
import EngFacts.Core.Graph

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
| [tutorial](tutorial.md) | first steps with the library |
| [certificate format](certificate-format.md) | writing a certificate producer in any language |
| [architecture](architecture.md) | dependency graph and design principles |
| this page | layout and conventions for contributors |
| [roadmap](roadmap.md), [state of the art](state-of-the-art.md) | where the project is going and why |
| [references.bib](references.bib) | bibliography of the library and of the paper |
| module docstrings | the authoritative description of each module, browsable in the [API reference](https://engfacts-community.github.io/EngFacts/docs/) |

The website (<https://engfacts-community.github.io/EngFacts/>) is built from these
files by `scripts/build_site.py` and the `Docs` workflow, which also runs
doc-gen4 on every push to `main`.
