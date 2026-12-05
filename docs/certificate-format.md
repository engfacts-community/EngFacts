# Certificate formats

Englib reads one hundred and twelve kinds of certificates, distinguished by the `kind` field:

| `kind` | Claims | Section |
|---|---|---|
| `"truss-equilibrium"` (or absent) | a given state is in static equilibrium | [Chemical equilibrium certificates](#chemical-equilibrium-certificates) |
| `"truss-design"` | equilibrium, plus member strength and a named buckling law | [Design certificates](#design-certificates) |
| `"truss-stability"` | the truss carries every load (or is a mechanism) | [Stability certificates](#stability-certificates) |
| `"dlti-lyapunov"` | `x[k+1] = A x[k]` is exponentially stable | [Lyapunov certificates](#lyapunov-certificates) |
| `"ctlti-lyapunov"` | `ẋ = A x` is exponentially stable | [Continuous time](#continuous-time-ctlti-lyapunov) |
| `"dc-power-flow"` | a DC power flow solution with every line within its limit (optionally N−1 secure) | [DC power flow certificates](#dc-power-flow-certificates) |
| `"vibration-frequency"` | every natural frequency is at least a bound | [Natural-frequency certificates](#natural-frequency-certificates) |
| `"vibration-decay"` | every free vibration decays at least like `e^{−αt}` | [Vibration-decay certificates](#vibration-decay-certificates) |
| `"forced-vibration"` | the steady-state response to a harmonic load stays within amplitude limits | [Forced-vibration certificates](#forced-vibration-certificates) |
| `"static-equilibrium"` | applied loads and reactions balance (3D, within tolerances) | [Static-equilibrium certificates](#static-equilibrium-certificates) |
| `"k-eff-bounds"` | the multiplication factor of a discrete reactor model lies in a bracket | [Multiplication factor certificates](#multiplication-factor-certificates) |
| `"k-eff-validation"` | a calculation is subcritical, inside the range of its benchmarks | [Validation certificates](#validation-certificates) |
| `"core-cooling"` | accident results respect the criteria of a country | [Core cooling certificates](#core-cooling-certificates) |
| `"beam"` | bending stress and deflection stay within limits | [Beam certificates](#beam-certificates) |
| `"frame"` | a plane frame is in equilibrium and its members are strong enough | [Frame certificates](#frame-certificates) |
| `"pump"` | flow, suction and motor of a pump, inside the range of the tests | [Pump certificates](#pump-certificates) |
| `"heat-exchanger"` | enough heat passes between two streams, inside the range of the tests | [Heat exchanger certificates](#heat-exchanger-certificates) |
| `"circuit"` | currents and voltages of a linear circuit stay within limits | [Circuit certificates](#circuit-certificates) |
| `"fatigue"` | the damage of repeated loads is within a limit, inside the range of the tests | [Fatigue certificates](#fatigue-certificates) |
| `"pipe-loss"` | the head loss of a pipe is within a limit, inside the range of the tests | [Pipe loss certificates](#pipe-loss-certificates) |
| `"drift"` | a controlled machine never goes beyond its limits | [Drift certificates](#drift-certificates) |
| `"footing"` | pressure and settlement of a footing within limits | [Footing certificates](#footing-certificates) |
| `"heat-loss"` | the heating of a building is strong enough | [Heat loss certificates](#heat-loss-certificates) |
| `"flash"` | the share of vapour of a mixture lies in a bracket | [Flash certificates](#flash-certificates) |
| `"storage"` | solar panels and a battery meet a demand | [Storage certificates](#storage-certificates) |
| `"tolerance"` | a weighted sum of parts with tolerances stays within limits | [Tolerance certificates](#tolerance-certificates) |
| `"concrete-section"` | a reinforced concrete section carries a moment and its steel yields first (no standard is checked) | [Concrete section certificates](#concrete-section-certificates) |
| `"schedule"` | a plan is possible and no plan is shorter | [Schedule certificates](#schedule-certificates) |
| `"floating"` | a box-shaped barge comes back after a tilt | [Floating certificates](#floating-certificates) |
| `"cable"` | a cable carries a uniform load and does not sag too much | [Cable certificates](#cable-certificates) |
| `"storeys"` | a building pushed sideways by given forces is strong and stiff enough (no standard is checked) | [Storeys certificates](#storeys-certificates) |
| `"logic"` | two circuits of NAND gates give the same outputs | [Logic certificates](#logic-certificates) |
| `"amplifier"` | the gain of an amplifier with feedback stays within limits | [Amplifier certificates](#amplifier-certificates) |
| `"queue"` | a waiting line with few places loses few customers | [Queue certificates](#queue-certificates) |
| `"sampling"` | both risks of a sampling plan are small | [Sampling certificates](#sampling-certificates) |
| `"dosing"` | repeated doses stay between two concentrations (not medical advice) | [Dosing certificates](#dosing-certificates) |
| `"ac-grid"` | a grid in alternating current gives the powers asked, within its limits | [AC grid certificates](#ac-grid-certificates) |
| `"spring"` | the stress of a coil spring is allowed and its coils do not touch | [Spring certificates](#spring-certificates) |
| `"joint-group"` | a group of bolts or welds carries its load (no standard is checked) | [Joint group certificates](#joint-group-certificates) |
| `"pid"` | a controller with three actions keeps a mass stable | [PID certificates](#pid-certificates) |
| `"chemical-equilibrium"` | a chemical reaction stops inside a bracket | [Chemical equilibrium certificates](#chemical-equilibrium-certificates) |
| `"column"` | a distillation column has enough ideal stages | [Column certificates](#column-certificates) |
| `"braking"` | a car stops within a free distance | [Braking certificates](#braking-certificates) |
| `"route"` | no route between two places is shorter | [Route certificates](#route-certificates) |
| `"risk"` | the chance of an accident is below a limit | [Risk certificates](#risk-certificates) |
| `"bill"` | a bill of quantities stays within a budget | [Bill certificates](#bill-certificates) |
| `"water"` | a water or steam state agrees with IAPWS-IF97, inside its range | [Water certificates](#water-certificates) |
| `"boiler"` | a heat power turns a steam flow of feed water into steam (IAPWS-IF97 values) | [Boiler and turbine certificates](#boiler-and-turbine-certificates) |
| `"turbine"` | a steam flow through a turbine gives a shaft power (IAPWS-IF97 values) | [Boiler and turbine certificates](#boiler-and-turbine-certificates) |
| `"wet-steam"` | the enthalpy of wet steam (IAPWS-IF97 on the saturation line) | [Wet steam certificates](#wet-steam-certificates) |
| `"wet-turbine"` | a steam flow through a turbine with a wet outlet gives a shaft power | [Wet steam certificates](#wet-steam-certificates) |
| `"cables"` | every circuit stays within its voltage-drop limit | [Cable certificates](#cable-certificates) |
| `"pv-string"` | a solar string stays below the inverter limit on the coldest day | [Solar string certificates](#solar-string-certificates) |
| `"erlang"` | enough lines: the share of blocked calls stays below a target | [Erlang certificates](#erlang-certificates) |
| `"clash"` | the list of clashes of a building model is exactly right | [Clash certificates](#clash-certificates) |
| `"fibre"` | an optical fibre link delivers enough light, with a margin | [Fibre certificates](#fibre-certificates) |
| `"joists"` | each floor joist bends less than its limit | [Joist certificates](#joist-certificates) |
| `"reverberation"` | a room's echo dies away fast enough (Sabine) | [Reverberation certificates](#reverberation-certificates) |
| `"vessel"` | the wall of a thin tank or pipe is thick enough for its pressure | [Vessel certificates](#vessel-certificates) |
| `"retaining-wall"` | a gravity retaining wall neither slides nor tips over | [Retaining wall certificates](#retaining-wall-certificates) |
| `"crack"` | a crack is too small to grow suddenly (fracture mechanics) | [Crack certificates](#crack-certificates) |
| `"bearing"` | a rolling bearing survives its mix of loads | [Bearing certificates](#bearing-certificates) |
| `"weight-balance"` | a loaded aircraft is within its mass and centre of gravity limits | [Weight and balance certificates](#weight-and-balance-certificates) |
| `"hazard"` | the hazard index of several chemicals at a site is at most 1 | [Hazard certificates](#hazard-certificates) |
| `"parcel-area"` | the area of a land parcel is exactly the one claimed | [Parcel area certificates](#parcel-area-certificates) |
| `"ald"` | enough deposition cycles to reach a film thickness | [ALD certificates](#ald-certificates) |
| `"irrigation"` | the water applied plus the rain covers the need of a crop | [Irrigation certificates](#irrigation-certificates) |
| `"aeration"` | a tank supplies enough oxygen to its microbes | [Aeration certificates](#aeration-certificates) |
| `"remediation"` | a decaying pollutant falls below a target by a given time | [Remediation certificates](#remediation-certificates) |
| `"following"` | a car behind stops before the car in front does | [Following certificates](#following-certificates) |
| `"ramp"` | a ramp is no steeper than allowed | [Ramp certificates](#ramp-certificates) |
| `"capacity"` | every item carries its demand | [Capacity certificates](#capacity-certificates) |
| `"draught"` | a ship stays within its largest draught in less dense water | [Draught certificates](#draught-certificates) |
| `"loan"` | equal payments repay a loan in time | [Loan certificates](#loan-certificates) |
| `"traverse"` | the corrected legs of a traverse follow the Bowditch rule, so the traverse closes | [Traverse certificates](#traverse-certificates) |
| `"runoff"` | the area-weighted runoff coefficient of a site is at most a limit | [Runoff certificates](#runoff-certificates) |
| `"compost"` | the C:N ratio of a compost mix lies in a target range | [Compost certificates](#compost-certificates) |
| `"conveyor"` | a belt conveyor carries at least the required mass flow | [Conveyor certificates](#conveyor-certificates) |
| `"torsion-box"` | the shear stress in a closed thin-walled section under torque is within an allowed stress | [Torsion box certificates](#torsion-box-certificates) |
| `"pcr"` | a PCR run gives at least a target number of copies | [PCR certificates](#pcr-certificates) |
| `"bragg"` | every layer of a mirror is a quarter-wave layer | [Bragg mirror certificates](#bragg-mirror-certificates) |
| `"sprayer"` | a sprayer applies no more than the largest rate allowed | [Sprayer certificates](#sprayer-certificates) |
| `"stall"` | a speed is above the stall speed | [Stall certificates](#stall-certificates) |
| `"sterilization"` | a number of decimal reductions leaves at most a target number of survivors | [Sterilization certificates](#sterilization-certificates) |
| `"deadweight"` | a cargo fits within the deadweight of a ship | [Deadweight certificates](#deadweight-certificates) |
| `"grade"` | a vehicle can climb a grade | [Grade certificates](#grade-certificates) |
| `"biogas"` | a digester feed gives at least the energy needed | [Biogas certificates](#biogas-certificates) |
| `"contour"` | the height of a point between two surveyed points is the interpolated one | [Contour certificates](#contour-certificates) |
| `"break-even"` | a planned quantity makes no loss | [Break-even certificates](#break-even-certificates) |
| `"scaffold"` | oxygen reaches every cell of a scaffold fed from one face | [Scaffold certificates](#scaffold-certificates) |
| `"thermal-shock"` | a restrained plate survives a sudden temperature change | [Thermal shock certificates](#thermal-shock-certificates) |
| `"motion-profile"` | a trapezoidal move covers a distance within a time limit | [Motion profile certificates](#motion-profile-certificates) |
| `"divider"` | the output of a voltage divider stays in a window for every resistor value within tolerance | [Divider certificates](#divider-certificates) |
| `"recycling"` | several waste streams together reach a recycling target | [Recycling certificates](#recycling-certificates) |
| `"risk-reserve"` | a reserve covers the expected cost of the risks of a project | [Risk reserve certificates](#risk-reserve-certificates) |
| `"landauer"` | a nanoscale conductor conducts at least a required conductance | [Landauer certificates](#landauer-certificates) |
| `"linear-system"` | the floating-point answer of a linear model is close to the exact one, and within limits | [Linear system certificates](#linear-system-certificates) |
| `"plastic-collapse"` | a ductile structure carries a required load factor, with its collapse factor bracketed | [Plastic collapse certificates](#plastic-collapse-certificates) |
| `"lp-optimal"` | a plan is the cheapest within a gap, among all plans that meet the constraints | [Optimal plan certificates](#optimal-plan-certificates) |
| `"combinations"` | a linear structure holds under every combination of its actions | [Load combination certificates](#load-combination-certificates) |
| `"robust"` | a design formula stays within limits for every value of its inputs in their ranges | [Robust check certificates](#robust-check-certificates) |
| `"potential-network"` | the potentials and flows of a network (electric, thermal, groundwater) found by a solver are within limits | [Potential network certificates](#potential-network-certificates) |
| `"buckling"` | a structure is stable for every load factor up to a given value | [Buckling certificates](#buckling-certificates) |
| `"trajectory"` | every true solution of a differential equation stays near a solver's path and within limits | [Trajectory certificates](#trajectory-certificates) |
| `"root"` | an equation has a solution in a given range, for every value of the other inputs | [Root certificates](#root-certificates) |
| `"steam-generator"` | enough heat is transferred, inside the range of the tests | [Steam generator certificates](#steam-generator-certificates) |
| `"containment"` | the pressure stays within the design one, inside the range of the tests | [Containment certificates](#containment-certificates) |
| `"nuclear-steel"` | a steel respects the rule of a country | [Pressure equipment certificates](#pressure-equipment-certificates) |
| `"main-circuit"` | a main circuit in service respects the rule of a country | [Pressure equipment certificates](#pressure-equipment-certificates) |
| `"worker-dose"` | monthly doses respect the limits for workers of a chosen country | [Worker dose certificates](#worker-dose-certificates) |
| `"cash-flow"` | exact NPV; an IRR lies in a bracket (unique for conventional cash flows) | [Cash-flow certificates](#cash-flow-certificates) |
| `"pipe-network"` | a water network state satisfies continuity exactly and energy within a tolerance | [Pipe network certificates](#pipe-network-certificates) |

Any other `kind` is rejected.

# Equilibrium certificates

A truss certificate is a JSON object that **claims** a static equilibrium
state of a pin-jointed truss. `scripts/englib-check` accepts it only if the
claim holds exactly. The machine-readable schema is
[`schemas/truss-certificate.schema.json`](../schemas/truss-certificate.schema.json);
the authoritative definition is `Englib/Cert/Civil/Truss/Equilibrium.lean`.

## Numbers

All numbers are exact rationals `{"num": <integer>, "den": <positive integer>}`.
Integers may be arbitrarily large. Fractions need not be in lowest terms.
**Floating-point values are not accepted**: convert them explicitly (see
`examples/python/Englib_truss_certificates.ipynb`).

## Fields

| Field | Type | Meaning |
|---|---|---|
| `dim` | integer `d` | spatial dimension (2 or 3 in practice; any `d` is accepted) |
| `coords` | `n × d` rationals | node coordinates; `n` = number of rows |
| `elements` | list of `{u, v, q}` | element between node indices `u`, `v` (0-based) with force density `q` |
| `loads` | `n × d` rationals | applied nodal loads `P` |
| `supports` | list of `{node, restrained}` | `restrained` has `d` booleans, at least one `true` |
| `reactions` | `n × d` rationals | support reactions `r` |

Units must be coherent (e.g. m, N, N/m) but are **not** recorded or checked
in v0.1.

## Model and sign conventions

Force density `q_e = N_e / L_e` (axial force over length), **positive in
tension**. Element `e = (u, v)` exerts on node `u` the force
`q_e (x_v − x_u)` and on node `v` the force `q_e (x_u − x_v)`.

## What is checked

A certificate is accepted iff all of the following hold:

1. `coords`, `loads`, `reactions` have `n` rows of exactly `d` entries; no
   zero denominators;
2. every element has `u, v < n` and `u ≠ v`;
3. no element joins two nodes with identical coordinates;
4. every support has `node < n`, `d` flags and at least one `true` flag;
5. there is at least one support, and every supported node belongs to some
   element;
6. reactions vanish on every unrestrained degree of freedom;
7. **nodal equilibrium** holds exactly at every node and in every direction:
   `Σ_e contrib_e(i) + P_i + r_i = 0`.

On acceptance Lean holds a proof of 6 and 7 (plus the proofs embedded in the
mesh and boundary objects for 2–5), and the library theorems give global
force balance and, for `d = 2`, global moment balance.

## Error messages

| Message | Cause |
|---|---|
| `coords: expected n rows, got m` / `...[i]: expected d entries` | shape |
| `...: zero denominator` | a `den` is 0 |
| `elements[j]: node k out of range` | index ≥ `n` |
| `elements[j]: endpoints coincide` | `u = v` |
| `mesh: some element has coincident endpoint coordinates` | zero-length element |
| `supports[j]: ...` | bad support |
| `boundary: no supports, or a supported node belongs to no element` | boundary |
| `reactions act on unrestrained DOFs` | admissibility |
| `nodal equilibrium fails` | equilibrium |

# Design certificates

A `truss-design` certificate is an equilibrium certificate (all fields
above, with `"kind": "truss-design"`) plus:

| Field | Type | Meaning |
|---|---|---|
| `members` | one object per element, in element order | `area` `A`, `allowableStress` `σ_allow`, `yieldStress` `σ_y`, `youngModulus` `E`, `secondMoment` `I` (about the buckling axis), all rationals `> 0` |
| `strengthLaw` | `{"name": "allowable-stress", "version": 1}` | the strength law |
| `bucklingLaw` | `{"name", "version"}` | `euler` 1 or `johnson-parabola` 1 |
| `bucklingFactor` | rational `γ > 0` | safety factor on the buckling load |
| `effectiveLengthFactor` | rational `k > 0` | effective length `k ℓ` (`1` for pinned ends) |
| `piSqLower` | rational `c > 0` | used in place of `π²`; at most the square of `3.14159265358979323846` |

All are required: a certificate without a named law is rejected.

Schema: [`schemas/truss-design.schema.json`](../schemas/truss-design.schema.json);
authoritative definitions: `Englib/Civil/Truss/Strength.lean`,
`Englib/Cert/Civil/Truss/Design.lean`.

**What is checked**, exactly over `ℚ`, after the equilibrium checks: for
every member with force density `q` and squared length `ℓ²`,

* strength: `q² ℓ² ≤ (A σ_allow)²`;
* buckling, if `q < 0`, with `T = k² ℓ²` and `N_y = A σ_y`:
  * `euler` 1: `γ² q² ℓ² T² ≤ (c E I)²`;
  * `johnson-parabola` 1: `N_y T ≤ 2 c E I` (range of the law) and
    `γ² q² ℓ² ≤ (N_y (1 − N_y T / (4 c E I)))²`.

**What it proves** (`Cert.VerifiedDesign.strength`, `.buckling`), over `ℝ`,
with the axial force `N = q · √ℓ²`:

* `|N| ≤ A σ_allow` for every member;
* for every member in compression, `|N|` is at most the capacity of the named
  law (`BucklingLaw.capacity`): `π² E I / (γ T)` for `euler` 1, and
  `N_y (1 − N_y T / (4 π² E I)) / γ` for `johnson-parabola` 1.

**Limits.** This compares forces with a formula. Whether the formula suits a
real member is an engineering decision: Euler's load overestimates short
members, and Johnson's formula is empirical. No law here is a design code.
Not covered: imperfections, local and lateral-torsional buckling, connections,
self-weight and bending, out-of-plane buckling, fatigue, dynamics. See
[DISCLAIMER.md](../DISCLAIMER.md).

**Error messages**: those of equilibrium certificates, then
`strengthLaw: unknown law …`, `bucklingLaw: unknown law …`,
`members: expected m entries …`, `members[j].<field> must be > 0`,
`<parameter> must be > 0`,
`members[j]: strength check fails (axial force exceeds area × allowableStress)`,
`members[j]: buckling check fails (law <name> version <v>: above its capacity or outside its range)`,
`piSqLower is not a certified lower bound of π²`.

`examples/python/truss_design.py` produces certificates
(`design_certificate`) for a steel Warren truss and prints floating-point
utilisations for information.

# Stability certificates

A stability certificate says whether a supported truss can carry **every**
nodal load (first-order statics of the pin-jointed model, exact coordinates).
Machine-readable schema:
[`schemas/truss-stability.schema.json`](../schemas/truss-stability.schema.json);
authoritative definition: `Englib/Cert/Civil/Truss/Stability.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"truss-stability"` | required |
| `dim`, `coords`, `supports` | as above | geometry and supports |
| `elements` | list of `{u, v}` | connectivity only (no force densities) |
| `rightInverse` | `(m + r) × (d·n)` rationals | **exactly one** of these three … |
| `mechanism` | `n × d` rationals | … |
| `assembly` | list of `n` steps | … |
| `base` | list of `d(d+1)/2` `{node, direction}` | optional, only with `assembly` |

Here `m` is the number of elements and `r` the number of distinct restrained
DOFs.

### The statics matrix

`S = [A | E]` has one row per DOF, numbered `node · d + direction`, and one
column per unknown: first the `m` force densities (element order), then the
reactions at the restrained DOFs **sorted by** `node · d + direction`. Column
`j < m` holds the forces of element `j = (u, v)` at unit force density
(`x_v − x_u` in the rows of `u`, `x_u − x_v` in the rows of `v`); a reaction
column is the unit vector of its DOF. Valid equilibrium states are exactly
the solutions of `S (q, r) = −P`.

### What is checked and what it proves

* **`rightInverse` `G`**: rows ordered like the columns of `S`, columns like
  the rows of `S`. Accepted iff `S · G = I` exactly. Proves that every load
  `P` is carried, by `q, r = G(−P)` (`Boundary.loadCarrying_of_submatrix`).
  If moreover `m + r = d·n`, the verdict is **determinate**: the equilibrium
  state is unique for every load (`Boundary.determinate_of_loadCarrying_of_count`;
  over a field, determinate ⇔ carries every load ∧ `m + r = d·n`). Otherwise
  the verdict is **stable** (stable and statically indeterminate, i.e. with
  redundancy).
* **`mechanism` `u`**: displacement of each node. Accepted iff `u ≠ 0`, `u`
  vanishes at every restrained DOF, and no element lengthens to first order:
  `⟨x_v − x_u, u_v − u_u⟩ = 0`. Proves (by virtual work) that some load cannot
  be carried at all (`Boundary.not_loadCarrying_of_mechanism`).

* **`assembly`**: one step per node, in placement order:
  `{"node": v, "constraints": [c₁, …, c_d]}` where each `c` is
  `{"element": j}` (a member joining `v` to a node placed **earlier**) or
  `{"direction": k}` (a fixed direction of `v`). The checker builds the
  `d × d` matrix of constraint directions of each node (member direction
  `x_w − x_v`, or the unit vector `e_k`), inverts it itself and checks the
  inverse exactly. Two variants:
  * **from the ground** (no `base`): fixed directions are restrained
    directions. Every node is then held by supports and earlier nodes, so no
    mechanism exists (`Boundary.eq_zero_of_assembly`).
  * **with a rigid base** (`base` present): for trusses held by their
    supports only as a whole, like a simply supported Warren truss. `base`
    lists `d(d+1)/2` directions (3 in the plane, 6 in space) on which the
    rigid motions (translations, and rotations `x_l e_k − x_k e_l` for
    `k < l`) are independent; fixed directions in the assembly are the base
    directions. The checker also verifies that the rigid motions stretch no
    member and that the supports stop every rigid motion (a left inverse of
    the `r × d(d+1)/2` matrix of rigid motions at the restrained directions).
    Then every displacement that stretches no member is a rigid motion
    (`Mesh.RigidBase.Valid.eq_combination`), and the supports stop it
    (`Boundary.eq_zero_of_rigidBase`).

  Either way the verdict is **stable** or, if `m + r = d·n`, **determinate**,
  as for `rightInverse`. The certificate has `d` small integers per node
  instead of `(m + r)·d·n` rationals, and checking it is cheap. Read
  backwards, the sequence is the method of joints. It is a sufficient
  condition only: some stable trusses have no assembly sequence (they need
  Henneberg's type-II step); use `rightInverse` for those.

The two outcomes exclude each other, and for exact rational data exactly one
certificate exists (both proved: `Boundary.loadCarrying_iff_no_mechanism`).
(of `rightInverse` and `mechanism`). Compute it with
`python/englib_cert` (`stability_certificate`), which uses
`G = Sᵀ(S Sᵀ)⁻¹` or a vector of the left null space of `S`;
`assembly_certificate` searches greedily for an assembly sequence, first from
the ground, then with a rigid base.

**Limits.** This is linear, small-displacement statics of an ideal
pin-jointed model. "Stable" says nothing about strength, buckling, large
displacements, or how close the truss is to a mechanism: a nearly
singular `S` still gets a valid (huge) `G`. See [DISCLAIMER.md](../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `kind: expected "truss-stability"` | wrong kind |
| `give exactly one of rightInverse, mechanism, assembly` / `missing rightInverse, mechanism or assembly` | certificate field |
| `rightInverse: expected k rows ...` | shape (must be `(m + r) × (d·n)`) |
| `rightInverse: [A \| E] · G ≠ I (entry (…, …) is x, expected y)` | wrong inverse; first mismatch shown |
| `mechanism: displacement field is zero` | `u = 0` |
| `mechanism: moves a restrained DOF` | `u` not zero at a support |
| `mechanism: element j changes length` | `u` stretches element `j` |
| `assembly: expected n steps (one per node), got k` / `assembly step t: node v is placed twice` | every node must be placed exactly once |
| `assembly step t: expected d constraints, got k` / `…: give exactly one of element, direction` | step shape |
| `assembly step t (node v): the d constraints are not independent` | singular constraint matrix |
| `assembly step t (node v): constraint i is neither a member to a node placed earlier nor a restrained direction of node v` | inadmissible constraint (with `base`: "… nor a base direction") |
| `base: expected D directions (the number of rigid motions), got k` | `base` must have `d(d+1)/2` entries |
| `base: the rigid motions are not independent on the base directions` | badly chosen base |
| `supports: they do not stop every rigid motion (the truss can move as a whole)` | the supported truss is a mechanism |

Shape, mesh and support errors are as for equilibrium certificates.

# Lyapunov certificates

A Lyapunov certificate claims that the discrete-time linear system
`x[k+1] = A x[k]` is exponentially stable. Schema:
[`schemas/dlti-lyapunov.schema.json`](../schemas/dlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Discrete.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop, e.g. `A − B K`) |
| `P` | `n × n` rationals | Lyapunov matrix, `V(x) = xᵀ P x` |
| `epsilon` | rational `ε` | must be `> 0` |
| `rho` | rational `ρ` | contraction rate, `0 ≤ ρ < 1` |
| `L1`, `D1` | `n × n`, `n` | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0` |
| `L2`, `D2` | `n × n`, `n` | `ρ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |
| `disturbance` | optional object | `{"bound": [δ₁, …, δₙ], "eta": η}`: disturbances `|w[k]ᵢ| ≤ δᵢ`, with `δᵢ ≥ 0`, `η > 0` and `(1 + η) ρ < 1` |

All identities are checked **exactly**. `P` need not be symmetric and `L1`,
`L2` need not be triangular: any factorisation with a nonnegative diagonal
proves semidefiniteness.

### What it proves

For every initial state `x₀`, with `x_k = Aᵏ x₀` and `V(x) = xᵀ P x`:

* `V(x_k) ≤ ρᵏ V(x₀)` (`LyapunovCert.Valid.decay`);
* `(x_k)ᵢ² ≤ ρᵏ V(x₀) / ε` for every component `i` (`Valid.sq_le`);
* every component tends to `0` (`Valid.tendsto_zero`).

With a `disturbance`, for every trajectory of `x[k+1] = A x[k] + w[k]` with
`|w[k]ᵢ| ≤ δᵢ`, and with `ρ' = (1 + η) ρ` and `γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`:

* `x[k]ᵢ² ≤ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ')) / ε`
  (`Cert.VerifiedLyapunov.disturbed_sq_le`): exponential decay towards the
  **ultimate bound** `(1 + 1/η) γ / ((1 − ρ') ε)`, which `englib-check`
  reports as `ultimateBound` (an exact rational).

The bound is sufficient, not tight: an ellipsoid argument is usually
conservative by one or two orders of magnitude
(`examples/python/digital_controller.py` compares it with a simulation).
A controller with a one-sample computation delay is certified by passing
the augmented matrix `[[A, B K], [I, 0]]` as `A`
(`Control.Delay`).

`examples/python/lyapunov.py` produces certificates: it solves
`AᵀPA − P = −I` exactly (so `P ≽ I`), and uses `ε = 1/2`,
`ρ = 1 − 1/(2·trace P)` and exact `LDLᵀ` factorisations. You may supply your
own `P` (for example from a floating-point LMI solver, rationalised): the
checker arbitrates.

**Limits.** Exact linear model only: sampling, saturation, model
uncertainty and nonlinear effects are not covered. Quantisation and
rounding are covered only through a `disturbance` whose bounds you must
justify, and a computation delay only through the one-sample model, which
assumes the control task always finishes within the sampling period. See [DISCLAIMER.md](../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `A: expected n rows ...`, `D1: expected n entries ...` | shape (`n` is the number of rows of `A`) |
| `epsilon must be > 0` / `rho must satisfy 0 ≤ rho < 1` | scalars |
| `D1[i] is negative` / `D2[i] is negative` | diagonal sign |
| `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ` | first factorisation wrong |
| `rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ` | second factorisation wrong (e.g. certificate for another `A`) |
| `disturbance.bound[i] is negative`, `disturbance.eta must be > 0` | disturbance data |
| `disturbance: need (1 + eta)·rho < 1` | `η` too large for this `ρ` |

## Continuous time (`ctlti-lyapunov`)

A `ctlti-lyapunov` certificate claims that `ẋ = A x` is exponentially stable.
Schema: [`schemas/ctlti-lyapunov.schema.json`](../schemas/ctlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Continuous.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`. The fields are those of
`dlti-lyapunov` with `alpha` instead of `rho`:

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"ctlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop) |
| `P`, `epsilon`, `L1`, `D1` | as above | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0`, `ε > 0` |
| `alpha` | rational `α` | decay rate, `α > 0` |
| `L2`, `D2` | `n × n`, `n` | `−(Aᵀ P + P A) − 2α P = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |

**What it proves.** The certificate is checked over `ℚ` and transported to
`ℝ` (`CTLyapunovCert.Valid.map_rat`). For every real solution of `ẋ = A x`:

* `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))` for `s ≤ t` (`Valid.decay`);
* `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0` (`Valid.sq_le`);
* every component tends to `0` (`Valid.tendsto_zero`).

`examples/python/lyapunov_continuous.py` produces certificates: it solves
`AᵀP + PA = −I` exactly and uses `ε = 1/(2·trace P⁻¹)`,
`α = 1/(4·trace P)` and exact `LDLᵀ` factorisations. These choices always
work for a Hurwitz `A` but give a conservative `α`; you may supply your own
`P`, `ε`, `α`.

**Limits.** Exact linear model only: discretisation, saturation, delays,
the controller's implementation and model uncertainty are not covered.

**Error messages** are those of `dlti-lyapunov`, with
`alpha must be > 0` and `-(Aᵀ·P + P·A) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ`.

# Pipe network certificates

A `pipe-network` certificate claims a steady state of a water distribution
network. Schema: [`schemas/pipe-network.schema.json`](../schemas/pipe-network.schema.json);
authoritative definitions: `Englib/Civil/Hydraulic/PipeNetwork.lean`,
`Englib/Cert/Civil/Hydraulic/PipeNetwork.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"pipe-network"` | required |
| `pipes` | list of `{u, v, resistance}` | pipe from node `u` to node `v` (flow orientation), head loss `r Q \|Q\|`, `r > 0` |
| `reservoirs` | list of `{node, head}` | fixed-head nodes, at least one, distinct |
| `demands` | `n` rationals | water withdrawn at each node |
| `flows` | one rational per pipe | positive from `u` to `v` |
| `heads` | `n` rationals | hydraulic head at each node; `n` is the length of this list |
| `tolerance` | rational | bound on the energy residual of every pipe |

Units must be coherent, e.g. heads in m, flows in m³/s, resistances in s²/m⁵
(Darcy–Weisbach: `r = 8 f L / (g π² D⁵)`).

**What is checked.** Continuity **exactly** at every junction (net outflow
through the pipes equals minus the demand), heads at reservoirs as given, and
`|H_u − H_v − r Q |Q|| ≤ tolerance` on every pipe. Looped networks have
irrational solutions in general, hence the tolerance; branched networks can
be certified with `tolerance = 0`.

**What it proves**, for the certified state (`State.Valid`):

* the reservoirs supply exactly the total demand (`Valid.total_supply`);
* power balance, `Σ Q (H_u − H_v) = Σ H (supply − demand)` (Tellegen,
  `Valid.power_balance`);
* the pipes dissipate at least `Σ (r |Q|³ − tolerance · |Q|)`
  (`Valid.dissipation_ge`);
* the head drops along every pipe with `Q > 0` and `r Q² > tolerance`
  (`Valid.head_lt_of_flow_pos`).

It does not prove that the state is close to the exact solution of the
network equations (that needs a stability estimate of the equations), nor
anything about pressures, pumps, valves, minor losses or transients.
`examples/python/pipe_network.py` produces certificates: a Newton solve in
floating point, rational flows that satisfy continuity exactly on a spanning
forest of the reservoirs, and heads propagated exactly along it.

**Error messages**: shape errors as for other kinds;
`pipes[j].resistance must be > 0`, `pipes[j]: endpoints coincide`,
`reservoirs: at least one reservoir is needed`, `reservoirs[t]: node i repeated`,
`continuity fails at junction i: outflow …, demand …`,
`heads[i] differs from the head of reservoir i`,
`pipes[j]: energy residual … exceeds the tolerance …`.

# DC power flow certificates

A `dc-power-flow` certificate claims a DC power flow solution of a
transmission grid in which every line is within its thermal limit. Schema:
[`schemas/dc-power-flow.schema.json`](../schemas/dc-power-flow.schema.json);
authoritative definitions: `Englib/Electrical/Power/DCPowerFlow.lean`,
`Englib/Cert/Electrical/Power/DCPowerFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dc-power-flow"` | required |
| `lines` | list of `{u, v, susceptance, limit}` | line from bus `u` to bus `v`, susceptance `b > 0` and thermal limit (p.u.) |
| `slack` | bus index | reference bus, angle `0` |
| `injections` | `n` rationals | generation minus load at each bus (p.u.); the slack entry is ignored |
| `angles` | `n` rationals | bus voltage angles (rad); `n` is the length of this list |

**What is checked**, exactly: the slack angle is `0`; Kirchhoff's current
law at every other bus, with line flows `f = b (θ_u − θ_v)`; `|f| ≤ limit`
on every line. The DC model is linear, so exact rational solutions exist
and the certificate has no tolerance.

**What it proves**: the slack generator balances the other injections
(`Valid.slack_balance`), `Σ θ P = Σ f²/b ≥ 0` (`Valid.angle_power`), and
every line is within its limit (`VerifiedDCPowerFlow.within_limits`).

**N−1 security** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `emergencyLimits` | one rational per line | post-contingency limits (default: `limit`) |
| `contingencies` | one `{line, angles}` per line, each line exactly once | bus angles after the outage of `line` |

For every line `k`, the checker verifies that the angles are a valid power
flow with line `k` out of service (slack angle `0`, Kirchhoff's law with
line `k` carrying nothing) and that every other line is within its
emergency limit. Then the verdict is `n-1-secure` and
`VerifiedDCPowerFlow.n1Secure` proves `DCGrid.N1Secure`. An outage that
islands part of the grid has no valid post-contingency flow, so such a grid
cannot be certified. `dc_power_flow_certificate(grid, n1=True,
emergency_factor=...)` computes the states exactly or reports the first
failing outage.

**Generator outages** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `generators` | list of `{bus, output, participation, capacity}` | base output, participation factor `≥ 0` and capacity (p.u.) |
| `generatorContingencies` | one `{generator, angles}` per generator, each exactly once | bus angles after the outage of `generator` |

When generator `k` trips, each other generator `j` takes the share
`α_j / Σ_{l≠k} α_l` of its output (`DCGrid.redispatch`; the slack bus
absorbs the rest automatically). For every `k` the checker verifies a valid
power flow for the redispatched injections, every line within its emergency
limit, and every remaining generator within its capacity
(`DCGrid.GenSecure`); Lean also proves that the lost output is exactly
replaced (`sum_redispatch`). The base injections are taken as given: their
consistency with the generator outputs is the producer's responsibility.

**Limits.** The DC approximation itself: no losses, reactive power or voltage
magnitudes, no AC feasibility. N−1 covers single line outages with
unchanged injections and single generator outages with redispatch by
participation factors (no N−2, ramping limits, protection or dynamics).

**Error messages**: shape errors; `contingencies: expected one per line`,
`contingencies[t]: line k listed twice`,
`contingency of line k: the angles are not a valid post-contingency power flow`,
`contingency of line k: line j exceeds its emergency limit`;
`slack: bus i out of range`,
`lines[j].susceptance must be > 0`, `angles[i]: the slack angle must be 0`,
`Kirchhoff's current law fails at bus i: outflow …, injection …`,
`lines[j]: flow … exceeds the limit …`.

# Natural-frequency certificates

A `vibration-frequency` certificate claims that every natural circular
frequency `ω` of `M ẍ + K x = 0` satisfies `ω² ≥ λ`, i.e. every natural
frequency `f = ω / 2π ≥ √λ / 2π`. Schema:
[`schemas/vibration-frequency.schema.json`](../schemas/vibration-frequency.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Linear.lean`,
`Englib/Cert/Mechanical/Vibration/Frequency.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-frequency"` | required |
| `M`, `K` | `n × n` rationals | mass and stiffness matrices (coherent units, e.g. kg and N/m) |
| `lambda` | rational `λ` | claimed lower bound on every `ω²` (rad²/s²) |
| `epsilon`, `L0`, `D0` | rational, `n × n`, `n` | `M − ε I = L0 · diag(D0) · L0ᵀ`, `ε > 0`, `D0 ≥ 0` (mass positive definite) |
| `L`, `D` | `n × n`, `n` | `K − λ M = L · diag(D) · Lᵀ`, `D ≥ 0` |

**What it proves**: `λ xᵀ M x ≤ xᵀ K x` for every `x` (Rayleigh bound), and
for every real mode `K φ = μ M φ`, `φ ≠ 0`: `λ ≤ μ = ω²`
(`VerifiedFrequency.le_of_mode`).

**Two-sided bound** (optional `trialVector` `φ`, `φᵀ M φ > 0`): the checker
computes `μ = R(φ) = φᵀ K φ / φᵀ M φ` exactly, and Lean proves that `λ` and every
other Rayleigh lower bound are at most `μ` (`VerifiedFrequency.bound_le_upper`).
By the classical Rayleigh–Ritz theorem (**not formalised** in Englib), the
smallest `ω²` is the greatest Rayleigh lower bound, hence
`ω₁² ∈ [λ, μ]` and `T₁ ∈ [2π/√μ, 2π/√λ]`. `frequency_certificate(M, K,
trial_iterations=4)` adds a trial vector from exact inverse iteration.

`examples/python/vibration.py` produces certificates: the largest `λ` with
`K − λ M` positive definite, found by bisection with exact `LDLᵀ`
factorisations, rounded down.

**Limits.** Linear model with exact matrices; the bound concerns the model,
not the built structure (mass and stiffness modelling errors are not
covered), and says nothing about response amplitudes or damping.

**Error messages**: shape errors; `epsilon must be > 0`, `D0[i] is negative`,
`D[i] is negative`, `M - epsilon·I ≠ L0·diag(D0)·L0ᵀ`,
`K - lambda·M ≠ L·diag(D)·Lᵀ`.

# Vibration-decay certificates

A `vibration-decay` certificate claims that every free vibration of
`M ẍ + C ẋ + K x = 0` decays at least like `e^{−α t}`. Schema:
[`schemas/vibration-decay.schema.json`](../schemas/vibration-decay.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Decay.lean`,
`Englib/Cert/Mechanical/Vibration/Decay.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-decay"` | required |
| `M`, `C`, `K`, `Minv` | `n × n` rationals | mass, damping, stiffness, and `M⁻¹` (checked: `Minv · M = I`) |
| `P`, `epsilon`, `alpha`, `L1`, `D1`, `L2`, `D2` | as for `ctlti-lyapunov`, size `2n` | Lyapunov certificate for `A = [[0, I], [−M⁻¹K, −M⁻¹C]]`, state `(x, ẋ)` with displacements first |

**What it proves** (`VerifiedDecay.sq_le`): for every real free vibration,
every displacement satisfies `x_i(t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`
(velocities likewise, `decay_vel_sq_le`), and the structure comes to rest.

`examples/python/vibration_decay.py` produces certificates with the energy
weighting `Q = blockdiag(K, M)` and the largest certifiable `α`, within a
few percent of the true decay rate of the slowest mode.

**Error messages**: shape errors; `Minv · M ≠ I`, `epsilon must be > 0`,
`alpha must be > 0`, `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ`,
`-(AᵀP + PA) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ for A = …`.

# Forced-vibration certificates

A `forced-vibration` certificate claims the steady-state response of
`M ẍ + C ẋ + K x = F cos(Ω t)` and a bound on every displacement amplitude.
Schema: [`schemas/forced-vibration.schema.json`](../schemas/forced-vibration.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Forced.lean`,
`Englib/Cert/Mechanical/Vibration/Forced.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"forced-vibration"` | required |
| `M`, `C`, `K` | `n × n` rationals | mass, damping and stiffness matrices |
| `F` | `n` rationals | load amplitude |
| `omega` | rational `Ω` | excitation circular frequency (rad/s) |
| `a`, `b` | `n` rationals | response `x(t) = a cos(Ω t) + b sin(Ω t)` |
| `amplitudeLimits` | `n` rationals `A ≥ 0` | required bound on each displacement |

**What is checked**, exactly: `(K − Ω² M) a + Ω C b = F`,
`(K − Ω² M) b − Ω C a = 0`, and `a_i² + b_i² ≤ A_i²` for every `i`. The
steady-state equations are linear, so for rational data the response is
rational and the check has no tolerance.

**What it proves**, over `ℝ`: `x` solves the equation of motion at every
time (`VerifiedForced.isForcedSolution`) and `|x_i(t)| ≤ A_i` for all `t`
(`VerifiedForced.abs_le`). Any other solution differs from `x` by a free
vibration, whose energy never increases with dissipative damping
(`IsForcedSolution.sub`, `energy_antitone`).

`examples/python/forced_vibration.py` produces certificates
(`forced_vibration_certificate` solves the `2n × 2n` system exactly).

**Limits.** One harmonic load and its steady state; linear viscous damping;
the model, not the built structure. Transients are covered only through the
energy argument above.

**Error messages**: shape errors;
`(K - Ω²M)·a + Ω·C·b ≠ F: a, b are not the steady-state response`,
`(K - Ω²M)·b - Ω·C·a ≠ 0: …`, `degree of freedom i: amplitude exceeds amplitudeLimits[i]`.

# Static-equilibrium certificates

A `static-equilibrium` certificate claims that applied loads and support
reactions balance: the form of the global equilibrium check of a 3D frame
load combination. Schema:
[`schemas/static-equilibrium.schema.json`](../schemas/static-equilibrium.schema.json);
authoritative definitions: `Englib/Mechanical/Statics/Wrench.lean`,
`Englib/Cert/Mechanical/Statics/Equilibrium.lean`.

| Field | Type | Meaning |
|---|---|---|
| `applied`, `reactions` | lists of `{point, force, moment}` (3 rationals each; `moment` defaults to 0) | wrenches: nodal loads, resultants of member loads (at the load centroid), support reactions |
| `forceTolerance`, `momentTolerance` | rationals | bounds on each component of `Σ F` and of `Σ (p × F + M)` about the origin |

**What it proves** (`VerifiedEquilibrium.abs_momentAbout_le`): the moment
about **any** point `A` is within `τ_M + (|A₀| + |A₁| + |A₂|) τ_F` per axis;
with zero tolerances, it vanishes about every point. Floating-point solver
results enter through exact conversion, with the residual as tolerance
(`static_equilibrium_certificate`).

**Limits.** Rigid-body statics only: no check of the internal forces, the
deformations, or the load model.

**Error messages**: shape errors; `force balance fails along X: |ΣF| = … > …`,
`moment balance about the origin fails about Y: |ΣM| = … > …`.

# Multiplication factor certificates

A `k-eff-bounds` certificate brackets `k` in the discrete criticality problem
`F φ = k M φ`. Schema:
[`schemas/k-eff-bounds.schema.json`](../schemas/k-eff-bounds.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/KEff.lean`,
`Englib/Cert/Resources/Nuclear/KEff.lean`.

| Field | Type | Meaning |
|---|---|---|
| `loss`, `production` | square matrices of rationals | `M` (leakage, absorption, scattering), `F` (fission) |
| `importance` | rationals | `w`, an approximate adjoint flux |
| `lower`, `upper` | rationals | bracket of `k` |

**What it proves** (`VerifiedKEff.mem_Icc`): every real non-negative, non-zero
flux that solves the problem has its `k` in the bracket. A poor `w` only makes
the bracket wider.

**Limits.** The discrete model only: mesh, cross sections and geometry are not
covered. Existence of a non-negative flux is not proved.

**Error messages**: shape errors, `weighted loss … is not positive`, `lower
bound … not proved`, `upper bound … not proved`.

# Validation certificates

A `k-eff-validation` certificate gives a program, its benchmarks with their
parameters, and a calculation. Schema:
[`schemas/k-eff-validation.schema.json`](../schemas/k-eff-validation.schema.json);
authoritative definitions: `Englib/Core/Validity.lean`,
`Englib/Resources/Nuclear/Validation.lean`,
`Englib/Cert/Resources/Nuclear/Validation.lean`.

| Field | Type | Meaning |
|---|---|---|
| `program`, `library` | strings | validated program and nuclear data, with versions |
| `benchmarks` | list of `measured`, `uncertainty`, `calculated`, `parameters` | experiments and their calculation |
| `application` | `program`, `library`, `parameters`, `calculated`, `uncertainty`, `margin` | the calculation to accept |

**Range.** It is computed from the benchmarks: every parameter of the
application must lie between two of them, and no parameter may be left out.
Another program or library is refused. **Out of range there is no proof.**

**What it proves** (`VerifiedValidation.keffTrue_lt_one`): the real `k` is below `1`, if evidence
shows that in range the code errs no more than on the benchmarks.

**Limits.** One parameter at a time: unusual combinations and gaps between
benchmarks are not detected. Unrecorded parameters cannot be checked.

**Error messages**: shape errors, `out of range: …`, `uncertainty is less than the worst
bias …`, `k with uncertainty is not below 1 …`.

# Core cooling certificates

A `core-cooling` certificate gives `cladding` (°C), `oxidation` and `hydrogen`
(fractions), with `country` and `law`. Schema:
[`schemas/core-cooling.schema.json`](../schemas/core-cooling.schema.json); definitions:
`Englib/Resources/Nuclear/CoreCooling.lean`,
`Englib/Cert/Resources/Nuclear/CoreCooling.lean`. Transcribed so far: `US`,
`10-cfr-50.46-v1` (a regulation), and `FR`, `technical-guidelines-2000-surge-line-v1` (a
guide, for one accident, whose limits are strict: 1200 °C is refused). Coolable geometry and long-term cooling remain evidence; the calculation
itself is not checked.

# Beam certificates

A `beam` certificate gives, in consistent units, `support` (`"simple"`: two supports, point load
at mid span; `"cantilever"`: held at one end, point load at the other), `span`, `uniform` (load
per unit length), `point`, `modulus` (Young), `inertia`, `fibre` (distance from the axis to the
farthest fibre), and the limits `stress` and `deflection`. The checker computes the bounds
itself. Schema: [`schemas/beam.schema.json`](../schemas/beam.schema.json); definitions:
`Englib/Civil/Beam/Design.lean`, `Englib/Cert/Civil/Beam/Design.lean`.

**What it proves** (`VerifiedBeam.simple`, `VerifiedBeam.cantilever`): in Euler-Bernoulli theory,
stress and deflection are within the limits along the beam (on half of it for `"simple"`, the
other half being symmetric). Not checked: shear, sideways and local buckling, supports.

# Frame certificates

A `frame` certificate gives `coords` (two per node), `loads` and `reactions` (per node:
horizontal force, vertical force, anticlockwise moment), `supports` (`node` and three flags
`restrained`) and `members`. A member goes from node `u` to node `v`; `fx`, `fy` and `ms` are the
forces and moment acting on it at `u`, and `me` the moment at `v`. Its strengths are `axial`,
`shear` and `bending`; `bound` is a bound of its axial force, which is checked. Schema:
[`schemas/frame.schema.json`](../schemas/frame.schema.json); definitions:
`Englib/Civil/Frame/Equilibrium.lean`, `Englib/Cert/Civil/Frame/Equilibrium.lean`.

**What it proves** (`VerifiedFrame.strength`): members and nodes are in exact equilibrium, and
everywhere in every member `|N| / axial + |M| / bending ≤ 1` and `|V| ≤ shear`. Not checked:
that the state is the elastic one, buckling, deflections, joints, second-order effects. For
ductile frames, the static theorem of plasticity is the evidence that links an equilibrium
within the strength to the real frame.

# Pump certificates

A `pump` certificate gives, in consistent units, the pump curve `shutoff - fall Q²`, the head
asked by the pipes `static + loss Q²`, their largest errors `curveError` and `pipeError`, the
suction side (`suction`, `suctionLoss`, `required`, `margin`), `weight` (of the fluid, per unit
volume), `efficiency`, `motor` (power), the bracket `lo`, `hi` of the flow, and `tests` and
`conditions` (lists of named parameters). Schema:
[`schemas/pump.schema.json`](../schemas/pump.schema.json); definitions:
`Englib/FluidThermal/Fluid/Pump.lean`, `Englib/Cert/FluidThermal/Fluid/Pump.lean`.

**Range.** `lo` and `hi` are compared with the parameter `flow` of the tests. Every other
parameter of the tests (such as the speed) must be given as a condition.

**What it proves** (`VerifiedPump.flow_mem`, `power_le`, `Pump.suction_ok`): the flow lies between
`lo` and `hi`, the suction head is enough there, and the motor is strong enough. Evidence: the
head falls with the flow, the pipes ask for more with more flow, and the errors at the two ends.

# Heat exchanger certificates

A `heat-exchanger` certificate gives `arrangement` (`"parallel"` or `"counter"`), `hotFlow` and
`coldFlow` (mass flow times heat capacity), `conductance` (dirt included), `hot` and `cold` (inlet
temperatures), `needed` (heat), `tests` and `conditions`. Schema:
[`schemas/heat-exchanger.schema.json`](../schemas/heat-exchanger.schema.json); definitions:
`Englib/FluidThermal/Heat/HeatExchanger.lean`,
`Englib/Cert/FluidThermal/Heat/HeatExchanger.lean`.

**Range.** Flows and inlet temperatures are always compared with the tests.

**What it proves** (`VerifiedHeatExchanger.needed_le_heat`): at least `needed` heat passes, for
every conductance at least the stated one. The bound uses the geometric mean of the temperature
differences, so a need very close to the exact heat can be refused.

# Circuit certificates

A `circuit` certificate gives `ground` (the node with voltage zero), `branches` and `nodes`. A
branch goes from `u` to `v` with resistance `r > 0`, reactance `x` (positive for a coil, negative
for a capacitor), a voltage source `eRe`, `eIm` pushing current from `u` to `v`, the current `iRe`,
`iIm` and its `limit`. A node has the current fed in from outside `jRe`, `jIm`, the voltage `vRe`,
`vIm` and its `limit`. Pairs are real and imaginary parts; all values are peak values. In direct
current, reactances and imaginary parts are zero. Schema:
[`schemas/circuit.schema.json`](../schemas/circuit.schema.json); definitions:
`Englib/Electrical/Circuits/Network.lean`, `Englib/Cert/Electrical/Circuits/Network.lean`.

**What it proves** (`VerifiedElectricCircuit.abs_current_le`, `voltage_le`): in every real solution
of Kirchhoff's and Ohm's laws, currents (at every moment) and voltages are within their limits.
Not checked: that the parts are linear and have the stated values, switching on, other frequencies.

# Fatigue certificates

A `fatigue` certificate gives the curve (life `constant / S ^ slope` at the stress range `S`), the
`limit` of the damage, the `history` (a list of `stress` range and number of `cycles`), `tests` and
`conditions`. Schema: [`schemas/fatigue.schema.json`](../schemas/fatigue.schema.json); definitions:
`Englib/Materials/Fatigue.lean`, `Englib/Cert/Materials/Fatigue.lean`.

**Range.** Every stress range of the history is compared with the parameter `stress` of the tests.

**What it proves** (`VerifiedFatigue.damage_le`): the sum of cycles over lives is within the limit.
That this rule and this curve are right for the part is evidence.

# Pipe loss certificates

A `pipe-loss` certificate gives, in consistent units, `friction` (upper bound of the Darcy friction
factor), `length`, `diameter`, `roughness` (size of the bumps), `speed`, `viscosity` (kinematic),
`gravity`, `allowed` (head loss), `tests` and `conditions`. Schema:
[`schemas/pipe-loss.schema.json`](../schemas/pipe-loss.schema.json); definitions:
`Englib/FluidThermal/Fluid/Turbulent.lean`, `Englib/Cert/FluidThermal/Fluid/Turbulent.lean`.

**Range.** The parameters `reynolds` and `roughness` (relative to the diameter) of the tests are
always compared with the values computed from the data.

**What it proves** (`VerifiedPipeLoss.loss_le`): the head loss is at most `allowed`, if evidence
shows that in range the friction factor is at most `friction`.

# Drift certificates

A `drift` certificate gives the matrix `A` of `x[k+1] = A x[k] + w[k]`, the tolerance
`spread` of each entry, the largest `disturbance` and `start`, a claimed `box` and the `limit`. Schema: [`schemas/drift.schema.json`](../schemas/drift.schema.json);
definitions: `Englib/Control/Drift.lean`, `Englib/Cert/Control/Drift.lean`.

**What it proves**: no state ever goes beyond `limit`, for every matrix within the tolerance (it
may change at every step) and every disturbance within its bound. Nothing is claimed between steps.

# Footing certificates

A `footing` certificate gives `width` (direction of the moment), `length`, `load`, `moment`, the
allowed `pressure`, `layers` (`thickness`, `stiffness`: lower bound) and the allowed `settlement`. Schema: [`schemas/footing.schema.json`](../schemas/footing.schema.json);
definitions: `Englib/Civil/Geotech/Footing.lean`, `Englib/Cert/Civil/Geotech/Footing.lean`.

**What it proves**: the pressure is nowhere negative nor above `pressure`; the settlement is at most
`settlement` if no layer gets more than the largest pressure of the footing.

# Heat loss certificates

A `heat-loss` certificate gives `room` and `cold` temperatures, the loss per degree `extra` of
joints and air changes, `heating`, the lowest surface temperature `dew`, and `walls` (`area`,
resistances `inside` and `outside` of the air, `layers`). Schema: [`schemas/heat-loss.schema.json`](../schemas/heat-loss.schema.json);
definitions: `Englib/Building/HeatLoss.lean`, `Englib/Cert/Building/HeatLoss.lean`.

**What it proves**: whenever it is no colder outside than `cold`, the loss is at most `heating` and
every inside surface is at least at `dew`.

# Flash certificates

A `flash` certificate gives the fractions `z` of a feed, the equilibrium numbers `k`, and a bracket
`lo`, `hi` of the share of vapour. Schema: [`schemas/flash.schema.json`](../schemas/flash.schema.json);
definitions: `Englib/Chemical/Flash.lean`, `Englib/Cert/Chemical/Flash.lean`.

**What it proves**: a split into vapour and liquid exists, and every split lies in the bracket.

# Storage certificates

A `storage` certificate gives the efficiencies `into` and `out` of a battery, its energies `start`,
`reserve` and `capacity`, the limits `maxCharge`, `maxDischarge`, `maxBought` per step, and `hours`
(`solar`, `demand`, `bought`, `charge`, `discharge`). Schema: [`schemas/storage.schema.json`](../schemas/storage.schema.json);
definitions: `Englib/Electrical/Power/Storage.lean`, `Englib/Cert/Electrical/Power/Storage.lean`.

**What it proves**: the demand is met at every step if the forecasts are cautious; the battery stays
between reserve and capacity, and ends at least as full as it started.

# Tolerance certificates

A `tolerance` certificate gives
`parts` (`weight`, `nominal`, `tolerance`), `low` and `high`.
Schema: [`schemas/tolerance.schema.json`](../schemas/tolerance.schema.json); definitions: `Englib/Core/Uncertainty.lean`,
`Englib/Cert/Core/Uncertainty.lean`.

**What it proves**: a weighted sum of parts with tolerances stays within limits.

# Concrete section certificates

A `concrete-section` certificate gives
`width`, `depth`, `steel`, `yield`, `modulus`, `stress`, `ratio`, `strain`, `moment`.
Schema: [`schemas/concrete-section.schema.json`](../schemas/concrete-section.schema.json); definitions: `Englib/Civil/Concrete/Section.lean`,
`Englib/Cert/Civil/Concrete/Section.lean`.

**What it proves**: a reinforced concrete section carries a moment and its steel yields first (no standard is checked).

# Schedule certificates

A `schedule` certificate gives
`duration`, `before` (pairs of tasks, numbered from 0), `start`, `finish` and a `critical` chain.
Schema: [`schemas/schedule.schema.json`](../schemas/schedule.schema.json); definitions: `Englib/Manufacturing/Schedule.lean`,
`Englib/Cert/Manufacturing/Schedule.lean`.

**What it proves**: a plan is possible and no plan is shorter.

# Floating certificates

A `floating` certificate gives
`length`, `breadth`, `deck`, `mass`, `centre`, `water`, `tilt`, `margin`.
Schema: [`schemas/floating.schema.json`](../schemas/floating.schema.json); definitions: `Englib/Maritime/Floating.lean`,
`Englib/Cert/Maritime/Floating.lean`.

**What it proves**: a box-shaped barge comes back after a tilt.

# Cable certificates

A certificate of kind `cable` gives
`span`, `load`, `pull`, `strength`, `sag`.
Schema: [`schemas/cable.schema.json`](../schemas/cable.schema.json); definitions:
`Englib/Civil/Cable/Cable.lean`, `Englib/Cert/Civil/Cable/Cable.lean`.

**What it proves**: a cable carries a uniform load and does not sag too much.

# Storeys certificates

A certificate of kind `storeys` gives
`force`, `stiffness`, `strength`, `drift` (lists, lowest floor first).
Schema: [`schemas/storeys.schema.json`](../schemas/storeys.schema.json); definitions:
`Englib/Civil/Seismic/Storeys.lean`, `Englib/Cert/Civil/Seismic/Storeys.lean`.

**What it proves**: a building pushed sideways by given forces is strong and stiff enough (no standard is checked).

# Logic certificates

A certificate of kind `logic` gives
`inputs` (how many), and two circuits `left` and `right`, each with `gates` (the two wires each NAND
gate reads) and `outputs` (wires). Wires are numbered: first the inputs, then one per gate.
Schema: [`schemas/logic.schema.json`](../schemas/logic.schema.json); definitions:
`Englib/Electronics/Logic.lean`, `Englib/Cert/Electronics/Logic.lean`.

**What it proves**: two circuits of NAND gates give the same outputs.

# Amplifier certificates

A certificate of kind `amplifier` gives
`alone`, `rLow`, `rHigh`, `sLow`, `sHigh`, `low`, `high`.
Schema: [`schemas/amplifier.schema.json`](../schemas/amplifier.schema.json); definitions:
`Englib/Electronics/Amplifier.lean`, `Englib/Cert/Electronics/Amplifier.lean`.

**What it proves**: the gain of an amplifier with feedback stays within limits.

# Queue certificates

A certificate of kind `queue` gives
`arrive`, `serve`, `places`, `lost`.
Schema: [`schemas/queue.schema.json`](../schemas/queue.schema.json); definitions:
`Englib/Manufacturing/Queue.lean`, `Englib/Cert/Manufacturing/Queue.lean`.

**What it proves**: a waiting line with few places loses few customers.

# Sampling certificates

A certificate of kind `sampling` gives
`size`, `allowed`, `good`, `refuse`, `bad`, `miss`.
Schema: [`schemas/sampling.schema.json`](../schemas/sampling.schema.json); definitions:
`Englib/Manufacturing/Quality.lean`, `Englib/Cert/Manufacturing/Quality.lean`.

**What it proves**: both risks of a sampling plan are small.

# Dosing certificates

A certificate of kind `dosing` gives
`dose`, `keepLow`, `keepHigh`, `after`, `low`, `high`.
Schema: [`schemas/dosing.schema.json`](../schemas/dosing.schema.json); definitions:
`Englib/Biomedical/Dosing.lean`, `Englib/Cert/Biomedical/Dosing.lean`.

**What it proves**: repeated doses stay between two concentrations (not medical advice).

# AC grid certificates

A certificate of kind `ac-grid` gives
`buses`, `lines`, `tolerance`, `low`, `high`.
A bus has `re`, `im`, `active`, `reactive`, `free`; a line `u`, `v`, `r`, `x`, `limit`.
Schema: [`schemas/ac-grid.schema.json`](../schemas/ac-grid.schema.json); definitions:
`Englib/Electrical/Power/ACGrid.lean`, `Englib/Cert/Electrical/Power/ACGrid.lean`.

**What it proves**: a grid in alternating current gives the powers asked, within its limits.

# Spring certificates

A certificate of kind `spring` gives
`force`, `coil`, `wire`, `turns`, `modulus`, `correction`, `allowed`, `room`.
Schema: [`schemas/spring.schema.json`](../schemas/spring.schema.json); definitions:
`Englib/Mechanical/Machine/Spring.lean`, `Englib/Cert/Mechanical/Machine/Spring.lean`.

**What it proves**: the stress of a coil spring is allowed and its coils do not touch.

# Joint group certificates

A certificate of kind `joint-group` gives
`pieces`, `fx`, `fy`, `moment`, `allowed`. A piece has `area`, `x` and `y`, from the centre.
Schema: [`schemas/joint-group.schema.json`](../schemas/joint-group.schema.json); definitions:
`Englib/Mechanical/Machine/Group.lean`, `Englib/Cert/Mechanical/Machine/Group.lean`.

**What it proves**: a group of bolts or welds carries its load (no standard is checked).

# PID certificates

A certificate of kind `pid` gives
`massLow`, `massHigh`, `damping`, `stiffness`, `kp`, `ki`, `kd`.
Schema: [`schemas/pid.schema.json`](../schemas/pid.schema.json); definitions:
`Englib/Control/PID.lean`, `Englib/Cert/Control/PID.lean`.

**What it proves**: a controller with three actions keeps a mass stable.

# Chemical equilibrium certificates

A certificate of kind `chemical-equilibrium` gives
`start`, `reactant`, `product`, `constant`, `lo`, `hi`.
Schema: [`schemas/chemical-equilibrium.schema.json`](../schemas/chemical-equilibrium.schema.json); definitions:
`Englib/Chemical/Equilibrium.lean`, `Englib/Cert/Chemical/Equilibrium.lean`.

**What it proves**: a chemical reaction stops inside a bracket.

# Column certificates

A certificate of kind `column` gives
`volatility`, `reflux`, `feed`, `top`, `share`, `above`, `stages`.
Schema: [`schemas/column.schema.json`](../schemas/column.schema.json); definitions:
`Englib/Chemical/Distillation.lean`, `Englib/Cert/Chemical/Distillation.lean`.

**What it proves**: a distillation column has enough ideal stages.

# Braking certificates

A certificate of kind `braking` gives
`speed`, `reaction`, `slowing`, `distance`.
Schema: [`schemas/braking.schema.json`](../schemas/braking.schema.json); definitions:
`Englib/Automotive/Braking.lean`, `Englib/Cert/Automotive/Braking.lean`.

**What it proves**: a car stops within a free distance.

# Route certificates

A certificate of kind `route` gives
`links` (`a`, `b`, `length`; one way), `route` (places in order) and `prices` (one per place).
Places are numbered from 0. On the route, each length is the difference of two prices.
Schema: [`schemas/route.schema.json`](../schemas/route.schema.json); definitions:
`Englib/Communications/Routing.lean`, `Englib/Cert/Communications/Routing.lean`.

**What it proves**: no route between two places is shorter.

# Risk certificates

A certificate of kind `risk` gives
`parts` (largest chance of failure of each), `causes` (sets of parts, numbered from 0) and `limit`.
Schema: [`schemas/risk.schema.json`](../schemas/risk.schema.json); definitions:
`Englib/Practice/Risk.lean`, `Englib/Cert/Practice/Risk.lean`.

**What it proves**: the chance of an accident is below a limit.

# Cable certificates

A `cables` certificate gives, for each circuit, `resistivity` (Ω mm²/m at the working temperature),
`length` (m), `current` (A), `area` (mm²) and `maxDrop` (V). Single phase, out and back: the drop is
`2 L I ρ / A`. Schema: [`schemas/cables.schema.json`](../schemas/cables.schema.json).

**What it proves**: every circuit is within its limit, also for any shorter length or smaller
current; when it fails, the checker gives the smallest section that would pass.

# Solar string certificates

A `pv-string` certificate gives `inverterMax` (V), `voc` (V, one module at `tref`), `beta` (1/K),
`tref` and `tmin` (°C) and `modules` (a whole number). Schema:
[`schemas/pv-string.schema.json`](../schemas/pv-string.schema.json).

**What it proves**: at any cell temperature from `tmin` up, the string voltage stays below the
limit (the voltage of silicon modules rises as they get colder). When it fails, the checker says how
many modules fit.

# Erlang certificates

An `erlang` certificate gives `traffic` (erlangs), `lines` (a whole number) and `target` (largest
share of blocked calls). Schema: [`schemas/erlang.schema.json`](../schemas/erlang.schema.json).

**What it proves**: with these lines, or any more, the share of blocked calls (Erlang B) stays below
the target. When it fails, the checker suggests a number of lines that is enough.

# Clash certificates

A `clash` certificate gives the lowest (`lo`) and highest (`hi`) corners of boxes, three coordinates
each, and the list `clashes` of pairs of box numbers (from 0). Schema:
[`schemas/clash.schema.json`](../schemas/clash.schema.json).

**What it proves**: the list is exactly right: two boxes not listed share no point, and two boxes
listed share one. Boxes are only the bounding boxes of the real elements.

# Fibre certificates

A `fibre` certificate gives `power` (dBm), `attenuation` (dB/km), `length` (km), `losses` (dB, splices and connectors), `sensitivity` (dBm) and `margin` (dB). Schema:
[`schemas/fibre.schema.json`](../schemas/fibre.schema.json).

**What it proves**: the received power is at least the sensitivity plus the margin, also for any shorter link. When it fails, the checker gives the longest link that works.

# Joist certificates

A `joists` certificate gives, for each simply supported joist, `load` (N/m), `span` (m), `modulus` (Pa), `inertia` (m⁴) and `ratio` (the limit is `span / ratio`). Schema:
[`schemas/joists.schema.json`](../schemas/joists.schema.json).

**What it proves**: each joist bends less than its limit, also under any smaller load. Only the bending is checked, not the strength.

# Reverberation certificates

A `reverberation` certificate gives `volume` (m³), one `coefficient` (0 to 1) and one `area` (m²) per surface, and `maxTime` (s). Schema:
[`schemas/reverberation.schema.json`](../schemas/reverberation.schema.json).

**What it proves**: the reverberation time by Sabine's formula is at most `maxTime`, also when any surface absorbs more. When it fails, the checker gives the absorption needed.

# Vessel certificates

A `vessel` certificate gives `pressure`, `radius` (mean), `thickness`, `ratio` (the thin-wall range: radius at least `ratio` thicknesses) and `allowable` (stress), in consistent units. Schema:
[`schemas/vessel.schema.json`](../schemas/vessel.schema.json).

**What it proves**: the hoop and axial stresses are at most the allowable one. A wall too thick for the thin-wall formulas is refused.

# Retaining wall certificates

A `retaining-wall` certificate gives, for one metre of wall, `k` (largest earth pressure coefficient), `soil` (kN/m³), `height` (m), `weight` (kN), `arm` (m, from the toe), `friction` and `factor` (at least 1). Schema:
[`schemas/retaining-wall.schema.json`](../schemas/retaining-wall.schema.json).

**What it proves**: with the factor, the wall neither slides nor tips over, for any pressure coefficient up to `k`. Bearing, water and earthquakes are not checked.

# Crack certificates

A `crack` certificate gives `shape` (factor `Y`), `stress` (MPa), `size` (crack depth, m) and `toughness` (`K_IC`, MPa √m). Schema:
[`schemas/crack.schema.json`](../schemas/crack.schema.json).

**What it proves**: `Y σ √(π a) ≤ K_IC`, also for any smaller stress or crack. When it fails, the checker gives the largest crack allowed at that stress.

# Bearing certificates

A `bearing` certificate gives `rating` (`C`), `exponent` (a whole number, 3 for balls), one `turns` (millions) and one `load` per part of the duty, and `maxDamage` (usually 1). Schema:
[`schemas/bearing.schema.json`](../schemas/bearing.schema.json).

**What it proves**: the share of the rated life used by the whole duty is at most `maxDamage`, also for any smaller loads. The rated life is statistical: some bearings fail earlier.

# Weight and balance certificates

A `weight-balance` certificate gives one `mass` (kg) and one `arm` (m from the datum) per item, the `forward` and `aft` limits (m) and `maxMass` (kg). Schema:
[`schemas/weight-balance.schema.json`](../schemas/weight-balance.schema.json).

**What it proves**: the total mass is at most `maxMass` and the centre of gravity lies between the limits.

# Hazard certificates

A `hazard` certificate gives one `conc` and one `rfd` (reference dose) per chemical, and the exposure: `intake`, `frequency`, `duration`, `bodyWeight`, `averaging`. Schema:
[`schemas/hazard.schema.json`](../schemas/hazard.schema.json).

**What it proves**: the sum of the hazard quotients is at most 1, also for any lower concentrations. It screens a site; it does not prove that the site is safe.

# Parcel area certificates

A `parcel-area` certificate gives the corners `x`, `y` (m, in order around the parcel) and the `area` claimed (m²). Schema:
[`schemas/parcel-area.schema.json`](../schemas/parcel-area.schema.json).

**What it proves**: the area is exactly half the shoelace sum, wherever the origin of the grid is.

# ALD certificates

An `ald` certificate gives `target` (nm), `growth` (nm per cycle) and `cycles`. Schema:
[`schemas/ald.schema.json`](../schemas/ald.schema.json).

**What it proves**: the film is at least the target, and the recipe uses at least the fewest cycles that work.

# Irrigation certificates

An `irrigation` certificate gives `kc`, `et0` (mm), `rain` (mm, effective), `efficiency` (0 to 1) and `applied` (mm). Schema:
[`schemas/irrigation.schema.json`](../schemas/irrigation.schema.json).

**What it proves**: the water reaching the crop plus the rain covers its need; the water applied is at least the gross need.

# Aeration certificates

An `aeration` certificate gives `kla` (1/h), `saturation` (mg/L), `uptake` (mg/(L h)) and `minimum` (mg/L). Schema:
[`schemas/aeration.schema.json`](../schemas/aeration.schema.json).

**What it proves**: the steady oxygen level is at least the minimum, also for any lower demand. When it fails, the checker gives the `kLa` needed.

# Remediation certificates

A `remediation` certificate gives `start` and `target` levels (same unit), `rate` (1/day) and `time` (days). Schema:
[`schemas/remediation.schema.json`](../schemas/remediation.schema.json).

**What it proves**: at that time, and at any later time, `start e^(-rate time) ≤ target`. The logarithm is bounded exactly, so no floating point is used.

# Following certificates

A `following` certificate gives `speed` (m/s), `reaction` (s), `leaderBraking` and `followerBraking` (m/s²) and `gap` (m). Schema:
[`schemas/following.schema.json`](../schemas/following.schema.json).

**What it proves**: if the car in front brakes at once, the car behind still stops before the place where the car in front stops. The car behind must brake at least as hard.

# Ramp certificates

A `ramp` certificate gives `rise` (m), `run` (m) and `maxSlope` (rise over run, from the rule that applies). Schema:
[`schemas/ramp.schema.json`](../schemas/ramp.schema.json).

**What it proves**: the ramp is at least as long as the shortest one allowed. When it fails, the checker gives that length.

# Capacity certificates

A `capacity` certificate gives one `capacity` and one `demand` per item, in the same unit for each item. Schema:
[`schemas/capacity.schema.json`](../schemas/capacity.schema.json).

**What it proves**: every utilization is at most 1 and every margin is not negative.

# Draught certificates

A `draught` certificate gives `draught` (m) measured in water of `density` (kg/m³), the `lowestDensity` on the route and `maxDraught` (m). Schema:
[`schemas/draught.schema.json`](../schemas/draught.schema.json).

**What it proves**: in any water at least as dense as `lowestDensity`, the draught is at most `maxDraught`. Wall-sided hull; not a load line survey.

# Loan certificates

A `loan` certificate gives `amount`, `rate` (per period), `periods` and `payment`. Schema:
[`schemas/loan.schema.json`](../schemas/loan.schema.json).

**What it proves**: after the last payment nothing is owed. When it fails, the checker gives the payment needed.

# Traverse certificates

A `traverse` certificate gives the measured `legs` (eastings or northings, m), their `lengths` (m) and the `corrected` values. Schema:
[`schemas/traverse.schema.json`](../schemas/traverse.schema.json).

**What it proves**: each corrected value is the Bowditch value, so the corrected legs sum to exactly zero. It does not find a blunder in the measurements.

# Runoff certificates

A `runoff` certificate gives one `coefficient` and one `area` per surface, and the `limit`. Schema:
[`schemas/runoff.schema.json`](../schemas/runoff.schema.json).

**What it proves**: the composite coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ` is at most the limit.

# Compost certificates

A `compost` certificate gives one `mass` (kg), `carbon` and `nitrogen` fraction per ingredient, and the range `low` to `high`. Schema:
[`schemas/compost.schema.json`](../schemas/compost.schema.json).

**What it proves**: the ratio `∑ mᵢ cᵢ / ∑ mᵢ nᵢ` lies between `low` and `high`.

# Conveyor certificates

A `conveyor` certificate gives the bulk `density` (kg/m³), the filled cross-section `area` (m²), the belt `speed` (m/s) and the `demand` (kg/s). Schema:
[`schemas/conveyor.schema.json`](../schemas/conveyor.schema.json).

**What it proves**: `ρ A v` is at least the demand, so the speed is at least `Q / (ρ A)`.

# Torsion box certificates

A `torsion-box` certificate gives the `torque` (N·m), the enclosed `area` (m²), the wall `thickness` (m) and the `allowable` shear stress (Pa). Schema:
[`schemas/torsion-box.schema.json`](../schemas/torsion-box.schema.json).

**What it proves**: the stress `T / (2 A t)` is at most the allowed one (Bredt). Buckling of the wall is not checked.

# PCR certificates

A `pcr` certificate gives the `initial` copies, the `efficiency` of a cycle (1 means doubling), the number of `cycles` and the `target`. Schema:
[`schemas/pcr.schema.json`](../schemas/pcr.schema.json).

**What it proves**: `N₀ (1 + e)ⁿ` is at least the target, also with more cycles or a higher efficiency.

# Bragg mirror certificates

A `bragg` certificate gives the design `wavelength` (nm), and one `index` and one `thickness` (nm) per layer. Schema:
[`schemas/bragg.schema.json`](../schemas/bragg.schema.json).

**What it proves**: each thickness is exactly `w / (4 n)`, so each optical thickness is `w / 4`.

# Sprayer certificates

A `sprayer` certificate gives the total nozzle `flow` (m³/s), the `speed` (m/s), the swath `width` (m) and the `maxRate` (m³ per m²; 1 L/ha is 10⁻⁷ m³/m²). Schema:
[`schemas/sprayer.schema.json`](../schemas/sprayer.schema.json).

**What it proves**: the rate `q / (v w)` is at most `maxRate`.

# Stall certificates

A `stall` certificate gives the `weight` (N), the air `density` (kg/m³), the wing `area` (m²), the largest `liftCoefficient` and the `speed` (m/s). Schema:
[`schemas/stall.schema.json`](../schemas/stall.schema.json).

**What it proves**: the lift `½ ρ V² S C_L` is at least the weight, so `V² ≥ 2 W / (ρ S C_L)`.

# Sterilization certificates

A `sterilization` certificate gives the `initial` number alive, the number of decimal `reductions` and the `target`. Schema:
[`schemas/sterilization.schema.json`](../schemas/sterilization.schema.json).

**What it proves**: `N₀ / 10ⁿ` is at most the target, also with more reductions.

# Deadweight certificates

A `deadweight` certificate gives the `displacement` at the load line, the `lightship`, the `consumables` and the `cargo` (all in t). Schema:
[`schemas/deadweight.schema.json`](../schemas/deadweight.schema.json).

**What it proves**: lightship, consumables and cargo weigh at most the displacement. Strength and stability are separate checks.

# Grade certificates

A `grade` certificate gives the `mass` (kg), `gravity` (m/s²), the `rolling` coefficient, the `grade` (rise over run) and the `force` at the wheels (N). Schema:
[`schemas/grade.schema.json`](../schemas/grade.schema.json).

**What it proves**: `m g (f + s)` is at most the force, so `s ≤ F / (m g) − f` (small grades).

# Biogas certificates

A `biogas` certificate gives the volatile `solids` fed (kg), the `methaneYield` (m³/kg), the `heatingValue` (MJ/m³) and the `energy` needed (MJ). Schema:
[`schemas/biogas.schema.json`](../schemas/biogas.schema.json).

**What it proves**: `VS B H` is at least the energy needed.

# Contour certificates

A `contour` certificate gives the heights `z1` and `z2` (m), the `fraction` of the way and the `height` claimed. Schema:
[`schemas/contour.schema.json`](../schemas/contour.schema.json).

**What it proves**: the height is exactly `z1 + (z2 − z1) t` with `0 ≤ t ≤ 1`, so it lies between `z1` and `z2`.

# Break-even certificates

A `break-even` certificate gives the `price` and `variableCost` per unit, the `fixedCost` and the planned `quantity`. Schema:
[`schemas/break-even.schema.json`](../schemas/break-even.schema.json).

**What it proves**: the quantity is at least `F / (p − v)`, so the profit is not negative.

# Scaffold certificates

A `scaffold` certificate gives the oxygen level at the open face, the `consumption` rate, the `diffusivity` and the `thickness`, in consistent units. Schema:
[`schemas/scaffold.schema.json`](../schemas/scaffold.schema.json).

**What it proves**: `L² ≤ 2 D C₀ / Q`, so the oxygen level is not negative at any depth (steady state, far face sealed).

# Thermal shock certificates

A `thermal-shock` certificate gives the Young `modulus` (Pa), the thermal `expansion` (1/K), the `poisson` ratio, the temperature `jump` (K) and the `strength` (Pa). Schema:
[`schemas/thermal-shock.schema.json`](../schemas/thermal-shock.schema.json).

**What it proves**: the stress `E α ΔT / (1 − ν)` is at most the strength.

# Motion profile certificates

A `motion-profile` certificate gives the `distance` (m), the cruise `speed` (m/s), the `acceleration` (m/s²) and the `time` allowed (s). Schema:
[`schemas/motion-profile.schema.json`](../schemas/motion-profile.schema.json).

**What it proves**: the move reaches the cruise speed (`v²/a ≤ d`) and ends by `d / v + v / a ≤ T`.

# Divider certificates

A `divider` certificate gives the `supply` (V), the ranges `r1Low`–`r1High` and `r2Low`–`r2High` of the two resistors (Ω) and the output window `low`–`high` (V). Schema:
[`schemas/divider.schema.json`](../schemas/divider.schema.json).

**What it proves**: for any resistances in their ranges the output `V R₂ / (R₁ + R₂)` lies in the window (worst case).

# Recycling certificates

A `recycling` certificate gives one `recycled` and one `generated` mass per stream, and the `target` rate. Schema:
[`schemas/recycling.schema.json`](../schemas/recycling.schema.json).

**What it proves**: the total recycled is at least the target times the total generated.

# Risk reserve certificates

A `risk-reserve` certificate gives one `probability` and one `cost` per risk, and the `reserve`. Schema:
[`schemas/risk-reserve.schema.json`](../schemas/risk-reserve.schema.json).

**What it proves**: the expected cost `∑ pᵢ cᵢ` is at most the reserve. This is a common basis, not a bound on what can happen.

# Landauer certificates

A `landauer` certificate gives the conductance quantum `G₀` (S), one `transmission` per channel and the `required` conductance (S). Schema:
[`schemas/landauer.schema.json`](../schemas/landauer.schema.json).

**What it proves**: `G₀ ∑ Tᵢ` is at least the requirement, and the requirement is at most `N G₀`.

# Linear system certificates

A `linear-system` certificate gives the matrix `K`, the right-hand side `f`, the answer `v` of the solver, and optionally a matrix `R` close to the inverse of `K` and a `limit` for each `|uᵢ|`. Without `R` the checker uses the inverse of the diagonal of `K`. Schema:
[`schemas/linear-system.schema.json`](../schemas/linear-system.schema.json).

**What it proves**: the exact solution of `K u = f` exists, every entry is within `ρ / (1 − q)` of `v` (computed exactly from the residual), and every `|uᵢ|` is within its limit.

# Plastic collapse certificates

A `plastic-collapse` certificate gives the equilibrium matrix `A` (degrees of freedom × members), the member `capacity`, the load pattern `p`, a static solution (`factor` and member forces `s`), a mechanism `v` and the `required` factor. Schema:
[`schemas/plastic-collapse.schema.json`](../schemas/plastic-collapse.schema.json).

**What it proves**: forces within capacity carry `required × p`, and no static factor exceeds the factor of the mechanism, so the collapse factor lies between `factor` and that of `v`. Rigid, perfectly plastic members; buckling is not checked.

# Optimal plan certificates

An `lp-optimal` certificate gives the constraints `A x ≥ b`, `x ≥ 0`, the costs `c`, the plan `x`, the prices `y` (dual solution) and the `gap`. Schema:
[`schemas/lp-optimal.schema.json`](../schemas/lp-optimal.schema.json).

**What it proves**: `x` meets the constraints, `y` are valid prices, and no plan is cheaper than `x` by more than `gap`.

# Load combination certificates

A `combinations` certificate gives, for each check point, the `effects` of each action alone, the `low` and `high` factor of each action, and the `capacity` of each point. Schema:
[`schemas/combinations.schema.json`](../schemas/combinations.schema.json).

**What it proves**: for every combination with each factor in its range, the effect at every point is at most its capacity in size. The worst combination is found exactly, not by trying cases.

# Robust check certificates

A `robust` certificate gives:

- a `formula`: a tree of inputs, numbers and the operations `add`, `sub`, `mul`, `div`, `neg`,
  `pow`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` and `asin` (angles in radians), the number `{"op": "pi"}`, and
  tables `{"op": "table", "args": [a], "points": [[x, y], ...]}` read by linear interpolation (the
  `x` must increase, and the range of `a` must lie within the table), and tables of two inputs
  `{"op": "table2", "args": [a, b], "rows": [{"at": y, "points": [[x, z], ...]}, ...]}`: each
  row sits at one value `y` of `b` and is read at `a`; between two rows the value is read on the
  straight line between them (the `y` must increase, and the ranges of `a` and `b` must lie within
  the table);
- the `inputs`, each with its range `lo` to `hi`;
- the limits `low`, `high` or both;
- optionally `split`: how many times the checker may cut the ranges in half (default 12).

In Python, build the formula with `inp(i)`, the usual operators, `sqrt`, `exp`, `log`, `sin`,
`cos`, `tan`, `atan`, `asin`, `acos`, `PI` and `table(f, points)`. Schema:
[`schemas/robust.schema.json`](../schemas/robust.schema.json).

**What it proves**: for every real value of the inputs in their ranges, the formula stays within
the limits. The checker works out a range for the formula with exact fractions. If that range is
too wide, it tries a second range: the value at the centre of the box, plus each input's slope
range times how far that input can move from the centre (the mean-value form). It keeps the
overlap of the two. If that is still too wide, it cuts an input range in half (the one whose cut
narrows the result most) and checks each piece, up to 4096 pieces.

# Potential network certificates

A `potential-network` certificate gives the number of `free` nodes, the potentials of the `fixed` nodes, the `branches` (nodes `a`, `b`, conductance `g`, optional flow `limit`), the `sources` at the free nodes and the solver potentials `v`; optionally `R` and a `nodeLimit` for each free node. The checker builds the network matrix itself. Schema:
[`schemas/potential-network.schema.json`](../schemas/potential-network.schema.json).

**What it proves**: the exact potentials exist, each is within a computed error bound of `v` and below its limit, and every branch flow is within its limit, error included.

# Buckling certificates

A `buckling` certificate gives the stiffness `K`, the geometric stiffness `KG` of the reference load, the `factor` claimed stable, and optionally a `trial` buckling shape and a `required` factor. An optional second-order check gives a load factor `level`, an extra `load` (a side load, or the forces that stand for an initial crookedness), the `displacement` of the solver and a `limit`. Schema:
[`schemas/buckling.schema.json`](../schemas/buckling.schema.json).

**What it proves**: `K − μ KG` is positive definite for every `μ` from 0 to `factor` (the energy criterion), by an exact `LDLᵀ` factorisation the checker computes itself. With a trial shape, the structure is also shown not stable at its Rayleigh quotient, so the critical factor is bracketed. With the second-order check: `(K − level KG) displacement = load` exactly and every displacement is at most `limit` in size; since the structure is stable at `level`, this displacement is the only solution. Not covered: yielding, cracking, large rotations, loads that turn with the structure.

# Trajectory certificates

A `trajectory` certificate gives the path a solver computed for a system of differential equations `x' = F(t, x, p)`: the `equations` (one formula per name in `state`), the `parameters` and their ranges, the `times` and the solver's `states` at those times, optional `midStates` (the state at the middle of each step), the `startError` (how far the true start may be from the first state, as the largest difference of one value) and a `radius`. In each equation, inputs `0` to `n − 1` are the state values, input `n` is the time and the inputs after it are the parameters. `low` and `high` (optional; one entry per state value, `null` for none) are limits. Schema:
[`schemas/trajectory.schema.json`](../schemas/trajectory.schema.json).

**What it proves**: for every value of the parameters in their ranges and every true start within `startError`, the true solution stays near the path at every time, and within the limits. On each step the checker works out three numbers with exact fractions. The *defect*: how far the line is from solving the equations. The *rate*: how fast an error can grow within `radius` of the line. For each equation, it adds the highest slope in its own state value (below 0 when the value pulls itself back) and the sizes of the slopes in the other values. From these, the Grönwall bound gives the distance at the end of the step, which becomes the start distance of the next step. The distances must stay below `radius`. When the rate is below 0 (cooling, draining, mixing) the distance shrinks over time. For systems that swing (springs, control loops with overshoot), the rate is above 0 in this measure, even when the swing dies out. For them, give `coordinates`: two square matrices `P` and `Q` (rows first) with `x = P w` and `w = Q x`, chosen so that the swing becomes a turning in the new coordinates `w` (for a damped spring, the real and imaginary parts of its eigenvector). The checker proves `P Q = I` with exact fractions, rewrites the equations in `w`, and measures errors there as one length (Pythagoras). A damped turning shrinks in that length, so long runs pass. The errors are turned back into errors of each state value (through `P`) before the limits are checked.

**Lines or parabolas.** Without `midStates`, the checker joins the states by straight lines. A line cannot follow a curve, so its miss shrinks only as fast as the step: half the step, half the miss. With `midStates`, it joins the start, middle and end of each step by a parabola. A parabola follows a curve much better: half the step, a quarter of the miss. So far fewer steps are needed (the damped spring example needs 100 steps instead of 1,000). To bound the miss, the checker writes it as a formula of the time alone, takes its range at the middle of the step and adds its slope in time times half the step.

# Root certificates

A `root` certificate gives a `formula` and `inputs` as for `robust`, and the number of the `unknown` input. The range of the unknown is where the solution lies. With `"unique": true` the checker also proves that the root is the only one in that range. Schema:
[`schemas/root.schema.json`](../schemas/root.schema.json).

**What it proves**: the formula has opposite signs at the two ends of the unknown range, for every value of the other inputs, and it is continuous in between, so it is 0 somewhere in the range (the intermediate value theorem). With `"unique": true`: the checker works out the slope of the formula in the unknown and a range for it on the whole box, first as a derivative and, if that fails (for example with a table), as the rise over run between any two points; if that range stays above 0 or below 0, the formula only grows or only falls, so the root is the only one in the range. If the range is too wide, the checker cuts the box in half again and again (up to `split` times, default 12, so at most 4096 pieces) and checks the sign on every piece; each piece must show the same sign. A root outside the range is not ruled out.

# Bill certificates

A certificate of kind `bill` gives `quantity` and `price` (largest values, one per item) and
`budget`. Schema: [`schemas/bill.schema.json`](../schemas/bill.schema.json); definitions:
`Englib/Building/Quantities.lean`, `Englib/Cert/Building/Quantities.lean`.

**What it proves**: a bill of quantities stays within a budget, for any quantities and prices up to the largest ones.

# Water certificates

A certificate of kind `water` gives `phase` (`"liquid"` or `"steam"`), `pressure` (MPa),
`temperature` (K), `enthalpy` (kJ/kg), `volume` (m³/kg) and a relative `tolerance`.
Schema: [`schemas/water.schema.json`](../schemas/water.schema.json); definitions:
`Englib/Core/Water.lean`, `Englib/Cert/Core/Water.lean`.

**What it proves**: the point is in region 1 (liquid) or region 2 (steam) of IAPWS-IF97, and the
two values agree with the formulas of the release within the tolerance. Points of regions 3 and 5,
or too close to boiling, are refused.

# Boiler and turbine certificates

A `boiler` certificate gives `feedPressure`, `feedTemperature`, `steamPressure`,
`steamTemperature` (MPa, K), `flow` (kg/s), `heat` (kW) and a relative `tolerance`. A `turbine`
certificate gives `inPressure`, `inTemperature`, `outPressure`, `outTemperature`, `flow`, `power`
and `tolerance`. Schemas: [`schemas/boiler.schema.json`](../schemas/boiler.schema.json),
[`schemas/turbine.schema.json`](../schemas/turbine.schema.json); definitions:
`Englib/Core/SteamBalance.lean`, `Englib/Cert/Core/SteamBalance.lean`.

**What it proves**: the water states are in range (liquid feed water in region 1, steam in region 2
of IAPWS-IF97), and flow times enthalpy difference is within the tolerance of the heat or power.
A `turbine` must also pass the **second law**: the entropy of the steam may not fall (Englib
bounds it exactly; see `Core.SteamEntropy`). Wet steam is handled by `wet-turbine`. Heat losses
are not modelled.

# Wet steam certificates

A `wet-steam` certificate gives `temperature` (K), `dryness` (share of steam by mass, 0 to 1),
`enthalpy` (kJ/kg) and an absolute `tolerance` (kJ/kg). A `wet-turbine` certificate gives
`inPressure`, `inTemperature`, `outTemperature`, `outDryness`, `flow`, `power` and a relative
`tolerance`. Schemas: [`schemas/wet-steam.schema.json`](../schemas/wet-steam.schema.json),
[`schemas/wet-turbine.schema.json`](../schemas/wet-turbine.schema.json); definitions:
`Englib/Core/WetSteam.lean`, `Englib/Core/SteamBalance.lean`, and their `Cert` files.

**What it proves**: the enthalpy (or the power) agrees with IAPWS-IF97 within the tolerance. The
saturation pressure is not a rational number; it is bounded between two rationals, and a proved
Lipschitz bound turns that into exact bounds of the enthalpy (about 10⁻¹² kJ/kg wide). Covered from
273.15 K to 623.15 K. A `wet-turbine` must also pass the second law: the entropy of the steam
may not fall.

# Steam generator certificates

A `steam-generator` certificate gives `flow` (heat capacity flow), `conductance`, `hot`,
`saturation` and `needed` (heat), in consistent units, with `tests` (a list of lists of named
parameters) and `conditions` (other parameters of the use). Schema:
[`schemas/steam-generator.schema.json`](../schemas/steam-generator.schema.json); definitions:
`Englib/Resources/Nuclear/SteamGenerator.lean`,
`Englib/Cert/Resources/Nuclear/SteamGenerator.lean`.

**Range.** `flow`, `conductance`, `hot` and `saturation` are compared with the tests using the
values of the calculation; `conditions` may add parameters but not replace these. Every
test must therefore record them. Outside the tests: refused.

**What it proves** (`VerifiedSteamGenerator.le_heat`): the heat of the model is at least
`needed`. That the model is right in the tested range is evidence.

# Containment certificates

A `containment` certificate gives, in SI units, `volume`, `airPressure` and `design`
(absolute), `airTemperature` and `temperature` (K), `steamConstant`, `steam` (kg), with `tests`
and `conditions` as above. Schema:
[`schemas/containment.schema.json`](../schemas/containment.schema.json); definitions:
`Englib/Resources/Nuclear/Containment.lean`,
`Englib/Cert/Resources/Nuclear/Containment.lean`.

**Range.** `volume` and `steam` are always compared with the tests; the temperature only if the
tests record it, as a condition.

**What it proves** (`VerifiedContainment.real_le_design`): the real pressure is within the
design one, if evidence shows that in range the model does not underestimate it.

# Pressure equipment certificates

`nuclear-steel`: `country`, `law`, `elongation` (fraction), `impact` (J), `strength` (MPa).
`main-circuit`: `country`, `law`, `design`, `allowed`, `reached2`, `reached3`,
`reached3Degraded` and `test` (pressures above atmosphere, same unit), `years`, `flaws`
(load factors). Schemas: [`schemas/nuclear-steel.schema.json`](../schemas/nuclear-steel.schema.json),
[`schemas/main-circuit.schema.json`](../schemas/main-circuit.schema.json); definitions:
`Englib/Resources/Nuclear/PressureEquipment.lean`,
`Englib/Cert/Resources/Nuclear/PressureEquipment.lean`.

Transcribed so far: `FR`, `arrete-2015-12-30-n1-ferritic-v1` and `arrete-1999-11-10-v1`. The scope
of these rules, the measurements, inspections and other duties remain evidence.

# Worker dose certificates

A `worker-dose` certificate gives the monthly doses of a worker and claims
that they respect a regulation. The country is a parameter; only France is
transcribed so far (Code du travail, R. 4451-6 to R. 4451-8). Schema:
[`schemas/worker-dose.schema.json`](../schemas/worker-dose.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/DoseLimits.lean`,
`Englib/Cert/Resources/Nuclear/WorkerDose.lean`.

| Field | Type | Meaning |
|---|---|---|
| `country` | ISO 3166-1 two-letter code, e.g. `"FR"` | country of the regulation |
| `law` | `"code-travail-dose-v1"` | named, versioned regulation of that country |
| `reading` | `"calendar-months"` or `"any-day"` | when a period of consecutive months may start |
| `group` | `"adult"` or `"young"` | eighteen or more; sixteen or seventeen |
| `wholeBody`, `skin`, `extremities`, `lens` | rationals, same length | mSv per month, oldest first; `skin` is the most exposed 1 cm² |
| `unborn` | rational | optional: mSv from the declaration of pregnancy to birth |

**What it proves** (`VerifiedWorkerDose.compliesGiven`): every worker whose
real doses are bounded by these totals complies with the transcribed articles.
With `unborn`, one duty remains to be shown by evidence: keeping that dose as
low as reasonably possible.

**Limits.** The French text does not say on which day the twelve months may start. With
`any-day`, thirteen months are checked against the limit: a refusal does not
prove a breach. Doses before the first month are not counted. Emergencies,
radon, zones, classification and the public are not covered. Not reviewed by a
lawyer or a radiation protection expert.

**Error messages**: shape errors, `negative dose`, unknown `country`, `law`, `reading` or
`group`, `R. 4451-6: wholeBody exceeds 20 mSv over …`, `R. 4451-7: unborn must
be below 1 mSv`.

# Cash-flow certificates

A `cash-flow` certificate states rational cash flows (end of periods
`0, 1, …`), and optionally a discount rate and an IRR bracket. Schema:
[`schemas/cash-flow.schema.json`](../schemas/cash-flow.schema.json);
authoritative definitions: `Englib/Finance/DiscountedCashFlow.lean`,
`Englib/Cert/Finance/CashFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `cashflows` | rationals | `c 0` (today), `c 1`, … |
| `discountRate` | rational `r > −1` | optional; the checker reports `NPV(r)` exactly |
| `irrBracket` | `[lo, hi]` | optional; checked: `−1 < lo < hi`, `NPV(lo) > 0 > NPV(hi)` |

**What it proves**: an IRR lies in `(lo, hi)` (`VerifiedCashFlow.irr_exists`,
intermediate value theorem over `ℝ`). If the cash flows are conventional (an
outlay, then non-negative cash flows, reported by the checker), the IRR is
unique (`irr_unique`) and every discount rate in `(−1, lo]` gives a positive
NPV (`npv_pos_of_le_lo`). With several sign changes, only existence is
claimed.

**Limits.** End-of-period cash flows, a constant rate, no taxes, inflation or
uncertainty.

**Error messages**: `discountRate must be > -1`, `irrBracket: need -1 < lo < hi`,
`irrBracket: NPV(lo) = … is not > 0`, `irrBracket: NPV(hi) = … is not < 0`.

## Versioning

Breaking changes to the formats will bump the minor version (pre-1.0) and add
a `"format"` field; current certificates have none. Equilibrium certificates
written for v0.1 (no `kind` field) remain valid.
