# Advanced checks

Basic checks test one formula with fixed numbers. The checks below are closer to real practice:

- **`robust`**: a formula holds for *every* value of its inputs within their ranges (a strength
  between its low and high value, a dimension within its tolerance).
- **`combinations`**: a structure holds under *every* combination of its loads, not just the
  ones someone tried.
- **`linear-system`** and **`potential-network`**: the answer of a real solver, computed with
  rounding errors, is within a proved distance of the exact answer, and within its limits.
- **`buckling`**: a structure is stable up to a load factor, and not stable above another one.
- **`plastic-collapse`**: the load a ductile frame can carry is bracketed from both sides.
- **`lp-optimal`**: a plan (a mix, a schedule, a dispatch) is the cheapest, within a gap.

Each check comes with a proof in Lean, so the checker never trusts the program that made the
numbers. Each check still needs evidence that the model fits the real system (listed in its
result). A check never shows that a real structure or device is safe.

## By field

Every example builds a certificate that passes and one that fails. All data are invented.

| Field | Question | Check | Example |
|---|---|---|---|
| Aerospace | Is the approach speed above the stall speed for every weight and air density? | `robust` | [`robust_stall.py`](../examples/python/robust_stall.py) |
| Automotive | Does a car stop in time for every speed, reaction and grip in their ranges? | `robust` | [`robust_braking.py`](../examples/python/robust_braking.py) |
| Biomedical | Does a drug infusion stay in the safe window for every patient clearance? | `robust` | [`robust_infusion.py`](../examples/python/robust_infusion.py) |
| Building | Does a wall meet a U-value limit for every conductivity in its range? | `robust` | [`robust_uvalue.py`](../examples/python/robust_uvalue.py) |
| Building | Does a wall with a thermal bridge stay above the dew point inside? | `potential-network` | [`network_wall.py`](../examples/python/network_wall.py) |
| Chemical | Is a reaction fast enough for every temperature and activation energy? | `robust` | [`robust_arrhenius.py`](../examples/python/robust_arrhenius.py) |
| Chemical | Does a stirred tank reactor reach its conversion for every rate and residence time? | `robust` | [`robust_reactor.py`](../examples/python/robust_reactor.py) |
| Civil | Does a two-span beam hold under every combination? | `combinations` | [`combinations.py`](../examples/python/combinations.py) |
| Civil | Is a two-link column stable under its load? | `buckling` | [`buckling.py`](../examples/python/buckling.py) |
| Civil | Is a three-link mast stable under its top load? | `buckling` | [`buckling_tower.py`](../examples/python/buckling_tower.py) |
| Civil | Does a three-bar hanger carry 1.5 times its load? | `plastic-collapse` | [`plastic_collapse.py`](../examples/python/plastic_collapse.py) |
| Civil | Does the water pressure under a dam stay below its limit? | `potential-network` | [`network_seepage.py`](../examples/python/network_seepage.py) |
| Communications | Does a radio link receive enough power for every distance and gain? | `robust` | [`robust_link.py`](../examples/python/robust_link.py) |
| Control | Does a control loop keep its steady error small for every plant gain? | `robust` | [`robust_servo.py`](../examples/python/robust_servo.py) |
| Electrical | Does a battery deliver no more power than a load can take, for every resistance? | `robust` | [`robust_split.py`](../examples/python/robust_split.py) |
| Electrical | Does a resistor ladder stay within its current ratings? | `potential-network` | [`potential_network.py`](../examples/python/potential_network.py) |
| Electronics | Does a voltage divider stay in the input range for every resistor tolerance? | `robust` | [`robust_divider.py`](../examples/python/robust_divider.py) |
| Environmental | Is the noise of a machine low enough at the fence for every source level and distance? | `robust` | [`robust_noise.py`](../examples/python/robust_noise.py) |
| Environmental | Does a river stay below its limit downstream of a discharge for every flow? | `robust` | [`robust_discharge.py`](../examples/python/robust_discharge.py) |
| Environmental biotechnology | Does an activated sludge plant keep its food-to-biomass ratio in range? | `robust` | [`robust_sludge.py`](../examples/python/robust_sludge.py) |
| Finance | Is a project worth it for every rate and cash flow in their ranges? | `robust` | [`robust_npv.py`](../examples/python/robust_npv.py) |
| Nuclear | Has a radioactive source decayed enough for every half-life in its range? | `robust` | [`robust_decay.py`](../examples/python/robust_decay.py) |
| Fluids and heat | Does an orifice pass enough water for every pressure and discharge coefficient? | `robust` | [`robust_orifice.py`](../examples/python/robust_orifice.py) |
| Fluids and heat | Does the pressure drop of a pipe stay below the pump head for every flow? | `robust` | [`robust_pipe.py`](../examples/python/robust_pipe.py) |
| Geomatics | Is a surveyed parcel area within its tolerance for every measuring error? | `robust` | [`robust_parcel.py`](../examples/python/robust_parcel.py) |
| Industrial biotechnology | Does a fermenter supply enough oxygen for every transfer rate? | `robust` | [`robust_fermenter.py`](../examples/python/robust_fermenter.py) |
| Manufacturing | Does an assembly keep its gap for every part within tolerance? | `robust` | [`robust_stackup.py`](../examples/python/robust_stackup.py) |
| Maritime | Does a ship keep its stability margin for every loading? | `robust` | [`robust_ship.py`](../examples/python/robust_ship.py) |
| Materials | Is a cracked plate safe for every value of its uncertain inputs? | `robust` | [`robust.py`](../examples/python/robust.py) |
| Mechanical | Is a shaft strong enough in torsion for every torque and diameter? | `robust` | [`robust_shaft.py`](../examples/python/robust_shaft.py) |
| Mechanical | Does a machine on springs stay clear of its running speed for every stiffness and mass? | `robust` | [`robust_frequency.py`](../examples/python/robust_frequency.py) |
| Mechanical | Does a shaft stay below yield for every bending and torsion stress? | `robust` | [`robust_vonmises.py`](../examples/python/robust_vonmises.py) |
| Mechanical | Is a floating-point answer close enough to the exact one? | `linear-system` | [`linear_system.py`](../examples/python/linear_system.py) |
| Nanotechnology | Does a film reach its thickness for every growth per cycle in its range? | `robust` | [`robust_ald.py`](../examples/python/robust_ald.py) |
| Other engineering | Does a silo wall carry the grain pressure for every friction and density? | `robust` | [`robust_silo.py`](../examples/python/robust_silo.py) |
| Other engineering | Does a sprayer stay within the label rate for every flow and speed? | `robust` | [`robust_sprayer.py`](../examples/python/robust_sprayer.py) |
| Engineering practice | Does a project finish within budget for every cost performance in range? | `robust` | [`robust_budget.py`](../examples/python/robust_budget.py) |
| Engineering practice | Is a feed mix the cheapest? | `lp-optimal` | [`lp_optimal.py`](../examples/python/lp_optimal.py) |
| Resources | Does a mine deliver its contract for every grade and recovery? | `robust` | [`robust_ore.py`](../examples/python/robust_ore.py) |

Run one with `python3 examples/python/NAME.py`.

## Limits

- `robust` can give a range wider than the true one when an input appears more than once in the
  formula. The checker then cuts the input ranges in half, again and again, up to 4096 pieces
  (`split` sets this), and checks each piece. This is safe, but it can be slow for many inputs.
- `robust` handles `+ − × ÷`, whole powers, square roots, `exp` and `log`. Trigonometry and
  tables are not supported yet.
- `buckling` uses the energy criterion for loads that keep their direction. It says nothing
  about imperfections, plasticity or what happens after buckling.
- `plastic-collapse` assumes ductile members and ignores buckling.
