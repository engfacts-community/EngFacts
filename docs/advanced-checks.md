# Advanced checks

Basic checks test one formula with fixed numbers. The checks below are closer to real practice:

- **`robust`**: a formula holds for *every* value of its inputs within their ranges (a strength
  between its low and high value, a dimension within its tolerance).
- **`combinations`**: a structure holds under *every* combination of its loads, not just the
  ones someone tried.
- **`linear-system`** and **`potential-network`**: the answer of a real solver, computed with
  rounding errors, is within a proved distance of the exact answer, and within its limits.
- **`buckling`**: a structure is stable up to a load factor, and not stable above another one.
  Optionally, its sway under a side load or an initial crookedness is checked at a load level
  (second-order analysis).
- **`plastic-collapse`**: the load a ductile frame can carry is bracketed from both sides.
- **`lp-optimal`**: a plan (a mix, a schedule, a dispatch) is the cheapest, within a gap.
- **`root`**: an equation with no formula for its answer (a friction factor, a rate of return)
  has a solution in a given range, for every value of the other inputs, and optionally only one.

Each check comes with a proof in Lean, so the checker never trusts the program that made the
numbers. Each check still needs evidence that the model fits the real system (listed in its
result). A check never shows that a real structure or device is safe.

## By field

Every example builds a certificate that passes and one that fails. All data are invented.

| Field | Question | Check | Example |
|---|---|---|---|
| Aerospace | Is the approach speed above the stall speed for every weight and air density? | `robust` | [`robust_stall.py`](../examples/python/robust_stall.py) |
| Aerospace | Can an aircraft fly the route for every fuel burn and lift-to-drag ratio? | `robust` | [`robust_breguet.py`](../examples/python/robust_breguet.py) |
| Aerospace | Does a fuselage frame hold under every mix of pressure, manoeuvre and gust? | `combinations` | [`combinations_frame.py`](../examples/python/combinations_frame.py) |
| Aerospace | Where is a satellite on its orbit (Kepler equation)? | `root` | [`root_kepler.py`](../examples/python/root_kepler.py) |
| Aerospace | Does a banked turn stay within the load factor limit? | `robust` | [`robust_bank_turn.py`](../examples/python/robust_bank_turn.py) |
| Automotive | Does a car stop in time for every speed, reaction and grip in their ranges? | `robust` | [`robust_braking.py`](../examples/python/robust_braking.py) |
| Automotive | Is a car safe from rolling over for every load height? | `robust` | [`robust_rollover.py`](../examples/python/robust_rollover.py) |
| Automotive | Does an electric car reach 300 km for every battery and consumption? | `robust` | [`robust_ev_range.py`](../examples/python/robust_ev_range.py) |
| Automotive | Does a piston stay inside its cylinder for every crank angle? | `robust` | [`robust_slider_crank.py`](../examples/python/robust_slider_crank.py) |
| Biomedical | Does a drug infusion stay in the safe window for every patient clearance? | `robust` | [`robust_infusion.py`](../examples/python/robust_infusion.py) |
| Biomedical | Does a dialysis session reach its dose for every clearance and body water? | `robust` | [`robust_dialysis.py`](../examples/python/robust_dialysis.py) |
| Biomedical | Does a defibrillator deliver an energy within its window? | `robust` | [`robust_defibrillator.py`](../examples/python/robust_defibrillator.py) |
| Building | At what temperature does a sunlit roof settle, for every wind? | `root` | [`root_roof.py`](../examples/python/root_roof.py) |
| Building | Does a wall meet a U-value limit for every conductivity in its range? | `robust` | [`robust_uvalue.py`](../examples/python/robust_uvalue.py) |
| Building | Does a wall with a thermal bridge stay above the dew point inside? | `potential-network` | [`network_wall.py`](../examples/python/network_wall.py) |
| Building | Does a classroom stay below 1000 ppm of CO₂ for every air flow? | `robust` | [`robust_co2.py`](../examples/python/robust_co2.py) |
| Building | Does a heat pump heat a house on a cold day (power from a chart with two inputs)? | `robust` | [`robust_heat_pump.py`](../examples/python/robust_heat_pump.py) |
| Building | Is the pitch of a roof within its range for every rise and run? | `robust` | [`robust_roof_pitch.py`](../examples/python/robust_roof_pitch.py) |
| Building | Do two rooms stay above 15 °C for a night after the heating stops? | `trajectory` | [`trajectory_house.py`](../examples/python/trajectory_house.py) |
| Chemical | Is a reaction fast enough for every temperature and activation energy? | `robust` | [`robust_arrhenius.py`](../examples/python/robust_arrhenius.py) |
| Chemical | Does a stirred tank reactor reach its conversion for every rate and residence time? | `robust` | [`robust_reactor.py`](../examples/python/robust_reactor.py) |
| Chemical | Does a heat exchanger meet its duty for every temperature difference? | `robust` | [`robust_lmtd.py`](../examples/python/robust_lmtd.py) |
| Civil | Does a two-span beam hold under every combination? | `combinations` | [`combinations.py`](../examples/python/combinations.py) |
| Civil | Is a two-link column stable under its load? | `buckling` | [`buckling.py`](../examples/python/buckling.py) |
| Civil | Is a three-link mast stable under its top load? | `buckling` | [`buckling_tower.py`](../examples/python/buckling_tower.py) |
| Civil | Does a three-bar hanger carry 1.5 times its load? | `plastic-collapse` | [`plastic_collapse.py`](../examples/python/plastic_collapse.py) |
| Civil | Does the water pressure under a dam stay below its limit? | `potential-network` | [`network_seepage.py`](../examples/python/network_seepage.py) |
| Civil | How far does a slightly crooked column sway under its load? | `buckling` | [`buckling_sway.py`](../examples/python/buckling_sway.py) |
| Civil | Does a crooked mast stay within its sway limit under a top load? | `buckling` | [`buckling_mast_sway.py`](../examples/python/buckling_mast_sway.py) |
| Civil | At what angle must a water jet leave the nozzle to reach a window? | `root` | [`root_jet_angle.py`](../examples/python/root_jet_angle.py) |
| Communications | Does a radio link receive enough power for every distance and gain? | `robust` | [`robust_link.py`](../examples/python/robust_link.py) |
| Communications | Can a channel carry the data rate for every noise level? | `robust` | [`robust_shannon.py`](../examples/python/robust_shannon.py) |
| Communications | Does enough light reach the end of a fibre for every loss? | `robust` | [`robust_fibre.py`](../examples/python/robust_fibre.py) |
| Communications | How much does light bend when it passes from water into glass? | `robust` | [`robust_refraction.py`](../examples/python/robust_refraction.py) |
| Control | Does a control loop keep its steady error small for every plant gain? | `robust` | [`robust_servo.py`](../examples/python/robust_servo.py) |
| Control | Does a control loop overshoot less than 10 % for every damping? | `robust` | [`robust_overshoot.py`](../examples/python/robust_overshoot.py) |
| Control | Does a control loop settle within 2 s for every damping and speed? | `robust` | [`robust_settling.py`](../examples/python/robust_settling.py) |
| Electrical | Does a battery deliver no more power than a load can take, for every resistance? | `robust` | [`robust_split.py`](../examples/python/robust_split.py) |
| Electrical | Does a resistor ladder stay within its current ratings? | `potential-network` | [`potential_network.py`](../examples/python/potential_network.py) |
| Electrical | Is the voltage drop of a cable below 3 % for every current? | `robust` | [`robust_cable_drop.py`](../examples/python/robust_cable_drop.py) |
| Electrical | Does a single-phase load draw a real power within its range? | `robust` | [`robust_power_factor.py`](../examples/python/robust_power_factor.py) |
| Electronics | Does a voltage divider stay in the input range for every resistor tolerance? | `robust` | [`robust_divider.py`](../examples/python/robust_divider.py) |
| Electronics | Is a filter cut-off frequency within its band for every part tolerance? | `robust` | [`robust_rc_filter.py`](../examples/python/robust_rc_filter.py) |
| Electronics | Does an LED get the right current for every supply and diode voltage? | `robust` | [`robust_led.py`](../examples/python/robust_led.py) |
| Engineering practice | Does a project finish within budget for every cost performance in range? | `robust` | [`robust_budget.py`](../examples/python/robust_budget.py) |
| Engineering practice | Is a feed mix the cheapest? | `lp-optimal` | [`lp_optimal.py`](../examples/python/lp_optimal.py) |
| Engineering practice | Does a task finish before its deadline for every estimate in range? | `robust` | [`robust_pert.py`](../examples/python/robust_pert.py) |
| Environmental | Is the noise of a machine low enough at the fence for every source level and distance? | `robust` | [`robust_noise.py`](../examples/python/robust_noise.py) |
| Environmental | Does a river stay below its limit downstream of a discharge for every flow? | `robust` | [`robust_discharge.py`](../examples/python/robust_discharge.py) |
| Environmental | Is the ground-level pollution below its limit for every weather? | `robust` | [`robust_plume.py`](../examples/python/robust_plume.py) |
| Environmental biotechnology | Does an activated sludge plant keep its food-to-biomass ratio in range? | `robust` | [`robust_sludge.py`](../examples/python/robust_sludge.py) |
| Environmental biotechnology | Does a digester keep the sludge long enough for every inflow? | `robust` | [`robust_digester.py`](../examples/python/robust_digester.py) |
| Environmental biotechnology | Do bacteria grow faster than they are washed out, for every food level? | `robust` | [`robust_monod.py`](../examples/python/robust_monod.py) |
| Finance | Is the rate of return of a project right? | `root` | [`root_irr.py`](../examples/python/root_irr.py) |
| Finance | Is a project worth it for every rate and cash flow in their ranges? | `robust` | [`robust_npv.py`](../examples/python/robust_npv.py) |
| Finance | Is a mortgage payment affordable for every interest rate? | `robust` | [`robust_mortgage.py`](../examples/python/robust_mortgage.py) |
| Finance | Does an investment beat inflation by 1 % for every rate? | `robust` | [`robust_real_return.py`](../examples/python/robust_real_return.py) |
| Fluids and heat | Is the friction factor of a pipe right (Colebrook equation)? | `root` | [`root.py`](../examples/python/root.py) |
| Fluids and heat | Does an orifice pass enough water for every pressure and discharge coefficient? | `robust` | [`robust_orifice.py`](../examples/python/robust_orifice.py) |
| Fluids and heat | Does the pressure drop of a pipe stay below the pump head for every flow? | `robust` | [`robust_pipe.py`](../examples/python/robust_pipe.py) |
| Fluids and heat | Does an insulated pipe lose less than 500 W for every conductivity? | `robust` | [`robust_insulation.py`](../examples/python/robust_insulation.py) |
| Fluids and heat | Where does a pump work on its pipe system (pump curve from a table)? | `root` | [`root_pump_curve.py`](../examples/python/root_pump_curve.py) |
| Fluids and heat | Where does a fan settle on its duct, for any speed (a chart with one curve per speed)? | `root` | [`root_fan_chart.py`](../examples/python/root_fan_chart.py) |
| Fluids and heat | Does a draining tank keep enough water for one minute? | `trajectory` | [`trajectory_tank.py`](../examples/python/trajectory_tank.py) |
| Geomatics | Is a surveyed parcel area within its tolerance for every measuring error? | `robust` | [`robust_parcel.py`](../examples/python/robust_parcel.py) |
| Geomatics | Is a horizontal distance within tolerance for every measuring error? | `robust` | [`robust_slope_distance.py`](../examples/python/robust_slope_distance.py) |
| Geomatics | Is a triangular parcel area within tolerance for every side error? | `robust` | [`robust_heron.py`](../examples/python/robust_heron.py) |
| Geomatics | Is a building height measured by angle within its tolerance? | `robust` | [`robust_survey_height.py`](../examples/python/robust_survey_height.py) |
| Geomatics | Is an angle found from three measured sides within its tolerance? | `robust` | [`robust_triangle_angle.py`](../examples/python/robust_triangle_angle.py) |
| Industrial biotechnology | Does a fermenter supply enough oxygen for every transfer rate? | `robust` | [`robust_fermenter.py`](../examples/python/robust_fermenter.py) |
| Industrial biotechnology | Does a sterilisation reach 12 log reductions for every temperature? | `robust` | [`robust_sterilize.py`](../examples/python/robust_sterilize.py) |
| Industrial biotechnology | At what food level do bacteria grow fast enough (Monod curve), for every growth constant? | `root` | [`root_monod.py`](../examples/python/root_monod.py) |
| Industrial biotechnology | Does a batch make enough product for every yield? | `robust` | [`robust_yield.py`](../examples/python/robust_yield.py) |
| Manufacturing | Does an assembly keep its gap for every part within tolerance? | `robust` | [`robust_stackup.py`](../examples/python/robust_stackup.py) |
| Manufacturing | Does a lathe have enough power for every cutting condition? | `robust` | [`robust_cutting.py`](../examples/python/robust_cutting.py) |
| Manufacturing | Is a process capable for every mean and spread in range? | `robust` | [`robust_capability.py`](../examples/python/robust_capability.py) |
| Maritime | Does a ship keep its stability margin for every loading? | `robust` | [`robust_ship.py`](../examples/python/robust_ship.py) |
| Maritime | Is the engine strong enough for every hull resistance and speed? | `robust` | [`robust_propulsion.py`](../examples/python/robust_propulsion.py) |
| Maritime | Do mooring lines hold a ship for every wind? | `robust` | [`robust_mooring.py`](../examples/python/robust_mooring.py) |
| Maritime | Does a ship keep enough righting arm for every heel? | `robust` | [`robust_righting_arm.py`](../examples/python/robust_righting_arm.py) |
| Materials | Is a cracked plate safe for every value of its uncertain inputs? | `robust` | [`robust.py`](../examples/python/robust.py) |
| Materials | Does a restrained bar stay below yield for every temperature rise? | `robust` | [`robust_thermal_stress.py`](../examples/python/robust_thermal_stress.py) |
| Materials | Is a fine-grained steel strong enough for every grain size? | `robust` | [`robust_hall_petch.py`](../examples/python/robust_hall_petch.py) |
| Materials | Does a steel tie still carry its load when it gets hot in a fire? | `robust` | [`robust_fire_steel.py`](../examples/python/robust_fire_steel.py) |
| Mechanical | Is a shaft strong enough in torsion for every torque and diameter? | `robust` | [`robust_shaft.py`](../examples/python/robust_shaft.py) |
| Mechanical | Does a machine on springs stay clear of its running speed for every stiffness and mass? | `robust` | [`robust_frequency.py`](../examples/python/robust_frequency.py) |
| Mechanical | Does a shaft stay below yield for every bending and torsion stress? | `robust` | [`robust_vonmises.py`](../examples/python/robust_vonmises.py) |
| Mechanical | Is a floating-point answer close enough to the exact one? | `linear-system` | [`linear_system.py`](../examples/python/linear_system.py) |
| Mechanical | Does a crane reach the right distance for every boom angle? | `robust` | [`robust_crane.py`](../examples/python/robust_crane.py) |
| Mechanical | Does a damped spring stay within 12 cm while it swings? | `trajectory` | [`trajectory_spring.py`](../examples/python/trajectory_spring.py) |
| Nanotechnology | Does a film reach its thickness for every growth per cycle in its range? | `robust` | [`robust_ald.py`](../examples/python/robust_ald.py) |
| Nanotechnology | Is an AFM cantilever stiffness in spec for every thickness? | `robust` | [`robust_cantilever.py`](../examples/python/robust_cantilever.py) |
| Nanotechnology | Is the Debye length short enough for a sensor for every salt level? | `robust` | [`robust_debye.py`](../examples/python/robust_debye.py) |
| Nuclear | Has a radioactive source decayed enough for every half-life in its range? | `robust` | [`robust_decay.py`](../examples/python/robust_decay.py) |
| Nuclear | Is a shield thick enough for every source strength and attenuation? | `robust` | [`robust_shield.py`](../examples/python/robust_shield.py) |
| Nuclear | Can the cooling remove the decay heat one hour after shutdown? | `robust` | [`robust_decay_heat.py`](../examples/python/robust_decay_heat.py) |
| Nuclear | Does a spent-fuel pool stay below 60 °C for ten hours after its cooling stops? | `trajectory` | [`trajectory_pool.py`](../examples/python/trajectory_pool.py) |
| Other engineering | Does a silo wall carry the grain pressure for every friction and density? | `robust` | [`robust_silo.py`](../examples/python/robust_silo.py) |
| Other engineering | Does a sprayer stay within the label rate for every flow and speed? | `robust` | [`robust_sprayer.py`](../examples/python/robust_sprayer.py) |
| Other engineering | Does a conveyor carry enough for every load area and speed? | `robust` | [`robust_belt.py`](../examples/python/robust_belt.py) |
| Resources | Does a mine deliver its contract for every grade and recovery? | `robust` | [`robust_ore.py`](../examples/python/robust_ore.py) |
| Resources | Is a rock slope stable for every friction and slope angle? | `robust` | [`robust_slope.py`](../examples/python/robust_slope.py) |
| Resources | Is an ore blend the cheapest that meets the tonnage and metal targets? | `lp-optimal` | [`lp_blend.py`](../examples/python/lp_blend.py) |

Run one with `python3 examples/python/NAME.py`.

## Limits

- `robust` can give a range wider than the true one when an input appears more than once in the
  formula. The checker then also uses the slopes (the mean-value form), and cuts the input ranges
  in half, again and again, up to 4096 pieces (`split` sets this). With slopes, each halving cuts
  the excess by about four instead of two, so far fewer pieces are needed. It can still be slow
  for many inputs.
- `robust` handles `+ − × ÷`, whole powers, square roots, `exp`, `log`, `sin`, `cos`, `atan`,
  `asin`, `π`, and tables of one or two inputs read on straight lines (in Python also `tan` and
  `acos`). Curved interpolation is not supported yet. A table is never read outside its points.
- `buckling` uses the energy criterion for loads that keep their direction. Its second-order
  check is linear: it takes imperfections as equivalent loads, and ignores yielding, cracking,
  large rotations and what happens after buckling.
- `trajectory` lets errors shrink when the system settles: by itself for cooling, draining and
  mixing, and with new `coordinates` for systems that swing (springs, control loops). The solver
  must find these coordinates (from the eigenvectors of its linearised system); the checker only
  checks them. A system that does not settle (an undamped swing, growth) still has errors that
  grow, so only short runs of it pass. With middle states the path is a parabola, and halving the
  steps divides the error by four; higher orders (cubic paths) are not checked yet.
- `plastic-collapse` assumes ductile members (they yield and keep their strength) and ignores
  buckling. This is the plastic theory itself, not a gap: for brittle members (cast iron, glass,
  unreinforced masonry in tension), check the elastic forces instead, with `linear-system` for the
  analysis and `robust` or `combinations` for the strength.
- `root` with `"unique": true` proves the root is the only one *in the range*. It needs the
  slope to stay above 0 (or below 0). When the slope range on the whole box is too wide, the
  checker cuts the box into up to 4096 pieces (`split`) and checks each piece. A root that is
  only barely unique (a slope very close to 0) can still be refused.
