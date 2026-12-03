#!/usr/bin/env python3
"""A pump with its pipes, and a heat exchanger. All designs and tests are invented.

Usage:
    python3 pump_exchanger.py            # build, check, print a summary
    python3 pump_exchanger.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, heat_exchanger_certificate, pump_certificate

# Flow in m³/s, heads in m, weight in N/m³, power in W; speed in turns per minute.
PUMP_TESTS = [{"flow": F(1, 100), "speed": 1450}, {"flow": F(5, 100), "speed": 1450}]
# Heat capacity flows in kW/K, temperatures in °C, heat in kW.
HX_TESTS = [{"hotFlow": 5, "coldFlow": 5, "hot": 60, "cold": 10},
            {"hotFlow": 20, "coldFlow": 20, "hot": 100, "cold": 30}]


def pump(static=20, required=3, motor=20000, speed=1450, **more):
    return pump_certificate(
        shutoff=40, fall=5000, curve_error=F(1, 2), static=static, loss=8000,
        pipe_error=F(1, 2), suction=9, suction_loss=500, required=required, margin=1,
        weight=9810, efficiency=F(7, 10), motor=motor, tests=PUMP_TESTS,
        conditions={"speed": speed}, **more)


def exchanger(arrangement="counter", needed=300, hot=90, conditions=None):
    return heat_exchanger_certificate(arrangement, hot_flow=10, cold_flow=8, conductance=15,
                                      hot=hot, cold=20, needed=needed, tests=HX_TESTS,
                                      conditions=conditions)


def main() -> int:
    good = {"pump": pump(), "heat_exchanger_counter": exchanger(),
            "heat_exchanger_parallel": exchanger("parallel", needed=250)}
    bad = {
        "pump_range": pump(static=0),
        "pump_speed": pump(speed=2900),
        "pump_bracket": pump(bracket=(F(1, 100), F(3, 100))),
        "pump_suction": pump(required=8),
        "pump_motor": pump(motor=10000),
        "heat_exchanger_heat": exchanger(needed=450),
        "heat_exchanger_parallel_heat": exchanger("parallel", needed=310),
        "heat_exchanger_range": exchanger(hot=120),
        "heat_exchanger_override": exchanger(conditions={"hot": 90}),
        "heat_exchanger_arrangement": exchanger("crossflow"),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
