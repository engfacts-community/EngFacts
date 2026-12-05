#!/usr/bin/env python3
"""Does a spent-fuel pool stay below 60 °C for ten hours after its cooling stops? All data are invented.

Usage:
    python3 trajectory_pool.py            # build, check, print a summary
    python3 trajectory_pool.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, trajectory_certificate

def rk4(f, t0, y0, t1, steps):
    """What a solver does: Runge-Kutta in floating point, with fixed steps."""
    h = (t1 - t0) / steps
    ts, ys = [t0], [list(y0)]
    t, y = t0, list(y0)
    for _ in range(steps):
        k1 = f(t, y)
        k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        t += h
        ts.append(t)
        ys.append(y)
    return ts, ys


TEMP, T, HEAT = inp(0), inp(1), inp(2)
# Invented pool: 1000 m³ of water, heat losses to the hall, decay heat taken as constant.
CAP = 4180000  # heat capacity of the pool water, kJ/K (1000 t times 4.18 kJ/(kg K))
LOSS = 180000  # heat lost to the hall, kJ/h per K above the hall temperature
HALL = 25  # hall temperature, °C
# Temperature rise, K/h (time in hours, heat in kJ/h)
RISE = (HEAT - LOSS * (TEMP - HALL)) / CAP
HEATS = ("decay heat kJ/h", 6840000, 7560000)  # 1.9 to 2.1 MW


def rate(t, y):
    return [((HEATS[1] + HEATS[2]) / 2 - LOSS * (y[0] - HALL)) / CAP]


def cert(hours):
    ts, ys = rk4(rate, 0.0, [40.0], float(hours), 4 * hours)
    return trajectory_certificate(equations=[RISE], state=["pool temperature C"], parameters=[HEATS],
                                  times=ts, states=ys, start_error=F(1, 10), radius=5, high=[60])


GOOD = {"trajectory_pool": cert(10)}
BAD = {"trajectory_pool_two_days": cert(48)}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
