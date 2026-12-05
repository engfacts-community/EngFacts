#!/usr/bin/env python3
"""Do two rooms stay above 15 °C for a night after the heating stops? All data are invented.

Usage:
    python3 trajectory_house.py            # build, check, print a summary
    python3 trajectory_house.py --write    # also refresh examples/certificates/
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


T1, T2, TIME, OUT = inp(0), inp(1), inp(2), inp(3)
# Invented house: heat capacities in kWh/K, heat flows in kW/K, time in hours.
CAP1, CAP2 = 3, 2  # heat stored per kelvin in room 1 and room 2
LOSS1, LOSS2 = F(15, 100), F(1, 10)  # heat lost to the outside per kelvin
LINK = F(3, 10)  # heat passed between the rooms per kelvin
COOL1 = (-LOSS1 * (T1 - OUT) - LINK * (T1 - T2)) / CAP1
COOL2 = (-LOSS2 * (T2 - OUT) - LINK * (T2 - T1)) / CAP2
OUTSIDE = ("outside temperature C", -2, 2)


def rate(t, y):
    return [float(-LOSS1 * y[0] - LINK * (y[0] - y[1])) / CAP1,
            float(-LOSS2 * y[1] - LINK * (y[1] - y[0])) / CAP2]


def cert(hours):
    ts, ys = rk4(rate, 0.0, [21.0, 19.0], float(hours), 8 * hours)
    return trajectory_certificate(equations=[COOL1, COOL2], state=["room 1 C", "room 2 C"],
                                  parameters=[OUTSIDE], times=ts, states=ys,
                                  start_error=F(1, 10), radius=3, low=[15, 15])


GOOD = {"trajectory_house": cert(4)}
BAD = {"trajectory_house_night": cert(10)}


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
