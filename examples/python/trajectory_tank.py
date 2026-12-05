#!/usr/bin/env python3
"""Does a draining tank keep enough water for one minute? All data are invented.

Usage:
    python3 trajectory_tank.py            # build, check, print a summary
    python3 trajectory_tank.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, trajectory_certificate, sqrt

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


H, T, A_OUT = inp(0), inp(1), inp(2)
G0 = F(980665, 100000)  # standard gravity, m/s² (3rd CGPM, 1901)
A_TANK = 2  # tank floor area, m² (invented)
# Torricelli: the level falls as the outlet area over the tank area times sqrt(2 g h), m/s
DROP = -(A_OUT / A_TANK) * sqrt(2 * G0 * H)
OUTLET = ("outlet area m2", F(995, 100000), F(1005, 100000))


def rate(t, y):
    return [-(float(OUTLET[1] + OUTLET[2]) / 2 / A_TANK) * (2 * float(G0) * y[0]) ** 0.5]


def cert(seconds):
    ts, ys = rk4(rate, 0.0, [2.0], float(seconds), seconds)
    return trajectory_certificate(equations=[DROP], state=["level m"], parameters=[OUTLET],
                                  times=ts, states=ys, start_error=F(1, 1000), radius=F(1, 10),
                                  low=[F(1, 2)])


GOOD = {"trajectory_tank": cert(60)}
BAD = {"trajectory_tank_longer": cert(75)}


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
