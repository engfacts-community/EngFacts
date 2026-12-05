#!/usr/bin/env python3
"""Does a damped spring stay within 12 cm while it swings? All data are invented.

Usage:
    python3 trajectory_spring.py            # build, check, print a summary
    python3 trajectory_spring.py --write    # also refresh examples/certificates/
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


X, V, T, K = inp(0), inp(1), inp(2), inp(3)
# Invented spring: 1 kg mass, stiffness about 9.25 N/m, damping 1 N s/m.
MASS, DAMPING = 1, 1
STIFF = ("stiffness N/m", F(924, 100), F(926, 100))
EQUATIONS = [V, (-K * X - DAMPING * V) / MASS]  # x' = v, v' = (-k x - c v) / m
# The swing turns at B = 3 rad/s and shrinks at A = 1/2 per second (for k = 37/4 = A² + B²).
# New coordinates: x = w1 and v = -A w1 + B w2, in which the motion is a shrinking turning.
A, B = F(1, 2), 3
P = [[1, 0], [-A, B]]
Q = [[1, 0], [A / B, F(1, B)]]  # the inverse of P; the checker proves P Q = I


# Checked steps per second. With middle states the path is a parabola; a line needed 100.
STEPS_PER_SECOND = 10


def rate(t, y):
    k = float(STIFF[1] + STIFF[2]) / 2
    return [y[1], (-k * y[0] - DAMPING * y[1]) / MASS]


def cert(start, seconds, per_second=STEPS_PER_SECOND):
    # The solver runs twice as many small steps; every other state is a middle state.
    ts, ys = rk4(rate, 0.0, start, float(seconds), 2 * per_second * seconds)
    return trajectory_certificate(equations=EQUATIONS, state=["position m", "speed m/s"],
                                  parameters=[STIFF], times=ts[::2], states=ys[::2],
                                  mid_states=ys[1::2],
                                  start_error=F(1, 10000), radius=F(1, 10),
                                  low=[F(-12, 100), None], high=[F(12, 100), None],
                                  coordinates=(P, Q))


GOOD = {"trajectory_spring": cert([0.1, 0.0], 10)}
BAD = {"trajectory_spring_pushed": cert([0.1, 0.3], 10)}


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
