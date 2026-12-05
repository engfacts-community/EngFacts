#!/usr/bin/env python3
"""Where does a fan settle on its duct, for any speed in a range? The fan's pressure comes from a
chart with one curve per speed (a table with two inputs). All data are invented.

Usage:
    python3 root_fan_chart.py            # build, check, print a summary
    python3 root_fan_chart.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, root_certificate, table2

def bisect(g, a, b, steps=60):
    """What a solver does: find a root of g between a and b in floating point."""
    for _ in range(steps):
        m = (a + b) / 2
        if (g(a) <= 0) == (g(m) <= 0):
            a = m
        else:
            b = m
    return (a + b) / 2


def bracket(t, width=1e-9):
    """Fractions just below and above the solver's root."""
    return F(t - width).limit_denominator(10**12), F(t + width).limit_denominator(10**12)


Q, N = inp(0), inp(1)
# Fan pressure (Pa) against air flow (m3/s), one curve per speed (rpm). Invented points; a real
# check uses the maker's chart.
CHART = [
    (1000, [(0, 400), (1, 385), (2, 340), (3, 265), (4, 160), (5, 25)]),
    (1200, [(0, 576), (1, 560), (2, 520), (3, 450), (4, 355), (5, 230)]),
    (1400, [(0, 784), (1, 770), (2, 735), (3, 675), (4, 590), (5, 480)]),
]
K = 30  # duct loss coefficient, Pa per (m3/s)² (invented)
# Fan pressure minus the pressure the duct needs
BALANCE = table2(Q, N, CHART) - K * Q ** 2


def line(pts, x):
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x <= x1:
            return y0 + (y1 - y0) * (x - x0) / (x1 - x0)
    return pts[-1][1]


def pressure(q, n):
    for (n0, r0), (n1, r1) in zip(CHART, CHART[1:]):
        if n <= n1:
            p0, p1 = line(r0, q), line(r1, q)
            return p0 + (p1 - p0) * (n - n0) / (n1 - n0)
    return line(CHART[-1][1], q)


def g(q, n):
    return pressure(q, n) - K * q * q


# For every speed from 1100 to 1300 rpm, the operating flow lies in the range found below.
LO = F(bisect(lambda q: g(q, 1100), 0, 5) - 0.01).limit_denominator(1000)
HI = F(bisect(lambda q: g(q, 1300), 0, 5) + 0.01).limit_denominator(1000)
SPEED = ("speed rpm", 1100, 1300)

# Along every curve the fan pressure falls as the flow grows, and the duct pressure rises, so the
# operating point is the only one: the checker proves it from the slopes of the chart.
GOOD = {"root_fan_chart": root_certificate(formula=BALANCE, inputs=[("Q m3/s", LO, HI), SPEED],
                                           unknown=0, unique=True)}
# Speeds down to 900 rpm are below the lowest curve of the chart: refused.
BAD = {"root_fan_chart_slow": root_certificate(
    formula=BALANCE, inputs=[("Q m3/s", LO, HI), ("speed rpm", 900, 1300)], unknown=0)}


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
