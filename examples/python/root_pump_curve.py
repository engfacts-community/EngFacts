#!/usr/bin/env python3
"""Where does a pump work on its pipe system (pump curve from a table)? All data are invented.

Usage:
    python3 root_pump_curve.py            # build, check, print a summary
    python3 root_pump_curve.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, root_certificate, table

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


Q, HS = inp(0), inp(1)
# Pump head (m) against flow (L/s), read from the maker's curve (invented points)
CURVE = [(0, 40), (10, 39), (20, 36), (30, 31), (40, 24), (50, 15)]
K = F(1, 100)  # pipe loss coefficient, m per (L/s)² (invented)
# Pump head minus the head the system needs (static lift plus pipe loss)
BALANCE = table(Q, CURVE) - (HS + K * Q ** 2)


def head(q):
    for (x0, y0), (x1, y1) in zip(CURVE, CURVE[1:]):
        if q <= x1:
            return y0 + (y1 - y0) * (q - x0) / (x1 - x0)
    return CURVE[-1][1]


def g(q, hs):
    return head(q) - (hs + float(K) * q * q)


# For every static lift from 18 to 20 m, the operating flow lies in the range found below.
LO = F(bisect(lambda q: g(q, 20), 0, 50) - 0.01).limit_denominator(1000)
HI = F(bisect(lambda q: g(q, 18), 0, 50) + 0.01).limit_denominator(1000)


# The pump head falls and the system head rises with the flow, so the operating point is the only
# one: the checker proves it from the slopes of the table segments.
GOOD = {"root_pump_curve": root_certificate(formula=BALANCE, inputs=[("Q", LO, HI), ("lift", 18, 20)],
                                            unknown=0, unique=True)}
BAD = {"root_pump_curve_beyond": root_certificate(formula=BALANCE,
                                                  inputs=[("Q", LO, 60), ("lift", 18, 20)], unknown=0)}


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
