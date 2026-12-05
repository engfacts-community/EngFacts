#!/usr/bin/env python3
"""At what angle must a water jet leave the nozzle to reach a window? All data are invented.

Usage:
    python3 root_jet_angle.py            # build, check, print a summary
    python3 root_jet_angle.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cos, inp, root_certificate, sin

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


TH = inp(0)
V, D = 20, 30  # jet speed m/s and distance m (invented)
G0 = F(980665, 100000)  # standard gravity, m/s^2 (CGPM 1901)
# Range on flat ground minus the distance: v^2 sin(2 theta) / g - d
RANGE = V ** 2 * 2 * sin(TH) * cos(TH) / G0 - D


def g(t):
    return V ** 2 * math.sin(2 * t) / float(G0) - D


LO, HI = bracket(bisect(g, 0.1, 0.7))


# A flat and a steep angle both reach the window. The flat one is the only root near the bracket;
# over 0.2 to 1.0 rad the slope changes sign, so the checker refuses to call it the only one.
GOOD = {"root_jet_angle": root_certificate(formula=RANGE, inputs=[("angle rad", LO, HI)], unknown=0,
                                           unique=True)}
BAD = {"root_jet_angle_wide": root_certificate(formula=RANGE, inputs=[("angle rad", F(2, 10), 1)],
                                               unknown=0, unique=True)}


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
