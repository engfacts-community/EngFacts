#!/usr/bin/env python3
"""Can an aircraft fly the route for every fuel burn and lift-to-drag ratio? All data are invented.

Usage:
    python3 robust_breguet.py            # build, check, print a summary
    python3 robust_breguet.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

V, C, LD, W = inp(0), inp(1), inp(2), inp(3)
RANGE = V / C * LD * log(W)  # Breguet range (m); W is take-off over landing weight


def flight(w_low=F(125, 100)):
    """Speed (m/s), fuel use (1/s), lift-to-drag, weight ratio; route 4000 km (invented)."""
    return robust_certificate(formula=RANGE, inputs=[("speed", 230, 240), ("fuel use", F(16, 100000), F(17, 100000)),
                                                     ("L/D", 15, 17), ("weights", w_low, F(13, 10))],
                              low=4000000)


GOOD = {"robust_breguet": flight()}
BAD = {"robust_breguet_heavy": flight(w_low=F(12, 10))}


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
