#!/usr/bin/env python3
"""Does a crane reach the right distance for every boom angle? All data are invented.

Usage:
    python3 robust_crane.py            # build, check, print a summary
    python3 robust_crane.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

DEG = PI / 180  # degrees to radians (the checker bounds pi to 20 decimals)

L, A = inp(0), inp(1)
REACH = L * cos(A * DEG)  # horizontal reach of the boom tip, m
INPUTS = [("boom length m", 20, F(2005, 100)), ("boom angle deg", 55, 65)]


GOOD = {"robust_crane": robust_certificate(formula=REACH, inputs=INPUTS, low=8, high=12)}
BAD = {"robust_crane_short": robust_certificate(formula=REACH, inputs=INPUTS, low=8, high=11)}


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
