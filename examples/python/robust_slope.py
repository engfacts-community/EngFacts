#!/usr/bin/env python3
"""Is a rock slope stable for every friction and slope angle? All data are invented.

Usage:
    python3 robust_slope.py            # build, check, print a summary
    python3 robust_slope.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

DEG = PI / 180  # degrees to radians (the checker bounds pi to 20 decimals)

PHI, BETA = inp(0), inp(1)
# Planar sliding with no cohesion and no water: safety factor tan(phi) / tan(beta)
FS = (sin(PHI * DEG) * cos(BETA * DEG)) / (cos(PHI * DEG) * sin(BETA * DEG))
INPUTS = [("friction angle deg", 32, 36), ("slope angle deg", 20, 24)]


GOOD = {"robust_slope": robust_certificate(formula=FS, inputs=INPUTS, low=F(13, 10))}
BAD = {"robust_slope_steep": robust_certificate(formula=FS, inputs=INPUTS, low=F(15, 10))}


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
