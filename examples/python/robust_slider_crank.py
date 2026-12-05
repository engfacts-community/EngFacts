#!/usr/bin/env python3
"""Does a piston stay inside its cylinder for every crank angle? All data are invented.

Usage:
    python3 robust_slider_crank.py            # build, check, print a summary
    python3 robust_slider_crank.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cos, inp, robust_certificate, sin, sqrt

TH = inp(0)
R, ROD = F(45, 1000), F(150, 1000)  # crank radius and rod length, m
# Distance from the crank axis to the piston pin, m
X = R * cos(TH) + sqrt(ROD ** 2 - R ** 2 * sin(TH) ** 2)
INPUTS = [("crank angle rad", 0, F(31416, 10000))]


GOOD = {"robust_slider_crank": robust_certificate(formula=X, inputs=INPUTS, low=F(100, 1000),
                                                  high=F(200, 1000))}
BAD = {"robust_slider_crank_tight": robust_certificate(formula=X, inputs=INPUTS, low=F(110, 1000),
                                                       high=F(200, 1000))}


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
