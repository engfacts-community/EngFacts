#!/usr/bin/env python3
"""Is a horizontal distance within tolerance for every measuring error? All data are invented.

Usage:
    python3 robust_slope_distance.py            # build, check, print a summary
    python3 robust_slope_distance.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

S, H = inp(0), inp(1)


def survey(err=F(5, 1000)):
    """Slope distance 250 m and height difference 20 m, measured within ± err; the horizontal
    distance must be 249.19 to 249.21 m."""
    return robust_certificate(formula=sqrt(S ** 2 - H ** 2), inputs=[("slope", 250 - err, 250 + err),
                                                                     ("height", F(1999, 100), F(2001, 100))],
                              low=F(24919, 100), high=F(24921, 100))


GOOD = {"robust_slope_distance": survey()}
BAD = {"robust_slope_distance_tape": survey(err=F(5, 100))}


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
