#!/usr/bin/env python3
"""Is an angle found from three measured sides within its tolerance? All data are invented.

Usage:
    python3 robust_triangle_angle.py            # build, check, print a summary
    python3 robust_triangle_angle.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, acos, inp, robust_certificate

A, B, C = inp(0), inp(1), inp(2)
# Law of cosines: angle opposite side c, in degrees
ANGLE = acos((A ** 2 + B ** 2 - C ** 2) / (2 * A * B)) * 180 / PI
E = F(1, 100)  # measuring error of each side, m
INPUTS = [("a m", 100 - E, 100 + E), ("b m", 100 - E, 100 + E), ("c m", 100 - E, 100 + E)]


GOOD = {"robust_triangle_angle": robust_certificate(formula=ANGLE, inputs=INPUTS,
                                                    low=F(5995, 100), high=F(6005, 100))}
BAD = {"robust_triangle_angle_tight": robust_certificate(formula=ANGLE, inputs=INPUTS,
                                                         low=F(5999, 100), high=F(6001, 100))}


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
