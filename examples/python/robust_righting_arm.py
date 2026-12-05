#!/usr/bin/env python3
"""Does a ship keep enough righting arm for every heel? All data are invented.

Usage:
    python3 robust_righting_arm.py            # build, check, print a summary
    python3 robust_righting_arm.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

GM, TH = inp(0), inp(1)
BM = 3  # metacentric radius, m (invented)
# Wall-sided formula: GZ = sin(heel) (GM + BM tan^2(heel) / 2); only while the deck edge stays dry
GZ = sin(TH) * (GM + BM * (sin(TH) / cos(TH)) ** 2 / 2)
INPUTS = [("GM m", F(8, 10), 1), ("heel rad", F(1, 10), F(5, 10))]


GOOD = {"robust_righting_arm": robust_certificate(formula=GZ, inputs=INPUTS, low=F(8, 100))}
BAD = {"robust_righting_arm_high": robust_certificate(formula=GZ, inputs=INPUTS, low=F(9, 100))}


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
