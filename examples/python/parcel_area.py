#!/usr/bin/env python3
"""Is the area of a parcel right? All data are invented.

Usage:
    python3 parcel_area.py            # build, check, print a summary
    python3 parcel_area.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, parcel_area_certificate

X = [0, 40, 40, 25, 0]  # m (invented)
Y = [0, 0, 25, 30, 30]


GOOD = {"parcel_area": parcel_area_certificate(x=X, y=Y, area=F(2325, 2))}
BAD = {"parcel_area_wrong": parcel_area_certificate(x=X, y=Y, area=1200),
       "parcel_area_line": parcel_area_certificate(x=[0, 1], y=[0, 1], area=0)}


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
