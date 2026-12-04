#!/usr/bin/env python3
"""Is the wall of a tank thick enough? All data are invented.

Usage:
    python3 vessel.py            # build, check, print a summary
    python3 vessel.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, vessel_certificate

def tank(thickness=10):
    """1.6 MPa, radius 500 mm, allowable 120 MPa, thin when r ≥ 10 t (invented)."""
    return vessel_certificate(pressure=F(16, 10), radius=500, thickness=thickness, ratio=10,
                              allowable=120)


GOOD = {"vessel": tank()}
BAD = {"vessel_thin": tank(thickness=6), "vessel_thick": tank(thickness=60)}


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
