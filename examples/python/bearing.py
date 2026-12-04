#!/usr/bin/env python3
"""Does a ball bearing last through its duty? All data are invented.

Usage:
    python3 bearing.py            # build, check, print a summary
    python3 bearing.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, bearing_certificate

def duty(peak=8, rating=30):
    """100 M turns at 3 kN, 50 M at 5 kN, 10 M at the peak load (invented)."""
    return bearing_certificate(rating=rating, exponent=3, turns=[100, 50, 10],
                               load=[3, 5, peak], max_damage=1)


GOOD = {"bearing": duty()}
BAD = {"bearing_heavy": duty(peak=14), "bearing_zero": duty(peak=0)}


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
