#!/usr/bin/env python3
"""Does a garden retaining wall hold? All data are invented.

Usage:
    python3 retaining_wall.py            # build, check, print a summary
    python3 retaining_wall.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, retaining_wall_certificate

def wall(weight=120, arm=1):
    """3 m of dry soil at 18 kN/m³, k = 1/3, friction 0.5, factor 1.5 (invented)."""
    return retaining_wall_certificate(k=F(1, 3), soil=18, height=3, weight=weight, arm=arm,
                                      friction=F(1, 2), factor=F(3, 2))


GOOD = {"retaining_wall": wall()}
BAD = {"retaining_wall_slides": wall(weight=70), "retaining_wall_tips": wall(arm=F(3, 10))}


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
