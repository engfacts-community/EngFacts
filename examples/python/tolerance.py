#!/usr/bin/env python3
"""Gap between a shaft and parts with tolerances. All data are invented.

Usage:
    python3 tolerance.py            # build, check, print a summary
    python3 tolerance.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, tolerance_certificate

def gap(tolerance=F(1, 20), low=F(1, 10), high=F(1, 2)):
    """A housing of 50 mm holds two parts of 20 mm and 29.7 mm."""
    return tolerance_certificate([(1, 50, tolerance), (-1, 20, tolerance),
                                  (-1, F(297, 10), tolerance)], low=low, high=high)


GOOD = {"tolerance": gap()}
BAD = {"tolerance_loose": gap(tolerance=F(1, 10)), "tolerance_low": gap(low=F(1, 5)),
       "tolerance_high": gap(high=F(2, 5)), "tolerance_negative": gap(tolerance=F(-1, 20))}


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
