#!/usr/bin/env python3
"""Does a divider stay in its window with 1 % resistors? All data are invented.

Usage:
    python3 divider.py            # build, check, print a summary
    python3 divider.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, divider_certificate

def divider(tol=F(1, 100)):
    """10 kΩ over 5 kΩ from 5 V; window 1.6 V to 1.72 V (invented values)."""
    return divider_certificate(supply=5, r1_low=10000 * (1 - tol), r1_high=10000 * (1 + tol),
                               r2_low=5000 * (1 - tol), r2_high=5000 * (1 + tol),
                               low=F(16, 10), high=F(172, 100))


GOOD = {"divider": divider()}
BAD = {"divider_loose": divider(tol=F(5, 100))}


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
