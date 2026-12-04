#!/usr/bin/env python3
"""Does a two-span beam hold under every combination? All data are invented.

Usage:
    python3 combinations.py            # build, check, print a summary
    python3 combinations.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, combinations_certificate

# Points: moment at mid-span 1, moment at the middle support (kN·m, invented values).
# Actions: dead load, live load on span 1, live load on span 2.
EFFECTS = [[40, 50, -10], [-60, -35, -35]]
LOW = [1, 0, 0]
HIGH = [F(135, 100), F(15, 10), F(15, 10)]  # factor ranges: an input, from the standard followed


GOOD = {"combinations": combinations_certificate(effects=EFFECTS, low=LOW, high=HIGH,
                                                 capacity=[160, 200])}
BAD = {"combinations_support": combinations_certificate(effects=EFFECTS, low=LOW, high=HIGH,
                                                        capacity=[160, 180])}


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
