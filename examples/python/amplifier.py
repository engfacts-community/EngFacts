#!/usr/bin/env python3
"""Amplifier with a gain of about 10. All data are invented.

Usage:
    python3 amplifier.py            # build, check, print a summary
    python3 amplifier.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, amplifier_certificate

def amplifier(alone=100000, tolerance=F(1, 100), low=F(97, 10), high=F(103, 10)):
    """Resistors of 1 and 9 kilo-ohm."""
    return amplifier_certificate(alone=alone, r=1000, s=9000, tolerance=tolerance, low=low,
                                 high=high)


GOOD = {"amplifier": amplifier()}
BAD = {"amplifier_tolerance": amplifier(tolerance=F(1, 20)), "amplifier_weak": amplifier(alone=50),
       "amplifier_low": amplifier(low=10), "amplifier_high": amplifier(high=10)}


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
