#!/usr/bin/env python3
"""Repeated doses of a drug. Not medical advice. All data are invented.

Usage:
    python3 dosing.py            # build, check, print a summary
    python3 dosing.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, dosing_certificate

def doses(dose=10, keep_low=F(2, 5), keep_high=F(3, 5), after=3, low=6, high=25):
    """Between 40 % and 60 % is left when the next dose comes (mg/L)."""
    return dosing_certificate(dose=dose, keep_low=keep_low, keep_high=keep_high, after=after,
                              low=low, high=high)


GOOD = {"dosing": doses()}
BAD = {"dosing_high": doses(dose=12), "dosing_low": doses(dose=8), "dosing_early": doses(after=1),
       "dosing_kept": doses(keep_high=1)}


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
