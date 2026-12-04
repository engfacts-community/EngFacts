#!/usr/bin/env python3
"""Can a crack found in a steel part grow suddenly? All data are invented.

Usage:
    python3 crack.py            # build, check, print a summary
    python3 crack.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, crack_certificate

def part(size=F(5, 1000), toughness=50):
    """Edge crack (Y = 1.12), 200 MPa across it, K_IC = 50 MPa √m (invented)."""
    return crack_certificate(shape=F(112, 100), stress=200, size=size, toughness=toughness)


GOOD = {"crack": part()}
BAD = {"crack_deep": part(size=F(2, 100)), "crack_negative": part(toughness=-50)}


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
