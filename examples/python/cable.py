#!/usr/bin/env python3
"""Cable of a small suspension bridge. All data are invented.

Usage:
    python3 cable.py            # build, check, print a summary
    python3 cable.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cable_certificate

def cable(load=10, pull=2000, strength=2200, sag=7):
    """100 m span (kN, m)."""
    return cable_certificate(span=100, load=load, pull=pull, strength=strength, sag=sag)


GOOD = {"cable": cable()}
BAD = {"cable_weak": cable(strength=2000), "cable_sag": cable(sag=6),
       "cable_loaded": cable(load=20), "cable_slack": cable(pull=0)}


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
