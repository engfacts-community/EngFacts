#!/usr/bin/env python3
"""Building pushed sideways. All data are invented.

Usage:
    python3 storeys.py            # build, check, print a summary
    python3 storeys.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, storeys_certificate

def building(force=100, stiffness=60000, strength=700):
    """Three floors (kN, m)."""
    drift = F(1, 100)
    return storeys_certificate([(force, stiffness, strength, drift),
                                (2 * force, stiffness, strength, drift),
                                (3 * force, stiffness, strength, drift)])


GOOD = {"storeys": building()}
BAD = {"storeys_soft": building(stiffness=50000), "storeys_weak": building(strength=500),
       "storeys_pushed": building(force=200),
       "storeys_stiffness": building(stiffness=-1)}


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
