#!/usr/bin/env python3
"""Pressure and settlement under a footing. All data are invented.

Usage:
    python3 footing.py            # build, check, print a summary
    python3 footing.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, footing_certificate

def footing(load=600, moment=100, pressure=250, settlement=F(1, 20), stiffness=20000):
    """2 m wide, 2 m long (kN, m, kPa)."""
    return footing_certificate([(2, stiffness), (3, 40000)], width=2, length=2, load=load,
                               moment=moment, pressure=pressure, settlement=settlement)


GOOD = {"footing": footing()}
BAD = {
    "footing_pressure": footing(load=900),
    "footing_lift": footing(moment=250),
    "footing_settlement": footing(settlement=F(3, 200)),
    "footing_soft": footing(stiffness=5000),
}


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
