#!/usr/bin/env python3
"""Coil spring of a valve. All data are invented.

Usage:
    python3 spring.py            # build, check, print a summary
    python3 spring.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, spring_certificate

def spring(force=200, wire=4, turns=8, allowed=400, room=30):
    """Coil of 30 mm (N, mm)."""
    return spring_certificate(force=force, coil=30, wire=wire, turns=turns, modulus=80000,
                              correction=F(6, 5), allowed=allowed, room=room)


GOOD = {"spring": spring()}
BAD = {"spring_thin": spring(wire=3), "spring_soft": spring(turns=20),
       "spring_stress": spring(allowed=200), "spring_wire": spring(wire=40)}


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
