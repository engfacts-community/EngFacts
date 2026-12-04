#!/usr/bin/env python3
"""Do the joists of a timber floor bend too much? All data are invented.

Usage:
    python3 joists.py            # build, check, print a summary
    python3 joists.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, joists_certificate

E = 11 * 10**9  # Pa (invented, a usual value for softwood)
I = F(1, 30000)  # m⁴: a 50 mm × 200 mm section, b h³ / 12


def floor(spans=(F(36, 10), 3), modulus=E):
    """1500 N/m on each joist, limit span / 300."""
    n = len(spans)
    return joists_certificate(load=[1500] * n, span=list(spans), modulus=[modulus] * n,
                              inertia=[I] * n, ratio=[300] * n)


GOOD = {"joists": floor()}
BAD = {"joists_long": floor(spans=(F(42, 10), 3)), "joists_zero": floor(modulus=0)}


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
