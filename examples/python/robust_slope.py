#!/usr/bin/env python3
"""Is a rock slope stable for every friction and slope angle? All data are invented.

Usage:
    python3 robust_slope.py            # build, check, print a summary
    python3 robust_slope.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

TP, TB = inp(0), inp(1)


def slope(tb_high=F(5, 10)):
    """Tangent of the friction angle and of the slope angle; factor of safety tan φ / tan β ≥ 1.3."""
    return robust_certificate(formula=TP / TB, inputs=[("tan friction", F(7, 10), F(75, 100)),
                                                       ("tan slope", F(45, 100), tb_high)], low=F(13, 10))


GOOD = {"robust_slope": slope()}
BAD = {"robust_slope_steep": slope(tb_high=F(6, 10))}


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
