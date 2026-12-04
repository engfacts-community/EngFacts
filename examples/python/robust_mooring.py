#!/usr/bin/env python3
"""Do mooring lines hold a ship for every wind? All data are invented.

Usage:
    python3 robust_mooring.py            # build, check, print a summary
    python3 robust_mooring.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

RHO, CD, A, V = inp(0), inp(1), inp(2), inp(3)


def berth(v_high=22):
    """Air density, drag coefficient, side area (m²), wind (m/s); lines hold 200 kN."""
    return robust_certificate(formula=RHO * CD * A * V ** 2 / 2,
                              inputs=[("air", F(12, 10), F(125, 100)), ("drag", 1, F(12, 10)), ("area", 400, 420),
                                      ("wind", 20, v_high)], high=200000)


GOOD = {"robust_mooring": berth()}
BAD = {"robust_mooring_storm": berth(v_high=30)}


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
