#!/usr/bin/env python3
"""Is the voltage drop of a cable below 3 % for every current? All data are invented.

Usage:
    python3 robust_cable_drop.py            # build, check, print a summary
    python3 robust_cable_drop.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

I, L, RHO, A = inp(0), inp(1), inp(2), inp(3)


def cable(area=10):
    """Current (A), length (m), copper resistivity (Ω·mm²/m), cross-section (mm²); 3 % of 230 V."""
    return robust_certificate(formula=2 * I * L * RHO / A, inputs=[("current", 30, 32), ("length", 40, 42),
                                                                   ("resistivity", F(172, 10000), F(178, 10000)),
                                                                   ("area", area, area)], high=F(69, 10))


GOOD = {"robust_cable_drop": cable()}
BAD = {"robust_cable_drop_thin": cable(area=6)}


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
