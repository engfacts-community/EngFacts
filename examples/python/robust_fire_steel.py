#!/usr/bin/env python3
"""Does a steel tie still carry its load when it gets hot in a fire? All data are invented.

Usage:
    python3 robust_fire_steel.py            # build, check, print a summary
    python3 robust_fire_steel.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate, table

T, FY, A, N = inp(0), inp(1), inp(2), inp(3)
# Strength left at temperature T (°C), as a fraction of the cold strength. Invented points; a real
# check uses the curve of its code or of tests.
REDUCTION = [(20, 1), (400, 1), (500, F(78, 100)), (600, F(47, 100)), (700, F(23, 100))]
# Capacity left minus the load, N (fy in N/mm², area in mm², load in N)
MARGIN = FY * A * table(T, REDUCTION) - N
INPUTS = [("steel temperature C", 500, 550), ("fy N/mm2", 355, 355), ("area mm2", 2000, 2000),
          ("load N", 200000, 250000)]


GOOD = {"robust_fire_steel": robust_certificate(formula=MARGIN, inputs=INPUTS, low=0)}
BAD = {"robust_fire_steel_hotter": robust_certificate(
    formula=MARGIN, inputs=[("steel temperature C", 600, 700)] + INPUTS[1:], low=0)}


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
