#!/usr/bin/env python3
"""Is the approach speed above the stall speed for every weight and air density? All data are invented.

Usage:
    python3 robust_stall.py            # build, check, print a summary
    python3 robust_stall.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

W, RHO, CL = inp(0), inp(1), inp(2)
STALL_SQ = 2 * W / (RHO * 16 * CL)  # wing area 16 m²


def approach(rho_low=1):
    """Weight (N), air density (kg/m³) and lift coefficient as ranges; approach at 30 m/s."""
    return robust_certificate(formula=STALL_SQ, inputs=[("weight", 9000, 10500),
                                                        ("density", rho_low, F(1225, 1000)),
                                                        ("lift", F(15, 10), F(16, 10))], high=30 ** 2)


GOOD = {"robust_stall": approach()}
BAD = {"robust_stall_hot": approach(rho_low=F(9, 10))}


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
