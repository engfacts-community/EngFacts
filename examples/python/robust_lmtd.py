#!/usr/bin/env python3
"""Does a heat exchanger meet its duty for every temperature difference? All data are invented.

Usage:
    python3 robust_lmtd.py            # build, check, print a summary
    python3 robust_lmtd.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

U, A, D1, D2 = inp(0), inp(1), inp(2), inp(3)
LMTD = (D1 - D2) / log(D1 / D2)  # log mean temperature difference (K)


def exchanger(area=20):
    """Heat transfer coefficient (W/m²K), area (m²), end temperature differences (K); 250 kW."""
    return robust_certificate(formula=U * A * LMTD, inputs=[("U", 500, 550), ("area", area, area), ("end 1", 40, 42),
                                                            ("end 2", 20, 21)], low=250000)


GOOD = {"robust_lmtd": exchanger()}
BAD = {"robust_lmtd_small": exchanger(area=15)}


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
