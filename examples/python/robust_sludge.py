#!/usr/bin/env python3
"""Does an activated sludge plant keep its food-to-biomass ratio in range? All data are invented.

Usage:
    python3 robust_sludge.py            # build, check, print a summary
    python3 robust_sludge.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

Q, S0, X = inp(0), inp(1), inp(2)
FM = Q * S0 / (1000 * X)  # tank of 1000 m³


def plant(x_high=3000):
    """Flow (m³/d), inflow BOD and biomass (g/m³) as ranges; ratio 0.05 to 0.5 per day (invented)."""
    return robust_certificate(formula=FM, inputs=[("flow", 900, 1100), ("BOD", 200, 250),
                                                  ("biomass", 2500, x_high)], low=F(5, 100), high=F(1, 2))


GOOD = {"robust_sludge": plant()}
BAD = {"robust_sludge_thick": plant(x_high=4000)}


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
