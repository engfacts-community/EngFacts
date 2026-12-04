#!/usr/bin/env python3
"""Does a project finish within budget for every cost performance in range? All data are invented.

Usage:
    python3 robust_budget.py            # build, check, print a summary
    python3 robust_budget.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

BAC, CPI = inp(0), inp(1)


def project(cpi_low=F(92, 100)):
    """Budget at completion and cost performance index; the cost estimate BAC / CPI ≤ 1.1 M."""
    return robust_certificate(formula=BAC / CPI, inputs=[("budget", 10**6, 10**6), ("CPI", cpi_low, F(105, 100))],
                              high=1100000)


GOOD = {"robust_budget": project()}
BAD = {"robust_budget_overrun": project(cpi_low=F(85, 100))}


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
