#!/usr/bin/env python3
"""Is a mortgage payment affordable for every interest rate? All data are invented.

Usage:
    python3 robust_mortgage.py            # build, check, print a summary
    python3 robust_mortgage.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

P, R_ = inp(0), inp(1)
G = (1 + R_) ** 240  # 20 years of monthly payments
PAY = P * R_ * G / (G - 1)  # rate appears several times, so the checker splits


def loan(r_high=F(4, 1000)):
    """Loan and monthly rate as ranges; payment at most 1350 a month."""
    return robust_certificate(formula=PAY, inputs=[("loan", 200000, 200000), ("rate", F(3, 1000), r_high)],
                              high=1350)


GOOD = {"robust_mortgage": loan()}
BAD = {"robust_mortgage_rates_up": loan(r_high=F(6, 1000))}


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
