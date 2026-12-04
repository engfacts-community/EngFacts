#!/usr/bin/env python3
"""Is a project worth it for every rate and cash flow in their ranges? All data are invented.

Usage:
    python3 robust_npv.py            # build, check, print a summary
    python3 robust_npv.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

R_, C = inp(0), inp(1)
NPV = -1000 + C / (1 + R_) + C / (1 + R_) ** 2 + C / (1 + R_) ** 3


def project(cash_low=400):
    """Investment 1000, three yearly returns (invented values)."""
    return robust_certificate(formula=NPV, inputs=[("rate", F(5, 100), F(8, 100)), ("cash", cash_low, 450)],
                              low=0)


GOOD = {"robust_npv": project()}
BAD = {"robust_npv_loss": project(cash_low=380)}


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
