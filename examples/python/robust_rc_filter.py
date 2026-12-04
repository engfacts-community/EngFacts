#!/usr/bin/env python3
"""Is a filter cut-off frequency within its band for every part tolerance? All data are invented.

Usage:
    python3 robust_rc_filter.py            # build, check, print a summary
    python3 robust_rc_filter.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

R_, C, PI = inp(0), inp(1), inp(2)


def filt(tol=F(125, 10000)):
    """10 kΩ ± 1 % and 16 nF ± tol; the cut-off 1 / (2π R C) must be 950 to 1050 Hz."""
    return robust_certificate(formula=1 / (2 * PI * R_ * C),
                              inputs=[("R", 9900, 10100), ("C", F(16, 10**9) * (1 - tol), F(16, 10**9) * (1 + tol)), ("pi", F(31415, 10000), F(31416, 10000))],
                              low=950, high=1050)


GOOD = {"robust_rc_filter": filt()}
BAD = {"robust_rc_filter_cheap": filt(tol=F(1, 10))}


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
