#!/usr/bin/env python3
"""Does an investment beat inflation by 1 % for every rate? All data are invented.

Usage:
    python3 robust_real_return.py            # build, check, print a summary
    python3 robust_real_return.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

I, PI_ = inp(0), inp(1)


def bond(infl_high=F(25, 1000)):
    """Interest and inflation as ranges; real return (1 + i) / (1 + π) − 1 at least 1 %."""
    return robust_certificate(formula=(1 + I) / (1 + PI_) - 1, inputs=[("interest", F(4, 100), F(5, 100)),
                                                                       ("inflation", F(2, 100), infl_high)],
                              low=F(1, 100))


GOOD = {"robust_real_return": bond()}
BAD = {"robust_real_return_inflation": bond(infl_high=F(4, 100))}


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
