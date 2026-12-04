#!/usr/bin/env python3
"""Does a batch make enough product for every yield? All data are invented.

Usage:
    python3 robust_yield.py            # build, check, print a summary
    python3 robust_yield.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

V, S0, Y = inp(0), inp(1), inp(2)


def batch(y_low=F(45, 100)):
    """Volume (m³), sugar (kg/m³) and yield as ranges; at least 200 kg of product."""
    return robust_certificate(formula=V * S0 * Y, inputs=[("volume", F(98, 10), 10), ("sugar", 50, 55),
                                                          ("yield", y_low, F(5, 10))], low=200)


GOOD = {"robust_yield": batch()}
BAD = {"robust_yield_poor": batch(y_low=F(35, 100))}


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
