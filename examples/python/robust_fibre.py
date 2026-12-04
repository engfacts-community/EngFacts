#!/usr/bin/env python3
"""Does enough light reach the end of a fibre for every loss? All data are invented.

Usage:
    python3 robust_fibre.py            # build, check, print a summary
    python3 robust_fibre.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

P0, A, L = inp(0), inp(1), inp(2)
P = P0 * exp(-A * L * log(10) / 10)  # power after loss in dB (mW)


def link(l_high=82):
    """Launch power (mW), loss (dB/km), length (km); the receiver needs 0.005 mW."""
    return robust_certificate(formula=P, inputs=[("power", F(9, 10), F(11, 10)), ("loss", F(2, 10), F(25, 100)),
                                                 ("length", 80, l_high)], low=F(5, 1000))


GOOD = {"robust_fibre": link()}
BAD = {"robust_fibre_long": link(l_high=120)}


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
