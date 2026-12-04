#!/usr/bin/env python3
"""Does a radio link receive enough power for every distance and gain? All data are invented.

Usage:
    python3 robust_link.py            # build, check, print a summary
    python3 robust_link.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

PT, GT, GR, D, PI = inp(0), inp(1), inp(2), inp(3), inp(4)
PR = PT * GT * GR * (F(125, 1000) / (4 * PI * D)) ** 2  # free space, wavelength 0.125 m


def link(d_max=1000):
    """Power in W, gains as ratios, distance in m; the receiver needs 1e-11 W (invented)."""
    return robust_certificate(formula=PR, inputs=[("power", F(9, 10), F(11, 10)), ("gain tx", 10, 12),
                                                  ("gain rx", 10, 12), ("distance", 900, d_max), ("pi", F(31415, 10000), F(31416, 10000))],
                              low=F(1, 10**11))


GOOD = {"robust_link": link()}
BAD = {"robust_link_far": link(d_max=50000)}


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
