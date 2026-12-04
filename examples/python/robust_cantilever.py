#!/usr/bin/env python3
"""Is an AFM cantilever stiffness in spec for every thickness? All data are invented.

Usage:
    python3 robust_cantilever.py            # build, check, print a summary
    python3 robust_cantilever.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

E, W, T, L = inp(0), inp(1), inp(2), inp(3)


def probe(t=(F(19, 10**7), F(21, 10**7))):
    """Silicon stiffness (Pa), width, thickness, length (m); spring constant 3 to 8 N/m."""
    return robust_certificate(formula=E * W * T ** 3 / (4 * L ** 3),
                              inputs=[("E", 169 * 10**9, 170 * 10**9), ("width", F(29, 10**6), F(31, 10**6)),
                                      ("thickness", *t), ("length", F(124, 10**6), F(126, 10**6))], low=3, high=8)


GOOD = {"robust_cantilever": probe()}
BAD = {"robust_cantilever_uneven": probe(t=(F(15, 10**7), F(25, 10**7)))}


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
