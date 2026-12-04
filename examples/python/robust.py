#!/usr/bin/env python3
"""Is a cracked plate safe for every value of its uncertain inputs? All data are invented.

Usage:
    python3 robust.py            # build, check, print a summary
    python3 robust.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

Y, S, A, PI = inp(0), inp(1), inp(2), inp(3)
K2 = (Y * S) ** 2 * PI * A  # K² = (Y σ)² π a, in MPa²·m


def plate(crack_max=F(3, 1000)):
    """Shape factor, stress (MPa), crack length (m) and π, each as a range (invented)."""
    return robust_certificate(formula=K2, inputs=[("Y", F(110, 100), F(115, 100)), ("stress", 180, 200),
                                                  ("crack", F(2, 1000), crack_max),
                                                  ("pi", F(31415, 10000), F(31416, 10000))],
                              high=50 ** 2)  # toughness 50 MPa·√m, squared


GOOD = {"robust": plate()}
BAD = {"robust_long_crack": plate(crack_max=F(2, 100))}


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
