#!/usr/bin/env python3
"""Is a shaft strong enough in torsion for every torque and diameter? All data are invented.

Usage:
    python3 robust_shaft.py            # build, check, print a summary
    python3 robust_shaft.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

T, D, PI = inp(0), inp(1), inp(2)
TAU = 16 * T / (PI * D ** 3)  # shear stress (Pa)


def shaft(d=F(40, 1000)):
    """Torque 900 to 1000 N·m, diameter within ±0.1 mm, allowed 100 MPa (invented)."""
    return robust_certificate(formula=TAU, inputs=[("torque", 900, 1000),
                                                   ("diameter", d - F(1, 10000), d + F(1, 10000)),
                                                   ("pi", F(31415, 10000), F(31416, 10000))],
                              high=100 * 10**6)


GOOD = {"robust_shaft": shaft()}
BAD = {"robust_shaft_thin": shaft(d=F(35, 1000))}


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
