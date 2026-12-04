#!/usr/bin/env python3
"""Does the pressure drop of a pipe stay below the pump head for every flow? All data are invented.

Usage:
    python3 robust_pipe.py            # build, check, print a summary
    python3 robust_pipe.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

FR, D, RHO, V = inp(0), inp(1), inp(2), inp(3)
DP = FR * (100 / D) * RHO * V ** 2 / 2  # Darcy–Weisbach, pipe 100 m long (Pa)


def pipe(v_high=2):
    """Friction factor, diameter (m), density (kg/m³), speed (m/s); pump gives 50 kPa (invented)."""
    return robust_certificate(formula=DP, inputs=[("friction", F(18, 1000), F(22, 1000)),
                                                  ("diameter", F(99, 1000), F(101, 1000)),
                                                  ("density", 995, 1000), ("speed", F(18, 10), v_high)],
                              high=50000)


GOOD = {"robust_pipe": pipe()}
BAD = {"robust_pipe_fast": pipe(v_high=F(25, 10))}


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
