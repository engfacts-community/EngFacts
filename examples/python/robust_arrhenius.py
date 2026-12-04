#!/usr/bin/env python3
"""Is a reaction fast enough for every temperature and activation energy? All data are invented.

Usage:
    python3 robust_arrhenius.py            # build, check, print a summary
    python3 robust_arrhenius.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate

A, EA, T = inp(0), inp(1), inp(2)
RATE = A * exp(-EA / (F(8314, 1000) * T))  # Arrhenius (1/s); gas constant 8.314 J/(mol·K)


def reactor(t_low=370):
    """Prefactor (1/s), activation energy (J/mol), temperature (K); needs at least 0.01 per second."""
    return robust_certificate(formula=RATE, inputs=[("prefactor", 10**8, 2 * 10**8), ("energy", 65000, 70000),
                                                    ("temperature", t_low, 380)], low=F(1, 100))


GOOD = {"robust_arrhenius": reactor()}
BAD = {"robust_arrhenius_cold": reactor(t_low=340)}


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
