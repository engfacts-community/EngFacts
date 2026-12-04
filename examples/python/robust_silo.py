#!/usr/bin/env python3
"""Does a silo wall carry the grain pressure for every friction and density? All data are invented.

Usage:
    python3 robust_silo.py            # build, check, print a summary
    python3 robust_silo.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

GAM, D, MU, K_ = inp(0), inp(1), inp(2), inp(3)
P = GAM * D / (4 * MU * K_)  # Janssen pressure deep in the silo (kPa)


def silo(mu_low=F(35, 100)):
    """Grain weight density (kN/m³), diameter (m), wall friction and pressure ratio; wall rated 90 kPa."""
    return robust_certificate(formula=P, inputs=[("density", 8, 9), ("diameter", 6, 6),
                                                 ("friction", mu_low, F(45, 100)), ("ratio", F(45, 100), F(55, 100))],
                              high=90)


GOOD = {"robust_silo": silo()}
BAD = {"robust_silo_smooth": silo(mu_low=F(2, 10))}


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
