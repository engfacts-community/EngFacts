#!/usr/bin/env python3
"""Is a shield thick enough for every source strength and attenuation? All data are invented.

Usage:
    python3 robust_shield.py            # build, check, print a summary
    python3 robust_shield.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

D0, MU, X = inp(0), inp(1), inp(2)


def shield(x=(10, F(102, 10))):
    """Dose rate without shield (µSv/h), attenuation (1/cm), thickness (cm); at most 5 µSv/h."""
    return robust_certificate(formula=D0 * exp(-MU * X), inputs=[("source", 500, 550), ("attenuation", F(5, 10), F(55, 100)),
                                                                 ("thickness", *x)], high=5)


GOOD = {"robust_shield": shield()}
BAD = {"robust_shield_thin": shield(x=(6, F(62, 10)))}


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
