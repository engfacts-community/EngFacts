#!/usr/bin/env python3
"""Does a defibrillator deliver an energy within its window? All data are invented.

Usage:
    python3 robust_defibrillator.py            # build, check, print a summary
    python3 robust_defibrillator.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

C, V = inp(0), inp(1)


def device(v=(1550, 1600)):
    """Capacitance (F) and charge voltage (V); energy C V² / 2 must be 35 to 45 J (invented)."""
    return robust_certificate(formula=C * V ** 2 / 2, inputs=[("capacitance", F(30, 10**6), F(32, 10**6)),
                                                              ("voltage", *v)], low=35, high=45)


GOOD = {"robust_defibrillator": device()}
BAD = {"robust_defibrillator_overcharge": device(v=(1700, 1800))}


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
