#!/usr/bin/env python3
"""Does a sterilisation reach 12 log reductions for every temperature? All data are invented.

Usage:
    python3 robust_sterilize.py            # build, check, print a summary
    python3 robust_sterilize.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

T, D121, TEMP = inp(0), inp(1), inp(2)
D = D121 * exp((121 - TEMP) * log(10) / 10)  # D-value at TEMP, z = 10 °C
LOGS = T / D


def cycle(temp=(121, 122)):
    """Hold time (min), D-value at 121 °C (min), temperature (°C); at least 12 log reductions."""
    return robust_certificate(formula=LOGS, inputs=[("time", 15, 16), ("D121", F(2, 10), F(25, 100)),
                                                    ("temperature", *temp)], low=12)


GOOD = {"robust_sterilize": cycle()}
BAD = {"robust_sterilize_cool": cycle(temp=(110, 111))}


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
