#!/usr/bin/env python3
"""Has a radioactive source decayed enough for every half-life in its range? All data are invented.

Usage:
    python3 robust_decay.py            # build, check, print a summary
    python3 robust_decay.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate

A0, T, HALF = inp(0), inp(1), inp(2)
ACT = A0 * exp(-log(2) * T / HALF)  # activity after the time T (GBq)


def store(t_low=60):
    """Start activity (GBq), storage time and half-life (days) as ranges; release below 1 GBq."""
    return robust_certificate(formula=ACT, inputs=[("activity", 95, 100), ("time", t_low, 62),
                                                   ("half-life", 8, F(81, 10))], high=1)


GOOD = {"robust_decay": store()}
BAD = {"robust_decay_early": store(t_low=40)}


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
