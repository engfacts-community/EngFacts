#!/usr/bin/env python3
"""Does a stirred tank reactor reach its conversion for every rate and residence time? All data are invented.

Usage:
    python3 robust_reactor.py            # build, check, print a summary
    python3 robust_reactor.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

K_, TAU = inp(0), inp(1)
X = 1 - 1 / (1 + K_ * TAU)  # first-order reaction in a stirred tank


def tank(tau=(40, 50)):
    """Rate constant 0.08 to 0.10 per minute, residence time in minutes; at least 75 % converted."""
    return robust_certificate(formula=X, inputs=[("rate", F(8, 100), F(1, 10)), ("residence", *tau)],
                              low=F(75, 100))


GOOD = {"robust_reactor": tank()}
BAD = {"robust_reactor_short": tank(tau=(20, 25))}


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
