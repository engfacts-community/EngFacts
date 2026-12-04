#!/usr/bin/env python3
"""Does a control loop overshoot less than 10 % for every damping? All data are invented.

Usage:
    python3 robust_overshoot.py            # build, check, print a summary
    python3 robust_overshoot.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

Z, PI = inp(0), inp(1)
MP = exp(-Z * PI / sqrt(1 - Z ** 2))  # overshoot of a second-order system


def loop(z_low=F(6, 10)):
    """Damping ratio as a range; overshoot at most 10 %. Z appears twice, so the checker splits."""
    return robust_certificate(formula=MP, inputs=[("damping", z_low, F(7, 10)), ("pi", F(31415, 10000), F(31416, 10000))], high=F(1, 10))


GOOD = {"robust_overshoot": loop()}
BAD = {"robust_overshoot_light": loop(z_low=F(5, 10))}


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
