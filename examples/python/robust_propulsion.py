#!/usr/bin/env python3
"""Is the engine strong enough for every hull resistance and speed? All data are invented.

Usage:
    python3 robust_propulsion.py            # build, check, print a summary
    python3 robust_propulsion.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

RHO, CT, S, V = inp(0), inp(1), inp(2), inp(3)


def ship(v_high=F(77, 10)):
    """Water density, resistance coefficient, wetted area (m²), speed (m/s); engine 1.5 MW."""
    return robust_certificate(formula=RHO * CT * S * V ** 3 / 2,
                              inputs=[("density", 1025, 1028), ("coefficient", F(25, 10000), F(3, 1000)),
                                      ("area", 1800, 1850), ("speed", F(75, 10), v_high)], high=1500000)


GOOD = {"robust_propulsion": ship()}
BAD = {"robust_propulsion_fast": ship(v_high=F(85, 10))}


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
