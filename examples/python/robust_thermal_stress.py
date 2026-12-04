#!/usr/bin/env python3
"""Does a restrained bar stay below yield for every temperature rise? All data are invented.

Usage:
    python3 robust_thermal_stress.py            # build, check, print a summary
    python3 robust_thermal_stress.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

E, A, DT = inp(0), inp(1), inp(2)


def bar(dt_high=90):
    """Stiffness (MPa), expansion (1/K), temperature rise (K); yield 250 MPa (an input)."""
    return robust_certificate(formula=E * A * DT, inputs=[("E", 200000, 210000),
                                                          ("expansion", F(115, 10**7), F(125, 10**7)),
                                                          ("rise", 80, dt_high)], high=250)


GOOD = {"robust_thermal_stress": bar()}
BAD = {"robust_thermal_stress_hot": bar(dt_high=110)}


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
