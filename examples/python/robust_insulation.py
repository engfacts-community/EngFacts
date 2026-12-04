#!/usr/bin/env python3
"""Does an insulated pipe lose less than 500 W for every conductivity? All data are invented.

Usage:
    python3 robust_insulation.py            # build, check, print a summary
    python3 robust_insulation.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

K_, DT, R1, R2, PI = inp(0), inp(1), inp(2), inp(3), inp(4)
Q = 2 * PI * K_ * 10 * DT / log(R2 / R1)  # 10 m of pipe (W)


def pipe(k_high=F(4, 100)):
    """Conductivity (W/mK), temperature difference (K), radii (m)."""
    return robust_certificate(formula=Q, inputs=[("k", F(35, 1000), k_high), ("dT", 130, 140),
                                                 ("inner", F(5, 100), F(5, 100)), ("outer", F(110, 1000), F(112, 1000)),
                                                 ("pi", F(31415, 10000), F(31416, 10000))], high=500)


GOOD = {"robust_insulation": pipe()}
BAD = {"robust_insulation_wet": pipe(k_high=F(6, 100))}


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
