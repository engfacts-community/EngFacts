#!/usr/bin/env python3
"""Is the Debye length short enough for a sensor for every salt level? All data are invented.

Usage:
    python3 robust_debye.py            # build, check, print a summary
    python3 robust_debye.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

I = inp(0)


def buffer(i_low=F(1, 100)):
    """Ionic strength (mol/L); Debye length about 0.304 / √I nm in water at 25 °C; at most 5 nm."""
    return robust_certificate(formula=F(304, 1000) / sqrt(I), inputs=[("ionic strength", i_low, F(15, 1000))], high=5)


GOOD = {"robust_debye": buffer()}
BAD = {"robust_debye_dilute": buffer(i_low=F(2, 1000))}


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
