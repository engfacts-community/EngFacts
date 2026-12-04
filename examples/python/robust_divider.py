#!/usr/bin/env python3
"""Does a voltage divider stay in the input range for every resistor tolerance? All data are invented.

Usage:
    python3 robust_divider.py            # build, check, print a summary
    python3 robust_divider.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

VIN, R1, R2 = inp(0), inp(1), inp(2)
VOUT = VIN / (1 + R1 / R2)  # each input appears once, so the range is exact


def divider(tol=F(1, 100)):
    """10 kΩ over 5 kΩ from 5 V; the converter accepts 1.6 to 1.75 V."""
    return robust_certificate(formula=VOUT, inputs=[("supply", F(495, 100), F(505, 100)),
                                                    ("R1", 10000 * (1 - tol), 10000 * (1 + tol)),
                                                    ("R2", 5000 * (1 - tol), 5000 * (1 + tol))],
                              low=F(16, 10), high=F(175, 100))


GOOD = {"robust_divider": divider()}
BAD = {"robust_divider_5pc": divider(tol=F(5, 100))}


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
