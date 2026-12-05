#!/usr/bin/env python3
"""Does a banked turn stay within the load factor limit? All data are invented.

Usage:
    python3 robust_bank_turn.py            # build, check, print a summary
    python3 robust_bank_turn.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

DEG = PI / 180  # degrees to radians (the checker bounds pi to 20 decimals)

BANK = inp(0)
N = 1 / cos(BANK * DEG)  # load factor of a level turn, 1 / cos(bank)
LIMIT = F(25, 10)  # load factor limit of the aircraft (invented)


GOOD = {"robust_bank_turn": robust_certificate(formula=N, inputs=[("bank deg", 0, 61)], high=LIMIT)}
BAD = {"robust_bank_turn_steep": robust_certificate(formula=N, inputs=[("bank deg", 0, 70)],
                                                    high=LIMIT)}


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
