#!/usr/bin/env python3
"""Does a small building stay in its budget? All data are invented.

Usage:
    python3 bill.py            # build, check, print a summary
    python3 bill.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, bill_certificate

QUANTITY = [120, F(85, 2), 900]  # m³ of concrete, t of steel, m² of formwork (invented)
PRICE = [140, 1150, 35]  # largest prices per unit (invented)


GOOD = {"bill": bill_certificate(QUANTITY, PRICE, budget=100000)}
BAD = {"bill_over": bill_certificate(QUANTITY, PRICE, budget=90000),
       "bill_price": bill_certificate(QUANTITY, [140, -1150, 35], budget=100000),
       "bill_size": bill_certificate(QUANTITY, PRICE[:2], budget=100000)}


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
