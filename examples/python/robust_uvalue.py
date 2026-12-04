#!/usr/bin/env python3
"""Does a wall meet a U-value limit for every conductivity in its range? All data are invented.

Usage:
    python3 robust_uvalue.py            # build, check, print a summary
    python3 robust_uvalue.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

L1, L2 = inp(0), inp(1)


def wall(insulation=F(12, 100)):
    """Brick 0.2 m and insulation; surface resistances 0.13 and 0.04 (invented values)."""
    u = 1 / (F(13, 100) + F(2, 10) / L1 + insulation / L2 + F(4, 100))
    return robust_certificate(formula=u, inputs=[("brick", F(6, 10), F(8, 10)),
                                                 ("insulation", F(32, 1000), F(40, 1000))], high=F(3, 10))


GOOD = {"robust_uvalue": wall()}
BAD = {"robust_uvalue_thin": wall(insulation=F(10, 100))}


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
