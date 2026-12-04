#!/usr/bin/env python3
"""Does oxygen reach every cell of a scaffold? All data are invented.

Usage:
    python3 scaffold.py            # build, check, print a summary
    python3 scaffold.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, scaffold_certificate

def slab(thickness=F(2, 1000)):
    """Invented values in mol/m³, mol/(m³·s), m²/s and m."""
    return scaffold_certificate(surface=F(2, 10), consumption=F(1, 10**4),
                                diffusivity=F(2, 10**9), thickness=thickness)


GOOD = {"scaffold": slab()}
BAD = {"scaffold_thick": slab(thickness=F(4, 1000))}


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
