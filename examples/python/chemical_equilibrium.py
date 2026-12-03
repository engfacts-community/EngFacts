#!/usr/bin/env python3
"""Where a chemical reaction stops. All data are invented.

Usage:
    python3 chemical_equilibrium.py            # build, check, print a summary
    python3 chemical_equilibrium.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, chemical_equilibrium_certificate

# N2 + 3 H2 = 2 NH3, with an invented equilibrium constant.
START, IN, OUT = [1, 3, 0], [1, 3, 0], [0, 0, 2]


def reaction(constant=F(1, 2), bracket=None, out=OUT):
    return chemical_equilibrium_certificate(START, IN, out, constant=constant, bracket=bracket)


GOOD = {"chemical_equilibrium": reaction()}
BAD = {"chemical_equilibrium_low": reaction(bracket=(0, F(1, 10))),
       "chemical_equilibrium_high": reaction(bracket=(F(9, 10), 1)),
       "chemical_equilibrium_negative": reaction(bracket=(0, 2)),
       "chemical_equilibrium_constant": reaction(constant=-1, bracket=(0, 1)),
       "chemical_equilibrium_both": reaction(bracket=(0, F(1, 2)), out=[1, 0, 2])}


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
