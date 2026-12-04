#!/usr/bin/env python3
"""Does a new site stay within a runoff limit? All data are invented.

Usage:
    python3 runoff.py            # build, check, print a summary
    python3 runoff.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, runoff_certificate

def site(lawn=500):
    """Roof, paving and lawn (invented coefficients, areas in m² and limit)."""
    return runoff_certificate(coefficient=[F(9, 10), F(85, 100), F(2, 10)],
                              area=[300, 200, lawn], limit=F(6, 10))


GOOD = {"runoff": site()}
BAD = {"runoff_over": site(lawn=100)}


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
