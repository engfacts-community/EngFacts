#!/usr/bin/env python3
"""Is a compost mix in the right C:N range? All data are invented.

Usage:
    python3 compost.py            # build, check, print a summary
    python3 compost.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, compost_certificate

def mix(browns=50):
    """Greens (C:N 16) and browns (C:N 50); invented fractions and range."""
    return compost_certificate(mass=[100, browns], carbon=[F(40, 100), F(50, 100)],
                               nitrogen=[F(25, 1000), F(1, 100)], low=20, high=40)


GOOD = {"compost": mix()}
BAD = {"compost_wet": mix(browns=0)}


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
