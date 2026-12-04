#!/usr/bin/env python3
"""Is a wing box strong enough in torsion? All data are invented.

Usage:
    python3 torsion_box.py            # build, check, print a summary
    python3 torsion_box.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, torsion_box_certificate

def box(thickness=F(2, 1000)):
    """A small wing box (invented values)."""
    return torsion_box_certificate(torque=20000, area=F(1, 10), thickness=thickness,
                                   allowable=100 * 10**6)


GOOD = {"torsion_box": box()}
BAD = {"torsion_box_thin": box(thickness=F(8, 10000))}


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
