#!/usr/bin/env python3
"""Bending of a reinforced concrete section. All data are invented.

Usage:
    python3 concrete_section.py            # build, check, print a summary
    python3 concrete_section.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, concrete_section_certificate

def section(steel=1200, moment=200000000, stress=20, ratio=F(4, 5)):
    """300 mm wide, steel 500 mm deep (N, mm)."""
    return concrete_section_certificate(
        width=300, depth=500, steel=steel, yield_stress=435, modulus=200000, stress=stress,
        ratio=ratio, strain=F(7, 2000), moment=moment)


GOOD = {"concrete_section": section()}
BAD = {"concrete_section_moment": section(moment=260000000),
       "concrete_section_steel": section(steel=600),
       "concrete_section_brittle": section(steel=5000),
       "concrete_section_ratio": section(ratio=2)}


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
