#!/usr/bin/env python3
"""Does a ship keep its stability margin for every loading? All data are invented.

Usage:
    python3 robust_ship.py            # build, check, print a summary
    python3 robust_ship.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

KB, I, V, KG = inp(0), inp(1), inp(2), inp(3)
GM = KB + I / V - KG  # metacentric height (m)


def ship(kg_high=F(32, 10)):
    """KB (m), waterplane inertia (m⁴), displaced volume (m³), centre of gravity KG (m); GM ≥ 0.15 m."""
    return robust_certificate(formula=GM, inputs=[("KB", F(18, 10), F(19, 10)), ("inertia", 4000, 4200),
                                                  ("volume", 2400, 2500), ("KG", F(29, 10), kg_high)],
                              low=F(15, 100))


GOOD = {"robust_ship": ship()}
BAD = {"robust_ship_deck_cargo": ship(kg_high=F(34, 10))}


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
