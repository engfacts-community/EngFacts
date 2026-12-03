#!/usr/bin/env python3
"""Solar panels and a battery during a short day. All data are invented.

Usage:
    python3 storage.py            # build, check, print a summary
    python3 storage.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, storage_certificate

DAY = [(0, 2, 1, 0, 1), (6, 2, 0, 4, 0), (8, 3, 0, 4, 0), (3, 3, 0, 0, 0), (0, 4, 0, 0, 4),
       (0, 2, 1, 0, 1)]


def storage(day=DAY, start=3, capacity=10, out=F(9, 10), max_bought=1):
    """Energies in kWh."""
    return storage_certificate(day, into=F(9, 10), out=out, start=start, reserve=1,
                               capacity=capacity, max_charge=4, max_discharge=4,
                               max_bought=max_bought)


GOOD = {"storage": storage()}
BAD = {
    "storage_dark": storage([(0, 2, 1, 0, 0)] + DAY[1:]),
    "storage_empty": storage(start=2),
    "storage_overfull": storage(capacity=8),
    "storage_losses": storage(out=F(1, 2)),
    "storage_bought": storage(max_bought=0),
    "storage_drained": storage(DAY + [(0, 1, 0, 0, 1)]),
}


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
