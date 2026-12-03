#!/usr/bin/env python3
"""Shortest plan of a small project. All data are invented.

Usage:
    python3 schedule.py            # build, check, print a summary
    python3 schedule.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, schedule_certificate

DAYS = [3, 5, 2, 4, 1]
BEFORE = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]

GOOD = {"schedule": schedule_certificate(DAYS, BEFORE)}
BAD = {
    "schedule_early": schedule_certificate(DAYS, BEFORE, start=[0, 2, 3, 8, 12]),
    "schedule_slow": schedule_certificate(DAYS, BEFORE, start=[0, 3, 3, 8, 13], finish=14),
    "schedule_finish": schedule_certificate(DAYS, BEFORE, finish=12),
    "schedule_chain": schedule_certificate(DAYS, BEFORE, critical=[0, 3, 4]),
    "schedule_task": schedule_certificate(DAYS, BEFORE, critical=[0, 9]),
    "schedule_loop": schedule_certificate(DAYS, BEFORE + [(4, 0)]),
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
