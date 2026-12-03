#!/usr/bin/env python3
"""Two ways to build the same logic circuit. All data are invented.

Usage:
    python3 logic.py            # build, check, print a summary
    python3 logic.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, logic_certificate

# XOR of wires 0 and 1 with four NAND gates, and with five (the textbook formula).
FOUR = ([(0, 1), (0, 2), (1, 2), (3, 4)], [5])
FIVE = ([(0, 0), (1, 1), (0, 3), (2, 1), (4, 5)], [6])

GOOD = {"logic": logic_certificate(2, FOUR, FIVE)}
BAD = {
    "logic_different": logic_certificate(2, FOUR, ([(0, 1)], [2])),
    "logic_outputs": logic_certificate(2, FOUR, (FIVE[0], [6, 6])),
    "logic_loop": logic_certificate(2, FOUR, ([(0, 3), (2, 1)], [3])),
    "logic_wire": logic_certificate(2, FOUR, (FIVE[0], [9])),
    "logic_empty": logic_certificate(2, (FOUR[0], []), (FIVE[0], [])),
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
