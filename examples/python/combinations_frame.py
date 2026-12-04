#!/usr/bin/env python3
"""Does a fuselage frame hold under every mix of pressure, manoeuvre and gust? All data are invented.

Usage:
    python3 combinations_frame.py            # build, check, print a summary
    python3 combinations_frame.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, combinations_certificate

# Points: bending at two frame sections (kN·m). Actions: cabin pressure, manoeuvre, gust.
EFFECTS = [[120, 80, 60], [-40, 90, 70]]
LOW = [1, 0, 0]
HIGH = [F(15, 10), F(15, 10), F(15, 10)]  # factor ranges: inputs, from the rules followed


GOOD = {"combinations_frame": combinations_certificate(effects=EFFECTS, low=LOW, high=HIGH, capacity=[450, 280])}
BAD = {"combinations_frame_weak": combinations_certificate(effects=EFFECTS, low=LOW, high=HIGH,
                                                            capacity=[350, 280])}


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
