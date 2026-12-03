#!/usr/bin/env python3
"""Controller of a mass with a damper and a spring. All data are invented.

Usage:
    python3 pid.py            # build, check, print a summary
    python3 pid.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, pid_certificate

def loop(mass=(1, 2), kp=20, ki=10, kd=5):
    return pid_certificate(mass=mass, damping=F(1, 2), stiffness=2, kp=kp, ki=ki, kd=kd)


GOOD = {"pid": loop()}
BAD = {"pid_unstable": loop(ki=100), "pid_heavy": loop(mass=(1, 20)), "pid_sign": loop(kp=-5),
       "pid_damping": loop(kd=-1), "pid_error": loop(ki=0)}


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
