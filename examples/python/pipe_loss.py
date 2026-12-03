#!/usr/bin/env python3
"""Head loss of a pipe with turbulent flow. The pipe, the tests and the friction are invented.

Usage:
    python3 pipe_loss.py            # build, check, print a summary
    python3 pipe_loss.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, pipe_loss_certificate

TESTS = [{"reynolds": 10**5, "roughness": F(1, 10000)}, {"reynolds": 10**6, "roughness": F(1, 100)}]


def pipe(speed=2, roughness=F(1, 5000), allowed=10, conditions=None):
    """Water in a pipe: 100 m long, 0.2 m wide (metres and seconds)."""
    return pipe_loss_certificate(
        friction=F(4, 100), length=100, diameter=F(1, 5), roughness=roughness, speed=speed,
        viscosity=F(1, 10**6), gravity=F(981, 100), allowed=allowed, tests=TESTS,
        conditions=conditions)


def main() -> int:
    good = {"pipe_loss": pipe()}
    bad = {
        "pipe_loss_allowed": pipe(allowed=4),
        "pipe_loss_fast": pipe(speed=10),
        "pipe_loss_slow": pipe(speed=F(1, 100)),
        "pipe_loss_rough": pipe(roughness=F(1, 100)),
        "pipe_loss_override": pipe(speed=10, conditions={"reynolds": 5 * 10**5}),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
