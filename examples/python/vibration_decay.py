#!/usr/bin/env python3
"""Certify how fast free vibrations die out.

For the machine foundation and the three-storey shear frame of
``vibration.py`` with stiffness-proportional damping ``C = β K``,
``vibration_decay_certificate`` writes ``M ẍ + C ẋ + K x = 0`` as
``ż = A z`` (``z = (x, ẋ)``, ``A = [[0, I], [−M⁻¹K, −M⁻¹C]]``, ``M⁻¹`` exact) and
produces a continuous-time Lyapunov certificate for ``A``. Lean proves that
every displacement and velocity of every free vibration obeys
``x_i(t)² ≤ e^{−2αt} V(z(0)) / ε``: the motion decays at least like ``e^{−αt}``.

The undamped frame (``C = 0``) does not decay and gets no certificate; a
certificate reused for a stiffer structure is rejected.

The Lyapunov equation is weighted by the mechanical energy
(``Q = blockdiag(K, M)``) and ``α`` is the largest value certifiable for that
``P`` (bisection with exact factorisations); the certified rates are within a
few percent of the true decay rate of the slowest mode.

Usage:
    python3 vibration_decay.py            # build, check, print a summary
    python3 vibration_decay.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, vibration_decay_certificate
from vibration import SYSTEMS


def damped(name: str, beta: F) -> tuple[list[list[F]], list[list[F]], list[list[F]]]:
    M, K = SYSTEMS[name]
    return M, [[beta * k for k in row] for row in K], K


CASES = {"machine_foundation": damped("machine_foundation", F(1, 1500)),
         "shear_frame3": damped("shear_frame3", F(1, 500))}


def main() -> int:
    certs = {}
    for name, (M, C, K) in CASES.items():
        certs[name] = c = vibration_decay_certificate(M, C, K)
        alpha = F(c["alpha"]["num"], c["alpha"]["den"])
        print(f"{name:20s} certified decay rate α = {float(alpha):.3e} 1/s "
              f"(amplitude bound halves every {math.log(2) / float(alpha):.0f} s)")
    M, _, K = CASES["shear_frame3"]
    try:
        vibration_decay_certificate(M, [[F(0)] * len(M) for _ in M], K)
        print("undamped frame: UNEXPECTED certificate")
        return 1
    except ValueError as e:
        print(f"{'undamped frame':20s} no certificate: {e}")
    bad = {}
    c = copy.deepcopy(certs["machine_foundation"])
    c["K"][0][0]["num"] *= 2                           # a stiffer foundation
    bad["wrong_structure"] = c
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_decay_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_decay_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
