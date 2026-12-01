#!/usr/bin/env python3
"""Certify global equilibrium of a 3D frame load combination.

A column (base at the origin, height 3 m) carries a cantilever beam (2 m
along y) at its top; units N and mm. Loads: a horizontal force and a vertical
force at the top of the column, a torque, and a uniform load on the beam,
entered through its resultant at the beam midpoint. The fixed base reacts
with a force and a moment.

* exact reactions (statics by hand): balanced with tolerance 0;
* reactions as a finite element solver returns them (float rounding): the
  certificate carries the residual as its tolerance;
* a certificate that forgets the moment reaction is rejected.

Lean proves, for the certified system, moment balance about **any** point,
with the propagated tolerance.

Usage:
    python3 equilibrium.py            # build, check, print a summary
    python3 equilibrium.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, equilibrium_residuals, static_equilibrium_certificate

TOP = (0, 0, 3000)
APPLIED = [
    (TOP, (10_000, 0, -50_000), (0, 0, 2_000_000)),                 # wind, gravity, torque
    ((0, 1000, 3000), (0, 0, -2 * 2000), (0, 0, 0)),                 # q = 2 N/mm over 2000 mm
]


def exact_reactions():
    F_, M_ = equilibrium_residuals(APPLIED)
    return [((0, 0, 0), tuple(-x for x in F_), tuple(-x for x in M_))]


def solver_reactions():
    """The exact reactions perturbed like a floating-point solver output."""
    (p, f, m), = exact_reactions()
    return [(p, tuple(float(x) * (1 + 3e-13) for x in f), tuple(float(x) * (1 - 2e-13) for x in m))]


def main() -> int:
    certs = {
        "frame_exact": static_equilibrium_certificate(APPLIED, exact_reactions()),
        "frame_solver": static_equilibrium_certificate(APPLIED, solver_reactions()),
    }
    for name, c in certs.items():
        tf = F(c["forceTolerance"]["num"], c["forceTolerance"]["den"])
        tm = F(c["momentTolerance"]["num"], c["momentTolerance"]["den"])
        print(f"{name:14s} tolerances τ_F = {float(tf):.1e} N, τ_M = {float(tm):.1e} N·mm")
    bad = {}
    c = copy.deepcopy(certs["frame_exact"])
    c["reactions"][0]["moment"] = [{"num": 0, "den": 1}] * 3
    bad["missing_moment"] = c
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        print(f"{name:30s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_equilibrium_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_equilibrium_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
