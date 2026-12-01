#!/usr/bin/env python3
"""Certify a truss design: equilibrium, member strength and Euler buckling.

A 4-panel Warren truss (panels 2 m, height 1 m) carries 50 kN at every top
node. Members are S235 steel circular hollow sections:

* chords: CHS 88.9 × 5   (A = 1318 mm², I = 1.160 × 10⁶ mm⁴)
* diagonals: CHS 60.3 × 4 (A = 707 mm²,  I = 0.282 × 10⁶ mm⁴)

with allowable stress 235 / 1.1 MPa, E = 210 GPa and a safety factor γ = 2 on
the Euler load. ``design_certificate`` (untrusted Python) solves the
equilibrium exactly and attaches the member properties; Lean checks
equilibrium and, for every member,

    |N| ≤ A σ_allow          and, in compression,   |N| ≤ π² E I / (γ L²),

proving the real statements (with √ and π) from exact rational checks.

Two variants must be rejected: the same truss with γ = 3 (a diagonal then
fails the buckling check) and with an undersized top chord (strength).

Scope: pin-ended members, elastic (Euler) buckling only. See DISCLAIMER.md;
this is not a design-code check.

Usage:
    python3 truss_design.py            # build, check, print a summary
    python3 truss_design.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import (ENGFACTS_HOME, Member, check, design_certificate, member_utilisation,
                           solve_exact, warren_truss)

SIGMA = F(235_000_000) / F(11, 10)          # Pa
E = F(210_000_000_000)                      # Pa
CHORD = Member(F(1318, 10**6), SIGMA, E, F(1160, 10**9))      # CHS 88.9 x 5
DIAGONAL = Member(F(707, 10**6), SIGMA, E, F(282, 10**9))     # CHS 60.3 x 4
SMALL = Member(F(707, 10**6), SIGMA, E, F(282, 10**9))        # CHS 60.3 x 4 as a chord


def members(truss, top_chord: Member = CHORD) -> list[Member]:
    panels = (truss.n - 1) // 2
    out = []
    for u, v in truss.elements:
        top = u > panels and v > panels
        bottom = u <= panels and v <= panels
        out.append(top_chord if top else CHORD if bottom else DIAGONAL)
    return out


def main() -> int:
    truss = warren_truss(4, load=-50_000)
    q, r = solve_exact(truss)
    designs = {
        "warren4_steel": (members(truss), F(2)),
    }
    bad_designs = {
        "buckling_factor3": (members(truss), F(3)),
        "undersized_top_chord": (members(truss, SMALL), F(2)),
    }
    certs = {k: design_certificate(truss, m, g, q, r) for k, (m, g) in designs.items()}
    bad = {k: design_certificate(truss, m, g, q, r) for k, (m, g) in bad_designs.items()}
    for name, (m, g) in {**designs, **bad_designs}.items():
        util = member_utilisation(truss, q, m, g)
        worst_s = max(range(len(util)), key=lambda j: util[j][0])
        worst_b = max(range(len(util)), key=lambda j: util[j][1])
        print(f"{name:22s} max strength utilisation {util[worst_s][0]:.2f} (member {worst_s}), "
              f"max buckling utilisation {util[worst_b][1]:.2f} (member {worst_b})")
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        print(f"{name:36s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_design_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_design_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
