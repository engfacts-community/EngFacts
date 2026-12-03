#!/usr/bin/env python3
"""Beams and plane frames. All designs are invented. Units: N and mm.

Usage:
    python3 beam_frame.py            # build, check, print a summary
    python3 beam_frame.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, FrameMember, beam_certificate, check, frame_certificate

# A rectangular timber beam, 100 mm wide and 200 mm high.
WIDTH, HEIGHT = 100, 200
INERTIA = F(WIDTH * HEIGHT ** 3, 12)


def beam(support="simple", span=4000, uniform=2, point=1000, stress=10, deflection=None):
    return beam_certificate(support, span=span, uniform=uniform, point=point, modulus=11000,
                            inertia=INERTIA, fibre=F(HEIGHT, 2), stress=stress,
                            deflection=F(span, 250) if deflection is None else deflection)


def portal(wind=10000, weight=60000, bending=60 * 10**6, slope=0):
    """Two columns and a roof beam, loaded at mid span and pushed by the wind."""
    coords = [(0, 0), (0, 4000), (3000, 4000 + slope), (6000, 4000), (6000, 0)]
    bar = lambda u, v: FrameMember(u, v, ea=8 * 10**8, ei=F(8 * 10**12), axial=800000,
                                   shear=200000, bending=bending)
    return frame_certificate(coords, [bar(i, i + 1) for i in range(4)],
                             {1: (wind, 0, 0), 2: (0, -weight, 0)},
                             {0: (True, True, True), 4: (True, True, True)})


def changed(cert, path, value):
    """A copy of a certificate with one entry changed."""
    c = deepcopy(cert)
    at = c
    for k in path[:-1]:
        at = at[k]
    at[path[-1]] = value
    return c


def main() -> int:
    good = {"beam_simple": beam(), "beam_cantilever": beam("cantilever", span=1500),
            "frame_portal": portal(), "frame_gable": portal(slope=1000)}
    zero = {"num": 0, "den": 1}
    bad = {
        "beam_stress": beam(stress=5),
        "beam_deflection": beam(deflection=1),
        "beam_uplift": beam(point=-1000),
        "beam_support": beam("fixed"),
        "frame_strength": portal(bending=20 * 10**6),
        "frame_equilibrium": changed(portal(), ("members", 0, "ms"), zero),
        "frame_bound": changed(portal(), ("members", 0, "bound"), zero),
        "frame_support": changed(portal(), ("supports", 1, "restrained"), [True, True, False]),
        "frame_node": changed(portal(), ("members", 0, "v"), 9),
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
