#!/usr/bin/env python3
"""Certify that trusses can (or cannot) carry every load.

For each truss, ``stability_certificate`` does an exact rank analysis of the
statics matrix ``S = [A | E]`` in Python and emits **one** certificate:

* a right inverse ``G`` (``S G = I``): the truss carries every nodal load;
  if also ``G S = I`` it is statically determinate;
* a mechanism ``u`` (zero at supports, no member stretches): some load
  cannot be carried.

Lean then checks the certificate exactly. The Python code is untrusted.

When the truss can be assembled node by node, each node held by ``d``
independent supports or members to earlier nodes (Henneberg's construction,
the method of joints in reverse), ``assembly_certificate`` gives a much
smaller certificate: the sequence only, with no matrix at all.

The last example passes Maxwell's count ``m + r >= d n`` and is still a
mechanism: the count is necessary, not sufficient.

Usage:
    python3 truss_stability.py            # build, check, print a summary
    python3 truss_stability.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import (ENGFACTS_HOME, TrussProblem, assembly_certificate, check,
                           stability_certificate, warren_truss)


def zeros(n: int, d: int = 2) -> list[list[F]]:
    return [[F(0)] * d for _ in range(n)]


def triangle() -> TrussProblem:
    coords = [[F(0), F(0)], [F(2), F(0)], [F(1), F(1)]]
    return TrussProblem(coords, [(0, 2), (1, 2), (0, 1)], zeros(3),
                        [(0, [True, True]), (1, [False, True])])


def warren_two_pins(panels: int) -> TrussProblem:
    """Warren truss pinned at both ends: stable, one redundant reaction."""
    p = warren_truss(panels)
    p.supports = [(0, [True, True]), (panels, [True, True])]
    return p


def square_two_pins() -> TrussProblem:
    """Unit square, four bars, pinned at both bottom nodes.

    m + r = 4 + 4 = 8 = 2 n, so Maxwell's count holds, but the top can sway:
    a four-bar linkage (and the bottom bar is redundant)."""
    coords = [[F(0), F(0)], [F(1), F(0)], [F(1), F(1)], [F(0), F(1)]]
    return TrussProblem(coords, [(0, 1), (1, 2), (2, 3), (3, 0)], zeros(4),
                        [(0, [True, True]), (1, [True, True])])


def tetrahedron_3d() -> TrussProblem:
    """A tetrahedron of six bars held by six roller directions spread over
    four nodes: no node can be placed from the ground, so the assembly is
    relative to the six rigid motions of space."""
    coords = [[F(0), F(0), F(0)], [F(2), F(0), F(0)], [F(0), F(2), F(0)], [F(0), F(0), F(2)]]
    elements = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    supports = [(0, [True, True, False]), (1, [False, True, True]),
                (2, [False, False, True]), (3, [True, False, False])]
    return TrussProblem(coords, elements, zeros(4, 3), supports)


EXAMPLES = {
    "triangle": triangle(),
    "warren4": warren_truss(4),
    "warren3_two_pins": warren_two_pins(3),
    "square_two_pins": square_two_pins(),
    "tetrahedron_3d": tetrahedron_3d(),
}


def tampered(certs: dict[str, dict]) -> dict[str, dict]:
    """Wrong certificates the checker must reject."""
    bad = {}
    c = copy.deepcopy(certs["triangle"])
    c["rightInverse"][0][0]["num"] += 1
    bad["wrong_inverse"] = c
    c = copy.deepcopy(certs["square_two_pins"])
    c["mechanism"][2] = [{"num": 1, "den": 1}, {"num": 1, "den": 1}]  # stretches bars
    bad["fake_mechanism"] = c
    c = copy.deepcopy(certs["square_two_pins"])
    c["mechanism"][0] = [{"num": 1, "den": 1}, {"num": 0, "den": 1}]  # moves a pin
    bad["mechanism_moves_support"] = c
    c = copy.deepcopy(certs["assembly_warren4"])
    c["assembly"][0], c["assembly"][-1] = c["assembly"][-1], c["assembly"][0]
    bad["assembly_wrong_order"] = c
    c = copy.deepcopy(certs["assembly_warren4"])
    c["supports"][1]["restrained"] = [True, False]  # roller slides vertically
    bad["assembly_supports_allow_rotation"] = c
    return bad


def main() -> int:
    certs = {name: stability_certificate(p) for name, p in EXAMPLES.items()}
    for name, p in EXAMPLES.items():
        a = assembly_certificate(p)
        if a is not None:
            certs[f"assembly_{name}"] = a
    bad = tampered(certs)
    for name, p in EXAMPLES.items():
        m, r, dn = len(p.elements), len(set(p.restrained_dofs())), p.dim * p.n
        kind = "rightInverse" if "rightInverse" in certs[name] else "mechanism"
        asm = "and an assembly" if f"assembly_{name}" in certs else "(no assembly)"
        print(f"{name:18s} m + r = {m} + {r} = {m + r:2d}, d n = {dn:2d}  -> Python claims {kind} {asm}")
    for name in ("warren4",):
        size = lambda key: len(json.dumps(certs[key]))
        print(f"\ncertificate size for {name}: rightInverse {size(name)} bytes, "
              f"assembly {size('assembly_' + name)} bytes")
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(tampered) {k}" for k in bad]
    print()
    all_as_expected = True
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        status = res.verdict if res.ok else f"REJECTED: {res.error}"
        print(f"{name:36s} {status}")
        all_as_expected &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_stability_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_stability_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if all_as_expected else "\nUNEXPECTED RESULT")
    return 0 if all_as_expected else 1


if __name__ == "__main__":
    sys.exit(main())
