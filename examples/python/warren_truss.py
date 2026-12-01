#!/usr/bin/env python3
"""Solve a Warren truss exactly, emit an EngFacts certificate, and check it in Lean.

Usage:  python3 warren_truss.py [PANELS]

Also demonstrates that a tampered certificate is rejected.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import check, solve_exact, to_certificate, warren_truss


def main() -> int:
    panels = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    problem = warren_truss(panels)
    q, r = solve_exact(problem)
    cert = to_certificate(problem, q, r)

    out = Path(__file__).parent / "out"
    out.mkdir(exist_ok=True)
    good = out / f"warren_{panels}.json"
    good.write_text(json.dumps(cert, indent=1))

    tampered = json.loads(json.dumps(cert))
    tampered["elements"][0]["q"] = {"num": cert["elements"][0]["q"]["num"] + 1,
                                    "den": cert["elements"][0]["q"]["den"]}
    bad = out / f"warren_{panels}_tampered.json"
    bad.write_text(json.dumps(tampered, indent=1))

    print(f"Warren truss: {problem.n} nodes, {len(problem.elements)} elements")
    print("force densities q:", [str(x) for x in q])
    print("reactions:", {i: [str(x) for x in row] for i, row in enumerate(r) if any(row)})

    results = check([good, bad])
    for res in results:
        print(("VERIFIED " if res.ok else "REJECTED ") + Path(res.file).name
              + ("" if res.ok else f"  ({res.error})"))
    expected = [True, False]
    return 0 if [x.ok for x in results] == expected else 1


if __name__ == "__main__":
    sys.exit(main())
