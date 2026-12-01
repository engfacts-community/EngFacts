#!/usr/bin/env python3
"""Check the layout and layering of EngFacts (see docs/organization.md).

Layout: every top-level folder of ``EngFacts/`` is either a layer (``Core``,
``Cert``) or a domain registered below with its OECD Fields of Research and
Development (FORD) code. A new domain must be added here, and to the table
in docs/organization.md, before its first module lands.

Layering (on the ``import EngFacts.*`` lines of every module):

* ``Core`` imports ``Core`` only;
* a domain imports ``Core`` and modules of the same domain only (shared
  material moves to ``Core`` when a second domain needs it);
* ``Cert/<path>`` checks modules under ``<path>``: it imports ``Cert.Basic``,
  checkers of the same domain, ``Core`` and any domain;
* nothing outside ``Cert`` imports ``Cert``; ``EngFacts.lean`` is exempt.

Also checks that ``Cert/`` mirrors the source tree: each folder under
``Cert/`` (other than ``Basic``) exists outside ``Cert/``.

Usage: python3 scripts/check_layers.py   (exit status 1 on a violation)
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "EngFacts"

#: Domains: folder -> (FORD code, FORD field). OECD, Frascati Manual 2015, Table 2.2.
DOMAINS = {
    "Civil": ("2.1", "Civil engineering"),
    "Electrical": ("2.2", "Electrical engineering, electronic engineering, information engineering"),
    "Mechanical": ("2.3", "Mechanical engineering"),
    "Chemical": ("2.4", "Chemical engineering"),
    "Materials": ("2.5", "Materials engineering"),
    "Medical": ("2.6", "Medical engineering"),
    "Environmental": ("2.7", "Environmental engineering"),
    "EnvironmentalBiotech": ("2.8", "Environmental biotechnology"),
    "IndustrialBiotech": ("2.9", "Industrial biotechnology"),
    "Nanotechnology": ("2.10", "Nano-technology"),
    "Other": ("2.11", "Other engineering and technologies"),
    "Economics": ("5.2", "Economics and business"),
}
LAYERS = {"Core", "Cert"}

IMPORT = re.compile(r"^import\s+EngFacts\.([\w.]+)", re.M)


def main() -> int:
    errors: list[str] = []
    for d in sorted(p.name for p in LIB.iterdir() if p.is_dir()):
        if d not in DOMAINS and d not in LAYERS:
            errors.append(f"EngFacts/{d}/: unknown top-level folder; register it with its FORD code "
                          "in scripts/check_layers.py and docs/organization.md")
    for f in sorted(LIB.rglob("*.lean")):
        rel = f.relative_to(LIB).with_suffix("").parts
        mod = "EngFacts." + ".".join(rel)
        top = rel[0]
        for imp in IMPORT.findall(f.read_text(encoding="utf-8")):
            it = imp.split(".")[0]
            ok = (
                (top == "Core" and it == "Core")
                or (top in DOMAINS and it in ("Core", top))
                or (top == "Cert" and (it != "Cert" or imp == "Cert.Basic"
                                       or imp.split(".")[1] == rel[1]))
            )
            if not ok:
                errors.append(f"{mod} imports EngFacts.{imp}: not allowed by the layering")
        if top == "Cert" and len(rel) > 2:
            mirror = LIB.joinpath(*rel[1:-1])
            if not mirror.is_dir():
                errors.append(f"{mod}: Cert/ must mirror the source tree, but "
                              f"EngFacts/{'/'.join(rel[1:-1])}/ does not exist")
    for e in errors:
        print(e)
    if not errors:
        print(f"layers: OK ({sum(1 for _ in LIB.rglob('*.lean'))} modules; domains "
              + ", ".join(f"{d} ({DOMAINS[d][0]})" for d in sorted(DOMAINS)
                          if (LIB / d).is_dir()) + ")")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
