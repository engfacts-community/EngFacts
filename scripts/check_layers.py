#!/usr/bin/env python3
"""Check the layout and layering of Englib (see docs/organization.md).

Layout: every top-level folder of ``Englib/`` is either a layer (``Core``,
``Cert``) or the folder of a group of docs/classification.json. Every module of
a domain has one field in that file, and the field belongs to its group.

Layering (on the ``import Englib.*`` lines of every module):

* ``Core`` imports ``Core`` only;
* a domain imports ``Core`` and modules of the same domain only (shared
  material moves to ``Core`` when a second domain needs it);
* ``Cert/<path>`` checks modules under ``<path>``: it imports ``Cert.Basic``,
  checkers of the same domain, ``Core`` and any domain; ``Cert.Check`` (the
  command-line checker) imports every checker;
* nothing outside ``Cert`` imports ``Cert``; ``Englib.lean`` is exempt.

Also checks that ``Cert/`` mirrors the source tree: each folder under
``Cert/`` (other than ``Basic``) exists outside ``Cert/``.

Usage: python3 scripts/check_layers.py   (exit status 1 on a violation)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "Englib"

#: Field and modules of each group: docs/classification.json.
CLASSES = json.loads((ROOT / "docs" / "classification.json").read_text(encoding="utf-8"))

#: Domains: folder -> (code, name) of the group.
DOMAINS = {g["folder"]: (code, g["name"]) for code, g in CLASSES["groups"].items()}
LAYERS = {"Core", "Cert"}

IMPORT = re.compile(r"^import\s+Englib\.([\w.]+)", re.M)


def main() -> int:
    errors: list[str] = []
    for d in sorted(p.name for p in LIB.iterdir() if p.is_dir()):
        if d not in DOMAINS and d not in LAYERS:
            errors.append(f"Englib/{d}/: unknown top-level folder; register its group in "
                          "docs/classification.json")
    for f in sorted(LIB.rglob("*.lean")):
        rel = f.relative_to(LIB).with_suffix("").parts
        mod = "Englib." + ".".join(rel)
        top = rel[0]
        for imp in IMPORT.findall(f.read_text(encoding="utf-8")):
            it = imp.split(".")[0]
            ok = (
                (top == "Core" and it == "Core")
                or (top in DOMAINS and it in ("Core", top))
                or (top == "Cert" and (it != "Cert" or imp == "Cert.Basic"
                                       or imp.split(".")[1] == rel[1]))
                or (mod == "Englib.Cert.Check" and it == "Cert")
            )
            if not ok:
                errors.append(f"{mod} imports Englib.{imp}: not allowed by the layering")
        if top == "Cert" and len(rel) > 2:
            mirror = LIB.joinpath(*rel[1:-1])
            if not mirror.is_dir():
                errors.append(f"{mod}: Cert/ must mirror the source tree, but "
                              f"Englib/{'/'.join(rel[1:-1])}/ does not exist")
    modules = {".".join(f.relative_to(LIB).with_suffix("").parts) for f in LIB.rglob("*.lean")}
    for m in sorted(modules):
        if m.split(".")[0] in DOMAINS:
            code = CLASSES["modules"].get(m)
            if code is None:
                errors.append(f"Englib.{m} has no field in docs/classification.json")
            elif (code not in CLASSES["groups"][code[:4]]["fields"]
                  or CLASSES["groups"][code[:4]]["folder"] != m.split(".")[0]):
                errors.append(f"Englib.{m}: field {code} does not belong to its folder")
    for m in sorted(set(CLASSES["modules"]) - modules):
        errors.append(f"docs/classification.json: there is no module Englib.{m}")
    for e in errors:
        print(e)
    if not errors:
        print(f"layers: OK ({sum(1 for _ in LIB.rglob('*.lean'))} modules; domains "
              + ", ".join(f"{d} ({DOMAINS[d][0]})" for d in sorted(DOMAINS)
                          if (LIB / d).is_dir()) + ")")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
