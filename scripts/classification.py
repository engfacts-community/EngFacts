#!/usr/bin/env python3
"""Write docs/classification.md: the fields of docs/classification.json, with the modules of each.

Every model has exactly one field; its group must be the one of its folder (scripts/check_layers.py).

Usage: python3 scripts/classification.py [--check]   (exit status 1 if the page is out of date)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "docs" / "classification.json"
PAGE = ROOT / "docs" / "classification.md"


def render() -> str:
    data = json.loads(DATA.read_text(encoding="utf-8"))
    by_field: dict[str, list[str]] = {}
    for module, code in data["modules"].items():
        by_field.setdefault(code, []).append(module)
    groups, total = data["groups"], sum(len(g["fields"]) for g in data["groups"].values())
    out = ["# Classification", "",
           "Made by `scripts/classification.py`: change `classification.json`, not this page.", "",
           "Englib sorts its models in three levels:", "",
           "1. **division**: engineering (code 40), and a few neighbours;",
           "2. **group**: four digits, one folder each;",
           "3. **field**: six digits, one for each model.", "",
           f"The names and codes come from {data['source']}", "",
           f"[Official page]({data['url']}). A model that fits several fields has the closest one.",
           "", (f"**All {total} fields have a model.** Fields with few models are good places for "
                "your next contribution." if len(by_field) == total else
                f"**{len(by_field)} of {total} fields have a model so far.** "
                "The empty ones are ideas for your next contribution."), "",
           "| Group | Folder | Fields with a model | Models |", "|---|---|---|---|"]
    for code, g in groups.items():
        used = [c for c in g["fields"] if c in by_field]
        out.append(f"| {code} {g['name']} | `Englib/{g['folder']}/` | {len(used)} of "
                   f"{len(g['fields'])} | {sum(len(by_field[c]) for c in used)} |")
    for code, g in groups.items():
        out += ["", f"## {code} {g['name']}", "", "| Field | Models |", "|---|---|"]
        for c, name in g["fields"].items():
            mods = ", ".join(f"`{m}`" for m in by_field.get(c, []))
            out.append(f"| {c} {name} | {mods or '–'} |")
    return "\n".join(out) + "\n"


def main() -> int:
    page = render()
    if "--check" in sys.argv:
        if not PAGE.exists() or PAGE.read_text(encoding="utf-8") != page:
            print("docs/classification.md is stale: run python3 scripts/classification.py")
            return 1
        print("classification: OK")
        return 0
    PAGE.write_text(page, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
