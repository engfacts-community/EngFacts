#!/usr/bin/env python3
"""Lines and theorem counts per EngFacts module (for the README and the paper).

    python3 scripts/module_stats.py          # Markdown table
    python3 scripts/module_stats.py --latex  # rows for docs/paper/engfacts.tex

Theorems are `theorem`/`lemma` declarations, including those with attributes
such as `@[simp]`.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
THM = re.compile(r"^\s*(@\[[^\]]*\]\s*)?(protected |private )?(theorem|lemma) ", re.M)


def stats() -> list[tuple[str, int, int]]:
    rows = []
    for p in sorted((ROOT / "EngFacts").rglob("*.lean")):
        text = p.read_text(encoding="utf-8")
        mod = ".".join(p.relative_to(ROOT / "EngFacts").with_suffix("").parts)
        rows.append((mod, text.count("\n"), len(THM.findall(text))))
    return rows


def main() -> int:
    rows = stats()
    total = (sum(r[1] for r in rows), sum(r[2] for r in rows))
    if "--latex" in sys.argv:
        for mod, lines, thms in rows:
            print(f"{mod} & {lines:,} & {thms} & \\\\".replace(",", "{,}"))
        print(f"Total & {total[0]:,} & {total[1]} & \\\\".replace(",", "{,}"))
    else:
        print("| Module | Lines | Theorems |\n|---|---:|---:|")
        for mod, lines, thms in rows:
            print(f"| `{mod}` | {lines} | {thms} |")
        print(f"| **Total** | {total[0]} | {total[1]} |")
    return 0


if __name__ == "__main__":
    sys.exit(main())
