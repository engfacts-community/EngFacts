#!/usr/bin/env python3
"""Check that the Lean code of docs/beginners-guide.md is the one of Tests/Guide.lean, which
`lake test` proves. The header (first comment) of the test file is left out.

Usage: python3 scripts/check_guide.py   (exit status 1 if they differ)
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    guide = (ROOT / "docs" / "beginners-guide.md").read_text(encoding="utf-8")
    test = (ROOT / "Tests" / "Guide.lean").read_text(encoding="utf-8")
    blocks = re.findall(r"^```lean\n(.*?)^```$", guide, re.M | re.S)
    code = test.split("-/\n", 1)[1]
    if blocks != [code]:
        print("guide: the code of docs/beginners-guide.md and Tests/Guide.lean differ")
        return 1
    print("guide: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
