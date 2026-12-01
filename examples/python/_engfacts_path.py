"""Make the in-repository producer library importable from the examples.

The library is the installable package in ``python/engfacts_cert`` (see
``python/README.md``). When it is installed (``pip install ./python``), this
module does nothing harmful: the repository copy is simply found first.
"""

import sys
from pathlib import Path

_PYTHON = Path(__file__).resolve().parents[2] / "python"
if str(_PYTHON) not in sys.path:
    sys.path.insert(0, str(_PYTHON))
