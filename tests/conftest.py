"""Make scripts/ and src/ importable so tests can use the pipelines directly."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for sub in ("scripts", "src"):
    path = str(ROOT / sub)
    if path not in sys.path:
        sys.path.insert(0, path)
