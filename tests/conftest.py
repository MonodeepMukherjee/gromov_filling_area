"""Make scripts/ and src/ importable so tests can use the pipelines directly."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for sub in ("scripts", "src"):
    path = str(ROOT / sub)
    if path not in sys.path:
        sys.path.insert(0, path)


# Several folders under scripts/ have modules with the same name (core, handles, minimise, style).
# Forget them before each test file is imported, so it gets the ones from the folder it adds.
_SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
_NAMES = [p.stem for p in _SCRIPTS.glob("*/*.py")]
_AMBIGUOUS = {n for n in _NAMES if _NAMES.count(n) > 1}


def pytest_collectstart(collector):
    for name in _AMBIGUOUS & set(sys.modules):
        del sys.modules[name]
