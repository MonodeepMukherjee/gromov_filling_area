"""Checks for scripts/collar_step5.py."""
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import collar_step5 as c5  # noqa: E402


@pytest.mark.parametrize("seed,B", [(20, 0.1), (21, 0.2), (22, 0.35), (23, 0.05)])
def test_remainder_is_of_third_order(seed, B):
    w, bend = c5.random_case(seed)
    r = [abs(a - b) for a, b in (c5.compare(w, bend, e, B) for e in (0.008, 0.002))]
    assert r[1] < r[0] / 30                     # third order gives 64, second order 16


def test_integration_by_parts():
    for s in range(20, 24):
        a, b, size, ends = c5.by_parts(s, 800)
        assert abs(a - b) < 1e-5 * size and ends == 0
