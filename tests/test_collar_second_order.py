"""Checks for scripts/collar_second_order.py."""
import json
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import collar_second_order as cs  # noqa: E402


@pytest.mark.parametrize("m", [4, 5, 9])
def test_family_changes_no_semicircle_at_first_order(m):
    assert np.abs(cs.forms(0.6, m)[0]).max() < 1e-5


def test_matches_hill_equation_near_the_rim():
    # K = phi'^2 + S(phi)/2 on the rim gives mean K = 1 - e^2/6 for g = s^2 cos 4 theta,
    # so the cost is (r^3/36) / (r^5/10)
    K, G, _ = cs.cost_matrix(0.05, 4)
    assert K[0, 0] / G[0, 0] * 0.05 ** 2 == pytest.approx(10 / 36, rel=2e-3)


def test_bending_beats_averaging_loss_near_the_rim():
    for m in (4, 5, 8):
        for b in (0.02, 0.05):
            _, loss, gain = cs.forms(b, m)
            assert loss[0, 0] < 0.05 * gain[0, 0]


def test_all_costs_positive():
    res = json.loads((ROOT / "results/collar_area/second_order.json").read_text())
    assert len(res["rows"]) == 119 and res["refinement"] < 1e-3
    assert min(q["lowest"] for q in res["rows"]) > 0
    assert min(min(q["single"]) for q in res["rows"]) > 0
