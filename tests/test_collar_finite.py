"""Checks for scripts/collar_finite.py."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import collar_finite as cf  # noqa: E402


def test_element_derivatives():
    x, p, th = np.array([0.2, 0.31]), np.array([0.3, -0.1]), np.array([0.4, 1.1])
    h, a = 1e-5, (th, 0.1, 3, 5)
    L = cf.element(x, p, *a)
    X, Y = cf.element(x + h, p, *a), cf.element(x - h, p, *a)
    P, Q = cf.element(x, p + h, *a), cf.element(x, p - h, *a)
    assert np.allclose((X[0] - Y[0]) / 2 / h, L[1]) and np.allclose((P[0] - Q[0]) / 2 / h, L[2])
    assert np.allclose((X[1] - Y[1]) / 2 / h, L[3]) and np.allclose((P[1] - Q[1]) / 2 / h, L[4])
    assert np.allclose((P[2] - Q[2]) / 2 / h, L[5])


def test_round_length_is_pi():
    for b in (0.1, 0.4, 1.0):
        assert cf.shortest(b, 0.0, 2, 4, 0.0) == pytest.approx(math.pi, abs=1e-5)


def test_prediction_at_finite_size():
    assert cf.mean_change(0.3, 0.05, 2, 4) == pytest.approx(cf.predicted(0.3, 2, 4), rel=5e-3)


def test_saved_results():
    d = json.loads((ROOT / "results/collar_area/finite.json").read_text())
    for q in d["rows"]:
        assert q["predicted"] < 0
        assert np.allclose(np.array(q["measured"]) / q["predicted"], 1, atol=0.03)
    bent, straight = d["gauge"]
    assert bent < 1e-6 and straight > 1e-4
