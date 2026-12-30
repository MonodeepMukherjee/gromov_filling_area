"""Checks for scripts/collar_uniform.py."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.linalg import eigh

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import collar_second_order as cs  # noqa: E402
import collar_uniform as cu  # noqa: E402


@pytest.mark.parametrize("m,b", [(4, 0.1), (5, 0.4), (8, 0.3), (11, 0.6)])
def test_criterion_is_a_valid_upper_bound_for_the_finite_element_value(m, b):
    """loss - gain <= -(pi/4) (1+B^2)^(-3/2) * criterion, for phi = (B x)^k."""
    B = math.tan(b)
    _, loss, gain = cs.forms(b, m, 4000)
    t = np.linspace(0, 2 * math.pi, 64 * m, endpoint=False)
    ls = np.arange((m - 3) % 2, m - 2, 2)
    basis = np.array([np.cos(l * t) if l % 2 == 0 else np.sin(l * t) for l in ls])
    q = cu.criterion(cu.grams(m), B)
    for i, k in enumerate(range(2 + m % 2, m, 2)):
        c = np.linalg.lstsq(basis.T, B ** k * k * np.sin(t) ** (k - 1), rcond=None)[0]
        bound = -math.pi / 4 * (1 + B * B) ** -1.5 * (c @ q @ c)
        assert loss[i, i] - gain[i, i] <= bound + 1e-4 * abs(bound)


def test_norms_against_quadrature():
    m = 6
    A, G, Y, n = cu.modes(m)
    x, w = np.polynomial.legendre.leggauss(200)
    t, w = (x + 1) * math.pi / 2, w * math.pi / 2
    val = lambda X: X @ np.exp(1j * np.outer(n, t))                  # noqa: E731
    q = cu.grams(m)
    for X, W, k in ((G, G, "G"), (G, A, "GA"), (G, Y, "GY"), (A, Y, "AY")):
        M = ((val(X) * w) @ val(W).conj().T).real
        assert np.allclose((M + M.T) / 2, math.pi * q[k])


def test_constants_of_the_proof():
    rows = json.loads((ROOT / "results/collar_area/uniform.json").read_text())
    for r in rows:
        assert all(r["constants"][k] < v for k, v in cu.BOUND.items())
        assert r["constants"]["GG"] < 0.095 and r["reach"] > math.atan(0.12)


def test_positive_at_the_proved_depth():
    for m in range(3, 60):
        q = cu.grams(m)
        for B in (0.01, 0.06, 0.12):
            assert eigh(cu.criterion(q, B), q["G"], eigvals_only=True)[0] > 0
