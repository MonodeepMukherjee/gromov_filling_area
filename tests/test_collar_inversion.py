"""Checks for scripts/collar_inversion.py."""
import json
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import collar_inversion as ci  # noqa: E402


@pytest.mark.parametrize("m", [0, 1, 2, 5, 8])
def test_formula_solves_the_equation(m):
    G, ks = ci.test_function(m, m % 2 == 1, seed=5)
    for k in ks:
        assert abs(ci.quad(lambda y: G(y) * y ** k, 0, 1)) < 1e-10
    assert max(ci.residual(G, m, x * ci.X) for x in (0.1, 0.5, 0.95)) < 1e-10


def test_orthogonality_is_needed():
    assert ci.residual(np.polynomial.Polynomial([0.3, 0.2, 0.5]), 4, 0.05 * ci.X) > 1e-2


def test_rim_condition_is_needed_for_odd_m():
    rows = {(q["m"], q["rim_zero"]): q["largest"] for q in
            json.loads((ROOT / "results/collar_area/inversion.json").read_text())["rows"]}
    for m in (1, 3, 5, 9):
        assert rows[m, False] > 1e3 and rows[m, True] < 1
    for m in (2, 4, 8):
        assert rows[m, False] < 1


def test_symmetric_estimate_has_no_logarithm():
    assert ci.symmetric_constant(100, seed=2) < 0.1
