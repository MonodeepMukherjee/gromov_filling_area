"""Fast checks of the Dyck's surface group and the round-hole attack (scripts/dyck)."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("numba")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "dyck"))
sys.path.insert(0, str(ROOT / "scripts" / "klein_quartic"))

import dyck_deck as dd  # noqa: E402
import dyck_group as dg  # noqa: E402


def test_fermat_group_and_generators():
    els = dg.fermat_group()
    assert len(els) == 96
    X, Y, Z = dg.find_generators(els)
    assert (dg.order(X), dg.order(Y), dg.order(Z)) == (2, 3, 8)
    assert dg.key(X @ Y @ Z) == dg.key(np.eye(3))


def test_triangle_group_relation():
    x, y, z = dd.triangle_generators()
    assert np.allclose(np.abs(x @ y @ z), np.eye(2))


def test_kernel_is_torsion_free_and_has_expected_count():
    gam, dist, _ = dd.enumerate_gamma(6.0, slack=1.6)
    t = np.abs(np.trace(gam, axis1=1, axis2=2))
    assert t.min() > 2 + 1e-6                          # no elliptic element in Gamma
    # Weyl law: #{g in Gamma : d(0, g0) <= R} ~ (cosh R - 1) / 4 (area 8 pi)
    n = np.sum(dist <= 6.0)
    assert n == pytest.approx((math.cosh(6.0) - 1) / 4, rel=.2)


def test_centre_cost_above_hemisphere():
    from dyck_attack import cost_at_centre, gamma
    a, b = gamma(7.6)
    for r in (.5, .8, 1.1):
        c, _ = cost_at_centre(a, b, r)
        assert c > 1
