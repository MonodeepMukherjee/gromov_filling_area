"""Fast checks of the Bolza attack (scripts/bolza)."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("numba")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "bolza"))
sys.path.insert(0, str(ROOT / "scripts" / "klein_quartic"))

import bolza_attack as ba  # noqa: E402
import octagon as oc  # noqa: E402
from round_hole import _many  # noqa: E402


def test_gluings_and_systole():
    assert [oc.genus(oc.GLUE[k]) for k in ("sphere", "torus", "bolza")] == [0, 1, 2]
    e = oc.deck(oc.GLUE["bolza"], 6)
    t = np.abs(np.trace(e, axis1=1, axis2=2)).real / 2
    assert 2 * math.acosh(t.min()) == pytest.approx(2 * math.acosh(1 + math.sqrt(2)), abs=1e-9)


def test_weierstrass_density_two_ways():
    lam, B = ba.centre_data()
    assert B == pytest.approx(oc.B_WEIERSTRASS, rel=1e-6)
    assert lam ** 2 / ba.AREA_FLAT == pytest.approx(B, rel=1e-12)


def test_first_mode_exclusion_radius():
    _, B = ba.centre_data()
    r_star = 2 * math.atanh(math.sqrt(ba.X_MAX / (math.pi * B)))
    assert r_star == pytest.approx(0.3954, abs=5e-4)
    assert ba.lower(ba.first_mode(r_star * 1.01, B)) > 2 * math.pi
    assert ba.lower(ba.first_mode(r_star * .99, B)) < 2 * math.pi


def test_round_holes_cost_more_than_hemisphere():
    for r in (.4, .6, .8):
        assert ba.upper(r) > 1
    pts = ba.fundamental_points(30)
    e = oc.deck(oc.GLUE["bolza"], 6.2 + 2 * math.atanh(np.abs(pts).max()))
    cost = _many(e[:, 0, 0].copy(), e[:, 0, 1].copy(), pts, 2)[:, 0]
    assert cost.min() > 1
