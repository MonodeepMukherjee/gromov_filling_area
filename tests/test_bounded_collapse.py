import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/bounded_collapse"))
from neck import cost, crossing, frame, leg, neck, worst_shortcut  # noqa: E402

CASES = [(r, q * np.sin(r)) for r in (0.1, 0.5, 0.9) for q in (0.05, 0.6, 0.95)]


@pytest.mark.parametrize("rho,a", CASES)
def test_area_and_matching(rho, a):
    k, T = neck(rho, a)
    assert np.isclose(a * np.cosh(k * T), np.sin(rho))
    assert np.isclose(a * k * np.sinh(k * T), np.cos(rho))
    area = quad(lambda t: 2 * np.pi * a * np.cosh(k * t), -T, T)[0]
    assert np.isclose(area - 4 * np.pi * (1 - np.cos(rho)), cost(rho, a))
    assert cost(rho, a) >= -4 * np.pi * a ** 2


@pytest.mark.parametrize("rho,a", CASES)
def test_crossing_against_clairaut(rho, a):
    """Integrate a geodesic with Clairaut constant c and compare its length."""
    k, T = neck(rho, a)
    c = 0.7 * a
    f = lambda t: a * np.cosh(k * t)  # noqa: E731
    L = quad(lambda t: f(t) / np.sqrt(f(t) ** 2 - c * c), -T, T)[0]
    turn = quad(lambda t: c / (f(t) * np.sqrt(f(t) ** 2 - c * c)), -T, T)[0]
    if turn < np.pi:
        assert np.isclose(crossing(rho, a, turn), L, rtol=1e-6)


def test_leg_blocked_by_other_mouth():
    c = np.array([0.0, 0.0, 1.0])
    o = np.array([np.sin(0.8), 0.0, np.cos(0.8)])
    P = np.array([[1.0, 0, 0], [-1.0, 0, 0]])
    x, _ = frame(c)
    ang = np.array([0.0, np.pi]) if x[0] > 0 else np.array([np.pi, 0.0])
    d = leg(P, c, o, 0.2, ang)
    assert np.isinf(d[0, 0]) and np.isinf(d[0, 1]) and np.isinf(d[1, 0])
    assert np.isclose(d[1, 1], np.pi / 2 - 0.2)


def test_long_neck_has_no_shortcut_short_neck_does():
    c1 = np.array([np.sin(0.7), 0, np.cos(0.7)])
    c2 = c1 * [-1, 1, 1]
    rho = 0.4
    a_long = 1e-2
    assert 2 * neck(rho, a_long)[1] > np.pi / 2
    assert worst_shortcut(rho, 0.95 * np.sin(rho), c1, c2, 0.0) > 0.1
    res = minimize_scalar(lambda a: abs(2 * neck(rho, a)[1] - np.pi), bounds=(1e-6, 0.3),
                          method="bounded", options=dict(xatol=1e-12))
    assert worst_shortcut(rho, res.x, c1, c2, 0.0) <= 1e-6
