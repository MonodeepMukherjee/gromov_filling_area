"""Checks for scripts/dehn/dehn_data.py."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts", "dehn"))
import dehn_data as dd  # noqa: E402


def test_closed_forms():
    assert dd.check_families(dd.constant_curvature()) < 1e-6


def test_linear_programme_matches_scaled_hemisphere():
    for delta in (.3, .6, .9):
        f, w, _, _, s = dd.lp(delta)
        assert abs(s["area"] - s["predicted"]) < 1e-4
        assert abs(s["dual"] - s["area"]) < 1e-6
        C, d = dd.evaluate(f, w)
        assert abs(d - delta) < 1e-4 and abs(C - delta**2 * dd.SHARP) < 1e-4


def test_analytic_certificate_is_feasible():
    delta, f = .7, np.linspace(1e-3, 1, 2000)
    x = np.minimum(delta / f, 1)
    weight = np.where(f <= delta, 2 * np.pi * f, 4 * f * (np.arcsin(x) + x * np.sqrt(1 - x**2)))
    assert np.all(weight <= 2 * np.pi * f + 1e-12)
    # The formula for the weight, against a direct sum over Clairaut constants c = delta sin(t).
    t = (np.arange(200000) + .5) * np.pi / 2 / 200000
    c, dc = delta * np.sin(t), delta * np.cos(t) * np.pi / 2 / 200000
    for g in (.8, .95):
        total = np.sum(2 * 2 * (g**2 - delta * c) / (g * np.sqrt(g**2 - c**2)) * dc) + 4 * delta
        y = delta / g
        assert abs(total - 4 * g * (np.arcsin(y) + y * np.sqrt(1 - y**2))) < 1e-6


def test_random_discs_respect_the_bound():
    R = dd.random_discs(300, seed=7)
    assert np.max(R[:, 1] ** 2 * dd.SHARP / R[:, 0]) <= 1


def test_lattice_polygons():
    out, _, _ = dd.lattice_polygons(6)
    assert [len(out[n]) for n in range(2, 7)] == [1, 2, 7, 28, 124]
    for n, rows in out.items():
        assert max(a for a, _ in rows) == n * n // 4
        assert any(d == 1 for _, d in rows) == (n == 2)
