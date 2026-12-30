"""Checks for scripts/cap_filling/caps.py."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts", "cap_filling"))
import caps  # noqa: E402


def test_hemisphere_value():
    assert abs(caps.energy(np.pi / 2) - 14 * 1.2020569031595942 / np.pi) < 1e-7


def test_bounds_stay_below_the_cap():
    for d in range(2, 91, 4):
        b = caps.bounds(np.radians(d))
        assert b["lean"] <= b["energy"] + 1e-9 <= b["cap"] + 2e-9
        s = np.sin(np.radians(d))
        assert b["cap"] - 47 / 64 * np.pi * s**6 <= b["lean"] + 1e-12


def test_sixth_order():
    r = .05
    assert abs((caps.cap_area(r) - caps.energy(r)) / (np.pi * np.sin(r) ** 6) - 1 / 96) < 1e-4


def test_boundary_function_is_lipschitz():
    t = np.linspace(0, 2 * np.pi, 241)
    for d in (10, 45, 80, 90):
        s = np.sin(np.radians(d))
        for h in (np.arcsin(s * np.cos(t)), s * np.cos(t) + (s * np.cos(t)) ** 3 / 6):
            assert np.all(np.abs(h[:, None] - h) <= caps.omega(s, t[:, None] - t) + 1e-7)


def test_rim_distances_dominate_a_scaled_circle():
    t = np.linspace(1e-3, np.pi, 500)
    for r in np.radians([5, 40, 70, 90]):
        assert np.all(caps.omega(np.sin(r), t) >= 2 * r / np.pi * t - 1e-12)


def test_three_functions_see_the_first_mode():
    t = 2 * np.pi * np.arange(4096) / 4096
    for s in (.3, .8, 1):
        A, B = s + s**3 / 8, s**3 / 24
        f = [A * np.cos(t - p) + B * np.cos(3 * (t - p)) for p in 2 * np.pi * np.arange(3) / 3]
        g = [-A * np.sin(t - p) - 3 * B * np.sin(3 * (t - p)) for p in 2 * np.pi * np.arange(3) / 3]
        total = sum(np.sum(f[i] * g[(i + 1) % 3]) for i in range(3)) * 2 * np.pi / 4096
        assert abs(total - 3 * 3**.5 / 2 * np.pi * A**2) < 1e-9
