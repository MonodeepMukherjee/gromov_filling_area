"""Checks for scripts/filling_radius/radius.py."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts", "filling_radius"))
import radius as fr  # noqa: E402

PI = np.pi


def test_equilateral_values():
    idx = (0, 4, 8)
    assert abs(fr.radius_sup(12, idx) - PI / 3) < 1e-9
    assert abs(fr.radius_l1(12, idx) - PI / 3) < 1e-7
    assert abs(fr.radius_free(12, idx) - 4 * PI / 9) < 1e-7


def test_equilateral_is_least_and_order_of_spaces():
    for a, b, c in fr.triples(12):
        i = (0, a, a + b)
        s, l1, f = fr.radius_sup(12, i), fr.radius_l1(12, i), fr.radius_free(12, i)
        assert PI / 3 - 1e-7 <= s <= l1 + 1e-7 <= f + 2e-7
        assert f >= 4 * PI / 9 - 1e-7


def test_dual_certificate_of_the_free_space():
    # f is 1-Lipschitz, its three rotations add up to 0, and f(0) = 4 pi / 9.
    f = lambda x: np.maximum(4 * PI / 9 - fr.dist(x, 0), -2 * PI / 9)
    x = np.linspace(0, 2 * PI, 1000)
    assert np.allclose(f(x) + f(x - 2 * PI / 3) + f(x + 2 * PI / 3), 0)


def test_loops_respect_the_proved_bound():
    rng = np.random.default_rng(3)
    for _ in range(200):
        g = rng.dirichlet(np.ones(rng.integers(3, 9))) * 2 * PI
        t = g.max() / 2
        if t < PI / 3:
            assert fr.loop_length(g, t) >= 2 * PI - 6 * t - 1e-9
