"""Checks for scripts/tight_span/dim4.py: the cell E(X_8) and the l_inf^4 area density."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts", "tight_span"))
from common import phi_linf  # noqa: E402
from dim4 import bh4, from_l, to_l  # noqa: E402

PI = np.pi
RNG = np.random.default_rng(1)


def circle_dist(n=8):
    i = np.arange(n)
    return np.minimum(np.abs(i[:, None] - i[None]), n - np.abs(i[:, None] - i[None])) * PI / 4


def test_cube_vertices_are_tight_span_points():
    d = circle_dist()
    V = np.array([[a, b, c, e] for a in (-1, 1) for b in (-1, 1)
                  for c in (-1, 1) for e in (-1, 1)])
    F = from_l(PI / 4 * V)
    F8 = np.hstack([F, PI - F])
    assert np.allclose(F8[:, :4] + F8[:, 4:], PI)
    assert (F8[:, :, None] + F8[:, None] >= d - 1e-12).all()   # f_i + f_j >= d_ij
    # the cube's sample points, not only its vertices, are 1-Lipschitz on the 8-cycle
    l = (RNG.uniform(-1, 1, (4000, 4))) * PI / 4
    F = from_l(l)
    F8 = np.hstack([F, PI - F])
    assert (np.abs(F8[:, :, None] - F8[:, None]) <= d + 1e-9).all()


def test_linear_map_is_the_cube():
    f = RNG.uniform(0, PI, (100, 4))
    assert np.allclose(from_l(to_l(f)), f)


def test_density_matches_three_dimensions():
    # planes inside the first three coordinates must reproduce the 3-dimensional formula
    for _ in range(30):
        u, v = RNG.normal(size=(2, 4))
        u[3] = v[3] = 0
        n = np.cross(u[:3], v[:3])
        assert abs(bh4(u, v) - phi_linf(n)) < 1e-7 * max(1, abs(phi_linf(n)))


def test_density_in_dimension_four_is_bounded_and_positive():
    # every 2-plane of l_inf^4: density between pi / 4 * ... bounds from the cube's section
    for _ in range(200):
        u, v = RNG.normal(size=(2, 4))
        a = bh4(u, v) / np.sqrt(np.linalg.det(np.array([[u @ u, u @ v], [u @ v, v @ v]])))
        assert np.pi / 9.0 <= a <= np.pi / 2.0 + 1e-9   # section area in [2, 9] is generous
