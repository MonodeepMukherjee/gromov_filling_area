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
    # planes in the first three f-coordinates must reproduce the 3-dimensional formula
    from dim4 import L
    for _ in range(30):
        f = RNG.normal(size=(2, 4))
        f[:, 3] = 0
        u, v = L @ f[0], L @ f[1]                # the same tangent vectors in l-coordinates
        n = np.cross(f[0, :3], f[1, :3])
        assert abs(bh4(u, v) - phi_linf(n)) < 1e-9 * max(1, abs(phi_linf(n)))


def test_triangulated_hemisphere_converges_to_its_area():
    from hemi4 import hemi_points, tri_area
    from hemisphere import area
    l, F, _ = hemi_points(24, 64)
    assert abs(tri_area(l, F) - area(4)) < 2e-3


def test_coordinate_planes_in_four_dimensions():
    from dim4 import L
    # the plane of two f-coordinates is a square section of the unit ball: density pi / 4
    E4 = np.eye(4)
    for a, b in ((0, 1), (0, 3), (2, 3)):
        assert abs(bh4(L @ E4[a], L @ E4[b]) - PI / 4) < 1e-9
