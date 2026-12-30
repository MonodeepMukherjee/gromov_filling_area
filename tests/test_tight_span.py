"""Checks for scripts/tight_span: the least-area problem in the tight span E(X_6)."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts", "tight_span"))
from common import HEXAGON, M, comass, grad_phi, phi  # noqa: E402
from field import Calibration, hemisphere, pairing  # noqa: E402
from hemisphere import area  # noqa: E402
from lower import solve  # noqa: E402
from upper import refine  # noqa: E402

PI = np.pi
RNG = np.random.default_rng(0)


def test_coordinates_of_the_cell():
    d = np.abs((np.arange(6)[:, None] - np.arange(6)[None] + 3) % 6 - 3)
    F = 1.5 + HEXAGON @ M.T
    assert sorted(map(tuple, F)) == sorted(map(tuple, d[:, :3].astype(float)))
    # every point of the cube satisfies f_i + f_j >= d_ij, and f_i + f_{i+3} = 3
    f = 1.5 + RNG.uniform(-1, 1, (5000, 3)) @ M.T
    f = np.hstack([f, 3 - f])
    assert (f[:, :, None] + f[:, None] >= d - 1e-12).all()


def test_area_density():
    # against a direct area of the plane section of the cube
    t = np.linspace(0, 2 * PI, 20001)[:-1]
    for _ in range(20):
        u, v = np.linalg.qr(RNG.normal(size=(3, 2)))[0].T
        r = 1 / np.abs(np.outer(np.cos(t), u) + np.outer(np.sin(t), v)).max(1)
        want = PI / (0.5 * (r**2).sum() * (t[1] - t[0]))
        from common import phi_linf
        assert abs(phi_linf(np.cross(u, v)) - want) < 1e-5
    a, b = RNG.normal(size=(2, 20000, 3))
    assert (phi(a) + phi(b) - phi(a + b)).min() > -1e-12
    assert np.allclose(np.einsum("ij,ij->i", grad_phi(a), a), phi(a))


def test_both_sides_on_coarse_meshes():
    lo = [solve(N)["value"] for N in (1, 2, 3)]
    up = [v for _, v, *_ in refine((1, 2, 4))]
    assert abs(lo[0] - 4 * PI**3 / 27) < 1e-6
    assert lo[0] < lo[1] < lo[2] < up[2] < up[1] < up[0]


def test_saved_calibration():
    cal = Calibration()
    B = np.array(list(cal.cell.values()))
    assert len(B) == 6 * 12**3
    assert comass(B[::7])[0].max() < 1 + 1e-5
    d = np.load(os.path.join(os.path.dirname(__file__), "..", "results", "tight_span",
                             "surface.npz"))
    P, T = d["P"], d["T"].astype(int)
    w, a = pairing(cal, P, T)
    zh, th = hemisphere(40, 120)
    wh, ah = pairing(cal, zh, th)
    # closed: the same integral over two different surfaces; comass <= 1: at most the area
    assert abs(w.sum() - 4.70394) < 2e-3 and abs(wh.sum() - 4.70394) < 4e-3
    assert (w <= a * (1 + 1e-4)).all() and w.sum() < a.sum() < area(3) - 0.015


def test_hemisphere_areas():
    assert abs(area(2) - PI**3 / 8) < 1e-9
    v = [area(n) for n in (2, 3, 4, 8, 16, 64)]
    assert (np.diff(v) > 0).all() and v[-1] < 2 * PI
    assert abs(area(3) - area(3, 200)) < 1e-9
