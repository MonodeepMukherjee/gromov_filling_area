"""Checks for scripts/tate_shafarevich: topology, Stokes, certificates and the arithmetic side."""
import json
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts", "tate_shafarevich"))
import arithmetic  # noqa: E402
from selmer import Body, best_twist, certificate, max_rim_scale  # noqa: E402
from surface import Surface, min_side, pairing  # noqa: E402


@pytest.mark.parametrize("g", [0, 1, 2, 3])
def test_stokes_with_periods(g):
    """Constructing a Surface also checks orientation, rim, Euler number and edge lengths."""
    M = Surface(g, rho=.3, N=48, h=.12)
    r = np.random.default_rng(g)
    f, h = r.normal(size=(2, M.nv))
    a, b = r.normal(size=(2, 2 * g))
    assert abs(M.wedge(f, a, h, b) - M.rim_integral(f, h) - pairing(a, b)) < 1e-9


def test_certificate_is_a_lower_bound_and_twist_helps():
    M = Surface(1, rho=.45, N=48, h=.1, eps=.07)
    lam = .98 * min(max_rim_scale(M, 0), max_rim_scale(M, 12))
    v, a, b, f, h, _, _ = best_twist(Body(M, 0, lam), Body(M, 12, lam), starts=1)
    c = certificate(M, a, b, f, h)
    assert lam ** 2 * np.pi ** 2 / 2 + 1 < c < M.area
    assert max(np.abs(a).max(), np.abs(b).max()) <= M.side * (1 + 1e-3)


def test_saved_sweeps():
    R = json.load(open(os.path.join(ROOT, "results/tate_shafarevich/sweeps.json")))
    assert {r["sweep"] for r in R} == {"disk", "mouth", "size", "genus", "mesh"}
    for r in R:
        assert r["rim_scale"] > 1 - 1e-4
        assert r["area"] > 2 * np.pi
        for t in r["twists"]:
            a, b = np.array(t["a"]), np.array(t["b"])
            assert abs(pairing(a, b) - t["raw"]) < 1e-9
            assert 0 < t["gain"] <= min(2 * r["g"] * r["side"] ** 2, r["area"] - r["base"])
        if r["g"]:
            assert r["side"] >= min_side(r["rho"])


def test_arithmetic():
    assert arithmetic.integer_search(200) == []
    for n in range(2, 25):
        assert arithmetic.heisenberg_is_square(n) == (n % 4 != 0)
    for p in (2, 3, 5, 7, 11):
        x, y, z = arithmetic.local_point(p)
        assert (3 * x ** 3 + 4 * y ** 3 + 5 * z ** 3) % p == 0
