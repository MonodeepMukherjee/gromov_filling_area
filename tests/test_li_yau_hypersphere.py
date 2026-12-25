"""Checks for scripts/li_yau_hypersphere: areas, Moebius maps, Lawson surfaces, fillings."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "li_yau_hypersphere"))

import hypersphere as H  # noqa: E402

PI = math.pi


def test_octant_area_and_gradient():
    assert H.triangle_areas(np.eye(3), np.array([[0, 1, 2]]))[0] == pytest.approx(PI / 2)
    rng = np.random.default_rng(0)
    X = H.unit(rng.normal(size=(6, 5)))
    F = np.array([[0, 1, 2], [2, 3, 4], [1, 5, 3]])
    V = rng.normal(size=X.shape)
    V -= (V * X).sum(1, keepdims=True) * X
    h = 1e-6
    num = (H.triangle_areas(H.unit(X + h * V), F).sum()
           - H.triangle_areas(H.unit(X - h * V), F).sum()) / (2 * h)
    assert (H.area_and_grad(X, F)[1] * V).sum() == pytest.approx(num, rel=1e-6)


def test_moebius_map_stays_on_sphere_and_formula_matches_mesh():
    X, F, _, _ = H.lawson(2, 24)
    a = np.array([0.2, -0.1, 0.3, 0.1])
    Y = H.mobius(X, a)
    assert np.linalg.norm(Y, axis=1) == pytest.approx(1)
    A, g = H.mobius_area(a, X, H.vertex_weights(X, F))
    assert A == pytest.approx(H.triangle_areas(Y, F).sum(), rel=3e-3)
    e = np.array([1.0, 0, 0, 0]) * 1e-6
    w = H.vertex_weights(X, F)
    num = (H.mobius_area(a + e, X, w)[0] - H.mobius_area(a - e, X, w)[0]) / 2e-6
    assert g[0] == pytest.approx(num, rel=1e-5)


@pytest.mark.parametrize("g,area", [(1, 2 * PI ** 2), (2, 21.9089)])
def test_lawson_area_genus_and_eigenvalue(g, area):
    X, F, _, _ = H.lawson(g, 24)
    chi, _, loops = H.euler_genus(F, len(X))
    assert (chi, loops) == (2 - 2 * g, 0)
    assert H.triangle_areas(X, F).sum() == pytest.approx(area, rel=1.5e-3)
    assert H.laplace_eigs(X, F, 3)[1] == pytest.approx(2, rel=3e-3)
    sup, a, _ = H.conformal_volume(X, H.vertex_weights(X, F), starts=4, rmax=0.8)
    assert np.linalg.norm(a) < 1e-3


@pytest.mark.parametrize("tau", [1j, 0.5 + 3 ** 0.5 / 2 * 1j, 0.3 + 1.1j, 0.5 + 1.4j])
def test_torus_matches_montiel_ros(tau):
    K, c2, A = H.torus_map(tau)
    X = H.torus_points(K, c2, 64)
    sup, _, _ = H.conformal_volume(X, np.full(len(X), A / len(X)), starts=3, rmax=0.8)
    assert sup == pytest.approx(H.montiel_ros(tau), rel=1e-9)


@pytest.mark.parametrize("h", [0, 2, 5])
def test_filling_topology_and_crofton(h):
    X, F, bd = H.handle_filling(h, n=22)
    chi, be, loops = H.euler_genus(F, len(X))
    assert chi == 1 - 2 * h and loops == 1
    assert set(np.unique(be)) == set(np.flatnonzero(bd))
    assert np.abs(X[bd, 2:]).max() == 0                      # boundary lies on the great circle
    c = H.crossings(X, F, H.random_codim2(3000, 4, np.random.default_rng(h)))
    assert (c % 2 == 1).all()
    A = H.triangle_areas(X, F).sum() / (2 * PI)
    assert abs(c.mean() - A) <= 4 * c.std() / 3000 ** 0.5 + 1e-9


def test_stored_results_respect_the_theorems():
    d = ROOT / "results" / "li_yau_hypersphere"
    F = json.loads((d / "fillings.json").read_text())
    assert len(F) == 42 and all(r["all_odd"] for r in F)
    assert min(min(r["history"]) for r in F) >= 1 - 1e-9
    for r in json.loads((d / "tori.json").read_text()):
        assert r["lambda1_area"] <= 2 * r["sup"] * (1 + 1e-9)          # Li-Yau
