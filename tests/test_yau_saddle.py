"""Checks for scripts/yau_saddle: variations of area, saddles in S^3, and Yau's bound on them."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "yau_saddle"))

import controls  # noqa: E402
import coxeter as C  # noqa: E402
import doubling as D  # noqa: E402
import hopf  # noqa: E402
import limits  # noqa: E402
import s3  # noqa: E402
import saddles  # noqa: E402
import towers  # noqa: E402

PI = math.pi


def load(name):
    return json.loads((ROOT / "results" / "yau_saddle" / f"{name}.json").read_text())


def mirror(name, ab, n):
    p, w, _ = C.mountain_pass(name, ab, n)
    return C.assemble(p.points(w)[0], p.F, C.rim(p.shape), C.group(name))


@pytest.fixture(scope="module")
def genus6():
    return mirror("A4", (0, 1), 8)


def test_first_and_second_variation_of_area():
    X, F = controls.torus(1, 1, 24)
    rng = np.random.default_rng(1)
    X = s3.unit(X + 0.02 * rng.normal(size=X.shape))
    N, f, h = s3.normals(X, F), rng.normal(size=len(X)), 1e-4
    area = lambda t: s3.flat_areas(s3.unit(X + t * h * f[:, None] * N), F).sum()
    A, G = s3.area_gradient(X, F)
    assert (G * N).sum(1) @ f == pytest.approx((area(1) - area(-1)) / (2 * h), rel=1e-5)
    second = (area(1) - 2 * area(0) + area(-1)) / h ** 2
    assert f @ (s3.second_variation(X, F, N) @ f) == pytest.approx(second, rel=1e-4)


@pytest.mark.parametrize("name,order", [("A4", 120), ("B4", 384), ("F4", 1152), ("H3xA1", 240)])
def test_reflection_groups(name, order):
    G = C.group(name)
    assert len(G) == order
    assert abs(np.einsum("gij,gkj->gik", G, G) - np.eye(4)).max() < 1e-9


def test_bordered_solver_and_inertia_against_dense_matrices():
    rng = np.random.default_rng(2)
    A = rng.normal(size=(40, 40))
    K, Z = A + A.T, rng.normal(size=(40, 3))
    from scipy.sparse import csc_matrix
    r = rng.normal(size=40)
    d = s3.bordered(csc_matrix(K), Z, r)
    B = np.block([[K, Z], [Z.T, np.zeros((3, 3))]])
    assert d == pytest.approx(np.linalg.solve(B, np.r_[r, 0, 0, 0])[:40], abs=1e-8)
    Q = np.linalg.svd(Z.T)[2][3:].T
    assert s3.inertia_perp(csc_matrix(K), Z) == (np.linalg.eigvalsh(Q.T @ K @ Q) < 0).sum()


def test_mountain_pass_of_genus_6(genus6):
    X, F = genus6
    s, j = s3.laplace(X, F), s3.jacobi(X, F)
    assert s3.genus(F) == C.topology("A4", (0, 1), 120) == 6
    assert s3.crossings(X, F) == 0 and s3.folded(X, F) == 0
    assert s3.flat_areas(X, F).sum() == pytest.approx(28.616, rel=1e-3)
    assert s["lam"][1:5] == pytest.approx(2, abs=3e-3)
    assert s["perp"] == pytest.approx(4.670, abs=0.01) and s["violations"] == 0
    assert j["index"] == 19 and j["killing"] == 6


def test_area_and_first_eigenvalue_peak_at_the_saddle():
    G = C.group("A4")
    p, top, _ = C.mountain_pass("A4", (0, 1), 8)
    whole = p.volume(np.ones(len(top)))[0]
    x = p.volume(top)[0]

    def first(w):
        X, F = C.assemble(p.points(w)[0], p.F, C.rim(p.shape), G)
        return s3.spectrum(s3.stiffness(X, F), s3.mass(X, F), 5)[0][1]
    for sign in (1, -1):
        w, H = p.constant_mean_curvature(top, x + sign * 0.05 * whole)
        assert abs(H) > 0.05 and p.area(w) < p.area(top) * 0.999
        assert first(w) < first(top) - 0.01


def test_finer_mesh_is_the_same_saddle(genus6):
    X, F = mirror("A4", (0, 1), 4)
    Y, G = s3.finer(X, F)
    assert s3.genus(G) == 6 and s3.residual(Y, G)[0] < 1e-8
    a, b = s3.flat_areas(X, F).sum(), s3.flat_areas(Y, G).sum()
    assert (4 * b - a) / 3 == pytest.approx(28.616, rel=1e-3)
    index, near = s3.index_limit(s3.jacobi(X, F), s3.jacobi(Y, G))
    assert index == 19


def test_index_of_lawson_surface_is_2g_plus_3():
    """Kapouleas and Wiygul. At genus 7 the raw counts are too low; the extrapolation is right."""
    J = []
    for n in (8, 12):
        X, F = mirror("I8x2", (0, 2), n)
        assert s3.genus(F) == 7
        J.append(s3.jacobi(X, F, wide=16))
    assert J[0]["index"] < 17 and s3.index_limit(*J, 1.5)[0] == 17


@pytest.mark.parametrize("name,j,n,N,energy_index", [("A3xA1", 0, 6, 4, 0), ("B3xA1", 0, 5, 8, 2)])
def test_surfaces_over_polyhedra(name, j, n, N, energy_index):
    X, F, o = hopf.surface(name, j, n)
    s = s3.laplace(X, F)
    assert o["N"] == N and s3.genus(F) == (N - 1) ** 2
    assert s["violations"] == 0 and s["perp"] > 4.4
    P = D.sites(name, j)[:, :3]
    assert saddles.classify(P)[1:] == (energy_index, 0)
    assert s3.jacobi(X, F)["index"] == 2 * N * N - N - 2 + energy_index


def test_landscape_of_five_vortices():
    L = saddles.Landscape(5).explore(20)
    assert [i["index"] for i in L.items] == [0, 1, 2]
    assert L.items[0]["energy"] == pytest.approx(-8.841014, abs=1e-5)
    assert {(1, 0), (2, 1)} <= set(L.edges)


def test_doubled_sphere_and_the_price_of_a_violation():
    name, j, n = "B3xA1", 2, 8
    P, v, order = D.sites(name, j), C.tetrahedron(name)[1][j], len(C.group(name))
    d, shape = D.double(name, j, n)
    tau, lam = D.waist(d, shape, j), D.odd_mode(d, shape)[0]
    assert tau == pytest.approx(0.1697, rel=0.01) and lam == pytest.approx(2, abs=0.01)
    e, shape = D.start(name, j, tau * math.exp(-len(P) / 12), n)
    cost, got = D.cheapest(e, shape, 1.5 * lam / 2, order)
    assert got == pytest.approx(1.5, abs=0.01)
    assert 0.85 < cost / D.expected_price(P, v, 1.5) < 1
    X, F = C.assemble(e.X, e.F, C.rim(shape), C.group(name))            # the test can fail:
    low = s3.Factor(s3.stiffness(X, F) - 1.9 * s3.mass(X, F)).negative  # here is a violator
    assert s3.genus(F) == 5 and low == 2


def test_margin_of_lawson_surfaces_with_many_handles():
    for m, k in ((64, 2), (64, 3)):
        lam = towers.margin(m, k, 12)[0]
        assert lam > 2 and lam - 2 == pytest.approx(towers.predicted_margin(m, k) - 2, rel=0.05)
    assert towers.predicted_margin(100, 2) == pytest.approx(2 + 3 * math.log(2) / 100)


def test_limit_surfaces():
    r = limits.summary(3, 1)
    assert (r["below"], r["at_two"]) == (1, 4) and r["next"] == pytest.approx(3.1654, abs=1e-3)


@pytest.mark.parametrize("m,k,count", [(1, 1, 1), (3, 1, 5), (5, 3, 11)])
def test_immersed_controls(m, k, count):
    o = controls.check(m, k, 28)[0]
    assert o["below_two"] == controls.penskoi(m, k) == count
    assert (o["crossings"] == 0) == (m == k == 1)


def test_recorded_census():
    rows = load("mirrors") + load("hopf") + load("helical")
    rows += [r for r in load("weighted") if "genus" in r]
    rows += [r for v in load("vortices").values() for r in v["critical"] if "genus" in r]
    assert len(rows) > 50
    for r in rows:
        assert r["violations"] == 0 and r["perp"] > 2 and r["perp_mesh"] > 2
        assert r.get("crossings", 0) == 0
        assert r["first"] == pytest.approx(2, abs=6e-3)
        assert r["genus"] == r.get("predicted_genus", r["genus"])
    assert all(r["perp"] > 2 for r in load("lawson_margins"))
    assert all(r["below"] == 1 and r["at_two"] == 4 for r in load("limits"))
    assert all(r["below_two"] == r["penskoi"] for r in load("controls"))
    assert all(r["index"] == r["theorem"] for r in load("lawson_index"))


@pytest.mark.parametrize("p,perp,area", ((3, 3.770, 30.612), (5, 2.888, 33.590)))
def test_helical_tower_agrees_with_level_set_method(p, perp, area):
    """The reference values come from `run.py weighted`, a construction without symmetry."""
    import helical
    got = []
    for n in (16, 24):
        X, F, _ = helical.surface(3, p, n)
        assert s3.genus(F) == 3 * p - 2 and s3.crossings(X, F) == 0
        o = s3.laplace(X, F)
        assert o["violations"] == 0
        got.append((o["perp"], s3.flat_areas(X, F).sum()))
    limit = (2.25 * np.array(got[1]) - got[0]) / 1.25
    assert np.allclose(limit, (perp, area), atol=.01)
