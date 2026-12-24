"""Tests for scripts/finsler_areas: area densities, rhombus disks, one-way winds and tunnels."""

import json
import sys
from pathlib import Path

import pytest

np = pytest.importorskip("numpy")
pytest.importorskip("scipy")
pytest.importorskip("numba")
pytest.importorskip("matplotlib")

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results" / "finsler_areas"
sys.path.insert(0, str(ROOT / "scripts" / "finsler_areas"))

import densities as de  # noqa: E402
import domes  # noqa: E402
import handles as ha  # noqa: E402
import randers as ra  # noqa: E402
import rhombus_disk as rd  # noqa: E402

PI = np.pi


def load(name):
    return json.loads((RES / f"{name}.json").read_text())


# ------------------------------------------------------------------ densities of a normed plane
def test_the_taxicab_cell_has_five_different_areas():
    d = de.densities(de.lp_ball(1))
    want = {"gromov_mass": 1, "holmes": 4 / PI, "busemann": PI / 2, "mass_star": 2, "riemannian": 2}
    assert d == pytest.approx(want, abs=1e-9)
    assert rd.CELL == pytest.approx(want)


def test_all_definitions_agree_on_the_euclidean_plane():
    A = np.array([[1.7, 0.4], [-0.3, 0.6]])
    d = de.densities(de.regular(3600) @ A.T)
    assert list(d.values()) == pytest.approx([1 / abs(np.linalg.det(A))] * 5, rel=2e-6)


@pytest.mark.parametrize("ball, ends", [
    (np.array([[1.1, 0.3], [-0.2, 0.9], [-1.1, -0.3], [0.2, -0.9]]),
     {"gromov_mass": 0, "busemann": 1, "mass_star": 1, "riemannian": 1}),
    (de.regular(6) @ np.array([[2.0, 0.3], [0.1, 0.7]]), {"gromov_mass": 1}),
    (de.regular(3600) @ np.array([[2.0, 0.3], [0.1, 0.7]]),
     {"busemann": 0, "mass_star": 0, "riemannian": 0})])
def test_extremal_balls_attain_the_exact_ranges(ball, ends):
    d = de.densities(ball)
    for name, end in ends.items():
        assert d[name] / d["holmes"] == pytest.approx(de.RANGES[name][end], rel=1e-5)


def test_random_norms_stay_inside_the_exact_ranges():
    R, john_error = de.census(N=300, seed=11)
    assert john_error < 1e-9
    for j, name in enumerate(de.NAMES):
        lo, hi = de.RANGES.get(name, (1, 1))[:2]
        assert lo - 1e-9 <= R[:, j].min() and R[:, j].max() <= hi + 1e-9


def test_only_one_way_norms_push_busemann_below_holmes_thompson():
    T = de.regular(3)
    assert PI**2 / de.area(T) / de.area(de.dual(T)) == pytest.approx(PI**2 / 6.75)
    W = de.census_one_way(N=600, seed=5)
    assert 0 < W.min() < 0.01 and W.max() <= PI**2 / 6.75 + 1e-9


def test_john_frames_bound_the_jacobian():
    """The step behind "tunnels never pay": sum c_i dh_i (x) xi_i has Jacobian at most 1."""
    rng = np.random.default_rng(2)
    for _ in range(40):
        D = de.dual(de.random_norm(rng))
        M = de.loewner(D)
        P, c, err = de.certificate(D, M)
        xi = P @ np.linalg.cholesky(M)
        assert err < 1e-9 and c.min() >= 0 and c.sum() == pytest.approx(2)
        assert np.linalg.norm(xi[c > 0], axis=1) == pytest.approx(1, abs=1e-5)
        dh = rng.normal(size=(500, len(c), 2))
        dh /= np.maximum(np.linalg.norm(dh, axis=2, keepdims=True), 1e-12)  # |dh_i| = 1
        J = np.linalg.det(np.einsum("i,kia,ib->kab", c, dh, xi))
        assert np.abs(J).max() <= 1 + 1e-6


# ------------------------------------------------------------------ rhombus disks
@pytest.mark.parametrize("n, offsets", [
    (3, None), (5, None), (7, None), (4, [1.0, -0.42, 0.42, -1.0]),
    (6, [0.31, -1.2, 0.77, 0.05, -0.6, 1.4])])
def test_the_collar_removes_all_shortcuts(n, offsets):
    tiles = rd.tiling(n, offsets)
    assert len(tiles) == n * (n - 1) // 2
    assert rd.check(n, tiles, 4, collar=False) == (-1, 0)
    assert rd.check(n, tiles, 4, collar=True) == (0, 0)


def test_rhombus_disk_shares():
    for n in (3, 4, 9, 25, 1000):
        for kind, c in {"gromov_mass": PI / 4, "holmes": 1, "busemann": PI**2 / 8,
                        "riemannian": PI / 2}.items():
            assert rd.share(n, kind) == pytest.approx(c * (1 + 1 / n))
    assert rd.share(3, "gromov_mass") > 1 > rd.share(4, "gromov_mass") > 0.98
    data = load("rhombus_disks")
    assert data["first_n_below_2pi"] == 4 and sum(r["tilings_checked"] for r in data["disks"]) == 36
    assert all(r["defect_with_collar"] == "0" for r in data["disks"])


# ------------------------------------------------------------------ the one-way wind
@pytest.mark.parametrize("b", [0.0, 0.3, 0.8, 0.95])
def test_wind_changes_busemann_density_but_not_holmes_thompson(b):
    B = de.hull(ra.randers_ball(b, 20000))
    assert PI / de.area(B) == pytest.approx((1 - b * b) ** 1.5, rel=1e-5)
    assert de.area(de.dual(B)) / PI == pytest.approx(1, rel=1e-5)


def test_busemann_shares_of_the_two_winds():
    z = (np.arange(200000) + 0.5) / 200000
    for s in (0.1, 0.5, 0.9, 0.999):
        assert ra.share_height(s) == pytest.approx(((1 - s**2 * (1 - z**2)) ** 1.5).mean(), abs=1e-9)
    assert ra.share_height(1.0) == pytest.approx(0.25) and ra.share_latitude(1.0) == 0
    for row in load("randers")["rows"]:
        assert row["busemann_share_latitude"] == pytest.approx(ra.share_latitude(row["s"]))


def test_wind_leaves_rim_distances_alone():
    P, ring, pairs = ra.hemisphere_mesh(10)
    phi = np.arcsin(np.clip(P[:, 2], 0, 1))
    rim = np.flatnonzero(ring == 0)
    D0, D = (ra.distances(P, pairs, h, rim) for h in (0 * phi, 0.9 * phi))
    assert np.abs(D - D0)[:, rim].max() < 1e-12
    assert np.abs(D - D0 - 0.9 * phi).max() < 1e-12 and np.abs(D - D0).max() > 1.4
    lon = np.linspace(-PI, PI, 50)
    assert domes.arrival(0.9, 0 * lon, lon) == pytest.approx(PI - np.abs(lon), abs=1e-7)


@pytest.mark.parametrize("s, r", [(0.0, 0.08), (0.6, 0.08), (0.9, 0.05)])
def test_drawn_balls_are_disjoint(s, r):
    """No point of the hemisphere lies in two of the balls that the figure counts."""
    rows, step = domes.packing(s, r)
    lat = np.concatenate([np.full(m, a) for a, m, _ in rows] + [[PI / 2]])
    lon = np.concatenate([(np.arange(m) + p) * 2 * PI / m for _, m, p in rows] + [[0.0]])
    assert len(lat) == domes.count(s, r)
    rng = np.random.default_rng(4)
    q_lat, q_lon = np.arcsin(rng.uniform(0, 1, 30000)), rng.uniform(0, 2 * PI, 30000)
    hits = np.zeros(len(q_lat), int)
    for a, b in zip(lat, lon):
        cosd = np.sin(a) * np.sin(q_lat) + np.cos(a) * np.cos(q_lat) * np.cos(q_lon - b)
        hits += np.arccos(np.clip(cosd, -1, 1)) + s * (q_lat - a) < r
    assert hits.max() == 1 and hits.mean() > 0.6


def test_fewer_balls_fit_when_the_wind_grows():
    full = domes.count(0.0, 0.02)
    for s in (0.3, 0.6, 0.9):
        assert domes.count(s, 0.02) / full == pytest.approx(ra.share_latitude(s), abs=0.02)


# ------------------------------------------------------------------ tunnels
def test_without_tunnels_the_price_is_two():
    lower, area, rho = ha.optimise(ha.Surface(12))
    assert lower <= area + 1e-9 and area == pytest.approx(2, abs=1e-6)
    assert np.abs(rho - np.sqrt(2)).max() < 1e-3


@pytest.mark.parametrize("slits", [[("v", 3, 4, 4, 5, 0)], [("h", 2, 3, 3, 1, 5)],
                                   [("v", 2, 2, 3, 3, 0), ("h", 7, 7, 2, 0, 2)]])
def test_tunnels_cost_extra(slits):
    assert ha.fits(12, slits)
    lower, area, _ = ha.optimise(ha.Surface(12, slits), rounds=60, sweeps=20, tol=1e-2)
    assert 2 < lower <= area < lower + 0.05


def test_stored_surfaces_never_go_below_two():
    data = load("handles")
    assert len(data["surfaces"]) == 138
    for r in data["surfaces"]:
        assert len(r["slits"]) == r["genus"] and ha.fits(data["search_grid"], r["slits"])
        assert 2 < r["lower"] <= r["area"]
    for g, r in data["figure"].items():
        assert len(r["slits"]) == int(g) and 2 < r["lower"] <= r["area"] < r["lower"] + 0.02
