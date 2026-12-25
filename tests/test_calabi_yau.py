"""Checks for scripts/calabi_yau: K3 metrics, the genus-3 curve, fillings, calibrations."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("scipy")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "calabi_yau"))
RES = ROOT / "results" / "calabi_yau"

import curve  # noqa: E402
import fillings as fl  # noqa: E402
import gibbons_hawking as gh  # noqa: E402
import k3  # noqa: E402
from run_fillings import disk_function  # noqa: E402

PI = math.pi


def load(name):
    return json.loads((RES / f"{name}.json").read_text())


@pytest.fixture(scope="module")
def mesh():
    return curve.Mesh(16)


@pytest.mark.parametrize("k", [1, 2, 3, 4, 5])
def test_section_count_matches_riemann_roch(k):
    # h^0(K3, O(k)) = 2 + 2 k^2 for a quartic
    assert len(k3.monomials(k)) == 2 + 2 * k ** 2


def test_sampled_points_lie_on_the_quartic():
    Z = k3.sample_points(200, np.random.default_rng(0))
    assert np.abs(np.sum(Z ** 4, 1)).max() < 1e-10


def test_metric_does_not_depend_on_the_scale_of_homogeneous_coordinates():
    """eta computed in the chart must be the same after a phase change of the points."""
    d = k3.K3Data(200, seed=4)
    E = k3.monomials(2)
    G = np.eye(len(E), dtype=complex)
    a = d.eta(G, E, 2)
    d.Z = d.Z * np.exp(1j * np.arange(len(d.Z)))[:, None]
    d.Zc, d.J, d.dQ2 = k3.local_frame(d.Z)
    assert d.eta(G, E, 2) == pytest.approx(a, rel=1e-9)


def test_stored_metric_reproduces_its_error():
    """sigma of the stored k = 4 metric on fresh points agrees with the recorded value."""
    G = np.load(RES / "k3_G.npz")["G_opt_4"]
    rec = [r for r in load("k3_metrics")["runs"] if r["k"] == 4][0]["sigma_optimized"]
    d = k3.K3Data(4000, seed=99)
    assert d.sigma(G, k3.monomials(4), 4)[0] == pytest.approx(rec, rel=0.15)


def test_curve_topology_and_area(mesh):
    assert mesh.euler() == -4                                  # genus 3
    assert (mesh.edge_face_count == 2).all()
    assert np.abs(np.sum(mesh.P ** 4, 1)).max() < 1e-10
    el = mesh.edge_lengths()
    assert mesh.face_areas(el).sum() == pytest.approx(8 * PI, rel=5e-4)
    assert mesh.angle_defects(el).sum() == pytest.approx(-8 * PI, rel=1e-10)


def test_filling_area_and_disk_agree_with_the_whole_curve(mesh):
    S = fl.Surface(mesh, mesh.edge_lengths())
    d = S.dist_from(100)
    a = S.filling(d, 0.6)
    b = S.filling(-d, -0.6)                                    # the removed disk itself
    assert a["L"] == pytest.approx(b["L"])
    assert a["area"] + b["area"] == pytest.approx(S.area.sum())
    # a small disk in a curve with |K| of order 1 is nearly round
    assert b["area"] == pytest.approx(PI * 0.36, rel=0.25)


def test_eguchi_hanson_is_ricci_flat_and_projects_1_lipschitz():
    r = gh.eh_monge_ampere(n=40)
    assert r["det_max_dev"] < 5e-3
    assert r["projection_lipschitz_max"] <= 1


@pytest.mark.parametrize("x", [-0.5, 0.0, 0.4])
def test_eguchi_hanson_disks_are_round_caps(x):
    rho, r, area = gh.disk_of_revolution(-1, x, [-1, 1], 0.0)
    R = 2 * PI * area / (2 * PI * r[-1]) ** 2
    assert R == pytest.approx(1 / (1 - x), rel=1e-6)            # cap of the unit sphere
    S = gh.clairaut_valid(rho, r)["S"]
    assert (S <= 1 + 2e-3) == (x >= 0)


@pytest.mark.parametrize("eps", [0.0, 0.25, 1.0])
def test_valid_disks_are_exactly_those_reaching_the_midpoint(eps):
    """Before the midpoint the boundary curves inward, which is a shortcut even if S = 1 + tiny."""
    rows = load("gibbons_hawking")["axis_disks"][str(eps)]
    assert all(r["valid"] == (r["x"] > -1e-9) for r in rows)
    assert min(r["R"] for r in rows if r["valid"]) == pytest.approx(1 + eps)


def test_landscape_is_symmetric_and_attained_at_the_hemisphere():
    L = gh.landscape(eps=0.0, n=13)
    Q = np.array(L["Q"], float)
    assert np.nanmax(np.abs(Q - Q[::-1])) < 1e-4
    i = np.unravel_index(np.nanargmax(Q), Q.shape)
    assert (L["rho"][i[1]], L["z"][i[0]]) == (0, 0)
    assert np.nanmax(Q) == pytest.approx(1)


@pytest.mark.parametrize("eps", [0.1, 0.5, PI / 3])
def test_wheel_has_no_shortcut_and_no_place_on_the_sphere(eps):
    """Section 5 of the write-up: a circle, a point x, and six edges of the lengths below."""
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import dijkstra
    a = np.array([PI / 2, PI / 2 - eps, PI / 2, PI / 2, PI / 2 + eps, PI / 2])
    n = 360                                                  # boundary points; node n is x
    i = np.r_[np.arange(n), np.full(6, n)]
    j = np.r_[(np.arange(n) + 1) % n, np.arange(6) * n // 6]
    w = np.r_[np.full(n, 2 * PI / n), a]
    D = dijkstra(coo_matrix((w, (i, j)), shape=(n + 1, n + 1)).tocsr(), directed=False)
    k = np.abs(np.arange(n)[:, None] - np.arange(n)[None, :])
    assert D[:n, :n] == pytest.approx(np.minimum(k, n - k) * 2 * PI / n, abs=1e-9)
    assert D[n, np.arange(6) * n // 6] == pytest.approx(a)
    # every point y of the unit sphere is too far from one of the six points
    th, ph = np.meshgrid(np.linspace(0, 2 * PI, 721), np.linspace(-PI / 2, PI / 2, 361))
    cos = np.cos(ph)[..., None] * np.cos(th[..., None] - np.arange(6) * PI / 3)
    excess = (np.arccos(np.clip(cos, -1, 1)) - a).max(-1)
    assert excess.min() > eps / 4


def test_wirtinger_samples():
    for n in (1, 2, 4):
        assert gh.kahler_angles(n, 5000)["max_abs"] <= 1 + 1e-12


def test_stored_calibration():
    for r in load("calibration")["rows"]:
        if r["kind"] == "holomorphic":
            assert r["area_over_8pi"] == pytest.approx(1, abs=3e-4)
        elif r["t"] >= 0.2:
            assert r["area_over_8pi"] > 1.001


@pytest.mark.parametrize("metric", ["FS", "CY"])
def test_recorded_best_filling_is_reproduced_and_above_one(metric):
    F = load("fillings")
    B = np.load(RES / "fillings_best.npz")
    m = curve.Mesh(F["n_mesh"])
    S = fl.Surface(m, B[f"{metric}_el"])
    f = disk_function(S.dist_from, B[f"{metric}_disk"], float(B[f"{metric}_disk_c"]))
    r = S.filling(f, 0.0, n_src=60)
    assert r["chi_D"] == 1 and r["n_loops"] == 1 and r["S"] <= F["tol"]
    assert r["R"] == pytest.approx(F["metrics"][metric]["best_disk_R"], rel=1e-9)
    assert r["R"] > 1
