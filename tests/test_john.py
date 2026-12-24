"""Fast checks for scripts/john: the area formula, the corrected test, explicit surfaces."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "john"))
RES = ROOT / "results" / "john"

from john_core import densities, disc_diameter, john_by_ellipse, john_density, john_fast  # noqa: E402


def test_formula_against_ellipse_solver():
    rng = np.random.default_rng(5)
    for _ in range(60):
        A = rng.normal(size=(int(rng.integers(2, 8)), 2))
        v = john_density(A)[0]
        assert john_by_ellipse(A) == pytest.approx(v, rel=1e-6)
        assert john_fast(A, np.empty(3))[0] == pytest.approx(v, rel=1e-10)


def test_known_shapes():
    s = math.sqrt(3) / 2
    assert disc_diameter(s, s, s) == pytest.approx(1)
    assert disc_diameter(3, 4, 5) == 5 and disc_diameter(1, 1, 5) == 5
    for n in (2, 3, 5, 9):
        t = np.arange(n) * math.pi / n
        J, bh, ht = densities(np.stack([np.cos(t), np.sin(t)], 1))
        assert J == pytest.approx(1)
        assert J / ht == pytest.approx(math.pi / (n * math.sin(math.pi / n)))
        assert J / bh == pytest.approx(2 * n / math.pi * math.tan(math.pi / (2 * n)))


def test_calibration_is_never_beaten():
    """The 2-form with coefficients c_i c_j (a_i ^ a_j) is at most J on every other plane."""
    rng = np.random.default_rng(2)
    for _ in range(200):
        n = int(rng.integers(2, 7))
        A, B = rng.normal(size=(n, 2)), rng.normal(size=(n, 2))
        J, i, j, k, w = john_density(A)
        c = np.zeros(n)
        for q, s in enumerate((i, j, k)):
            if s >= 0:
                c[s] = w[q]
        wa = np.outer(A[:, 0], A[:, 1]) - np.outer(A[:, 1], A[:, 0])
        wb = np.outer(B[:, 0], B[:, 1]) - np.outer(B[:, 1], B[:, 0])
        F = np.outer(c, c) * wa / (2 * J)
        assert (F * wa).sum() == pytest.approx(J)
        assert (F * wb).sum() <= john_density(B)[0] * (1 + 1e-12)


def test_rim_distortion_and_hemisphere():
    from hemisphere import h_area, h_area_direct, rim_distortion
    for n in (2, 3, 4, 7):
        assert rim_distortion(n) == pytest.approx(1 - 1 / n)
    assert h_area_direct(4, 200) == pytest.approx(h_area(4), abs=2e-4)
    assert 48 * (2 * math.pi - h_area(48)) == pytest.approx(math.pi ** 2 * (4 - math.pi) / 4,
                                                            abs=2e-3)


def test_gradient():
    from minimise import area_grad, disc_mesh, hemisphere_map
    rng = np.random.default_rng(0)
    P, T, _ = disc_mesh(4, 8)
    V = hemisphere_map(4, P) + 0.05 * rng.normal(size=(len(P), 4))
    d, f = rng.normal(size=V.shape), np.empty(len(T))
    num = (area_grad(V + 1e-6 * d, T, f)[0] - area_grad(V - 1e-6 * d, T, f)[0]) / 2e-6
    assert num == pytest.approx((area_grad(V, T, f)[1] * d).sum(), rel=1e-5)


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7])
def test_stored_surface(n):
    """The stored surface is a disc, has the exact rim, and has the stated area."""
    from handles import euler_genus
    from minimise import area_grad, rim
    d = np.load(RES / f"disc_n{n}.npz")
    V, T = d["V"], d["T"].astype(np.int64)
    assert euler_genus(T) == 0
    assert np.abs(V[d["rim"]] - rim(n, d["rim_s"])).max() < 1e-12
    kinks = np.arange(2 * n) * math.pi / n                  # the rim curve is straight in between
    assert all(np.abs((d["rim_s"] - k + math.pi) % (2 * math.pi) - math.pi).min() < 1e-9
               for k in kinks)
    a = json.loads((RES / f"disc_n{n}.json").read_text())["area"]
    assert area_grad(V, T, np.empty(len(T)))[0] == pytest.approx(a, abs=1e-9)
    low = [json.loads(p.read_text())["certified"]
           for p in (ROOT / "results" / "directions").glob(f"torus_n{n}_m*.json")]
    assert max(low) < a < 2 * math.pi


def test_handles_never_beat_the_certified_bound():
    rows = {r["n"]: r["lower"] for r in json.loads((RES / "bounds.json").read_text())}
    for n in (3, 4, 6):
        runs = json.loads((RES / f"handles_n{n}.json").read_text())
        assert {r["genus"] for r in runs} >= {0, 1, 2, 3}
        assert all(r["area"] > rows[n] for r in runs)


def test_klein_start_has_genus_three():
    from handles import euler_genus, klein
    _, T, s = klein(4)
    assert euler_genus(T) == 3 and len(s) == 56
