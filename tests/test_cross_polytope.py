"""Fast checks for scripts/cross_polytope: densities, slices, the dome and the floor."""
import importlib
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results" / "cross_polytope"
PATH = str(ROOT / "scripts" / "cross_polytope")
sys.path.insert(0, PATH)
import core  # noqa: E402

minimise = importlib.import_module("minimise")
sys.path.remove(PATH)
pi = math.pi


def test_densities():
    assert core.bh_density(np.eye(2)) == pytest.approx(pi / 2)          # l1 plane
    assert core.ht_density(np.eye(2)) == pytest.approx(4 / pi)
    A = np.random.default_rng(1).normal(size=(400, 5, 2))
    bh, ht = core.bh_density(A), core.ht_density(A)
    assert (ht <= bh * (1 + 1e-12)).all()                               # Blaschke-Santalo
    assert (bh <= ht * pi ** 2 / 8 * (1 + 1e-12)).all()                 # Mahler
    t = (np.arange(40000) + .5) * pi / 40000
    N = np.abs(A[:20] @ np.stack([np.cos(t), np.sin(t)])).sum(1)
    assert bh[:20] == pytest.approx(pi / ((1 / N ** 2).mean(1) * pi), rel=1e-6)


def test_flat_slices():
    for n in (2, 3, 4, 5, 9, 16):
        L = core.self_perimeter(core.regular_slice(n))
        x = pi / (2 * n)
        assert L == pytest.approx(4 * n * (math.sin(x) if n % 2 else math.tan(x)))
        assert 6 - 1e-9 <= L <= 8 + 1e-9
        assert 4 * pi / L <= 2 * pi / 3 + 1e-9 < pi                     # never a filling


def test_dome():
    rng = np.random.default_rng(2)
    for n in (2, 3, 6):
        s = np.linspace(0, 2 * pi, 200)
        assert core.dome(n, np.full(200, pi / 2), s) == pytest.approx(core.rim(n, s), abs=1e-12)
        th, ps = np.arccos(rng.uniform(0, 1, (2, 500))), rng.uniform(0, 2 * pi, (2, 500))
        P = np.stack([np.sin(th) * np.cos(ps), np.sin(th) * np.sin(ps), np.cos(th)], -1)
        d = np.arccos(np.clip((P[0] * P[1]).sum(-1), -1, 1))
        D = core.dome(n, th, ps)
        assert (np.abs(D[0] - D[1]).sum(-1) <= d + 1e-9).all()          # 1-Lipschitz
        bh, ht = core.dome_area(n, 60, 24)
        assert ht == pytest.approx(core.floor(n), rel=1e-4)
        assert ht < bh < 2 * pi


def test_rim_defect():
    n = 5
    s = np.arange(200) * 2 * pi / 200
    d = np.abs(core.rim(n, s)[:, None] - core.rim(n, s)[None]).sum(-1)
    a = np.abs(s[:, None] - s[None])
    a = np.minimum(a, 2 * pi - a)
    assert (a - d).max() == pytest.approx(pi / n)
    assert (d <= a + 1e-12).all() and (d >= (1 - 1 / n) * a - 1e-12).all()


@pytest.mark.parametrize("kind,chi,orientable", [
    ("", 1, True), ("H", -1, True), ("K", -1, False), ("C", 0, False), ("HH", -3, True),
    ("HC", -2, False)])
def test_floor_in_every_topology(kind, chi, orientable):
    rng = np.random.default_rng(3)
    for n in (2, 3, 5):
        X, T, rid = minimise.start(n, 2, 6)
        X, T = minimise.with_topology(X, T, rid, kind, rng, 0.02)
        c, edges, ori = minimise.topology(T)
        assert (c, edges, ori) == (chi, len(rid), orientable)
        bh, ht = minimise.exact_areas(X, T)
        assert core.floor(n) - 1e-9 <= ht <= bh


def test_gradient():
    X, T, _ = minimise.start(3, 2, 4)
    t = (np.arange(48) + .5) * pi / 48
    G, H, d = np.empty_like(X), np.empty_like(X), np.random.default_rng(4).normal(size=X.shape)
    args = (T, np.cos(t), np.sin(t), 1e-4)
    minimise.bh_grad(X, *args, G)
    h = 1e-6
    num = (minimise.bh_grad(X + h * d, *args, H) - minimise.bh_grad(X - h * d, *args, H)) / 2 / h
    assert num == pytest.approx((G * d).sum(), rel=1e-5)


def test_stored_results():
    runs = json.loads((RES / "minimise.json").read_text())
    assert len(runs) == 56
    for r in runs:
        assert r["floor"] - 1e-9 <= r["ht"] <= r["bh"]
    domes = json.loads((RES / "domes.json").read_text())
    assert domes[0]["bh"] == pytest.approx(pi ** 3 / 8) and domes[0]["ht"] == pytest.approx(pi)
    b = [d["bh"] for d in domes]
    assert b == sorted(b) and b[-1] < 2 * pi
