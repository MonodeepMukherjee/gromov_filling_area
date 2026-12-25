"""Checks of the polyhedral study: certificates, domes, handles, the form on the hemisphere."""

import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "polyhedral"))

import cube_verify  # noqa: E402
import domes  # noqa: E402
import geometry  # noqa: E402
import handles  # noqa: E402

RES = ROOT / "results" / "polyhedral"


def test_certificate_17():
    r = cube_verify.verify(RES / "cube_n17_b6.npz", exact_sample=20, verbose=False)
    assert r["words"] == 330243 and r["classes"] == 5038
    assert r["bound"] == pytest.approx(5.977798, abs=2e-6)


def test_verifier_rejects_a_bad_diagonal(tmp_path):
    z = dict(np.load(RES / "cube_n17_b6.npz"))
    z["diagonals"] = z["diagonals"].copy()
    z["diagonals"][100] = z["diagonals"][100] * 9 // 10
    np.savez(tmp_path / "bad.npz", **z)
    with pytest.raises((np.linalg.LinAlgError, AssertionError)):
        cube_verify.verify(tmp_path / "bad.npz", verbose=False)


@pytest.mark.parametrize("name, bound", [("cube_n17_b6.npz", 5.977798), ("cube_n19_b7.npz", 6.006712)])
def test_form_on_hemisphere(name, bound):
    """Stokes: the certified form integrates to the bound times C, and never exceeds the area."""
    n, walls, W = geometry.load_weights(RES / name)
    k = 400
    r, a = np.meshgrid((np.arange(k) + 0.5) * math.pi / 2 / k,
                       (np.arange(2 * k) + 0.5) * math.pi / k, indexing="ij")
    x = np.stack([np.sin(r) * np.cos(a), np.sin(r) * np.sin(a), np.cos(r)], -1).reshape(-1, 3)
    d = geometry.density(n, walls, W, x)
    assert d.max() <= 1
    area = (d * np.sin(r).ravel()).sum() * (math.pi / 2 / k) * (math.pi / k)
    assert area == pytest.approx(bound, abs=3e-3)


def test_solids():
    S = domes.solids()
    assert domes.ratio(S["cube"])[0] == pytest.approx(3 * math.pi / 8)
    assert domes.ratio(S["octahedron"])[0] == pytest.approx(2 * math.pi / 3 / math.sqrt(3))
    assert domes.ratio(S["cuboctahedron"])[0] < domes.ratio(S["icosahedron"])[0]


def test_best_domes():
    B = json.loads((RES / "best_domes.json").read_text())
    assert all(b["rho"] > 1 for b in B.values())  # Pu's inequality
    for v in ("6", "12", "20", "30", "62"):
        assert domes.ratio(geometry.best_dome(int(v)))[0] == pytest.approx(B[v]["rho"], abs=1e-9)
        d = geometry.dome(geometry.best_dome(int(v)))
        P = d["points"][d["rim"] + d["rim"][:1]]
        assert np.linalg.norm(np.diff(P, axis=0), axis=1).sum() == pytest.approx(2 * d["D"])


def test_handles():
    a, b = handles.study()
    assert (a["genus"], b["genus"]) == (6, 6)
    assert a["D"] == pytest.approx(2 * math.sqrt(2)) and b["D"] == pytest.approx(4)
    assert a["half_rim"] == pytest.approx(6) and b["half_rim"] == pytest.approx(9)
    assert a["separating"] == b["separating"] == 0


def test_petrie_polygon():
    for n in (3, 4, 7):
        P = geometry.petrie(n)
        assert (np.abs(P) == 1).all()
        assert (np.count_nonzero(P != np.roll(P, 1, 0), axis=1) == 1).all()
