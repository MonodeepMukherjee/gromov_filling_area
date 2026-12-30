"""Checks for scripts/voronoi_ribbon.py and the statements in results/voronoi_ribbon/README.md."""
import json
import math
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import voronoi_ribbon as vr  # noqa: E402

RES = json.loads((ROOT / "results/voronoi_ribbon/results.json").read_text())


@pytest.mark.parametrize("genus", [0, 1, 2, 3])
def test_mesh_is_a_filling(genus):
    V, T = vr.surface(genus, h=0.05)
    E, c = vr.edges(T)
    assert len(V) - len(E) + len(T) == 1 - 2 * genus and c.max() == 2
    assert vr.components(len(V), E)[0] == 1
    assert np.linalg.norm(V, axis=1).min() > 1 - 2e-3        # outside the ball, up to chords
    assert np.allclose(np.linalg.norm(V[vr.rim_vertices(V, T)], axis=1), 1, atol=2e-3)


def test_euler_relations():
    for s in RES["surfaces"]:
        g = s["genus"]
        for q in s["sweep"]:
            assert q["connected"]
            assert q["ribbon_b1"] == 2 * g - 1 + q["ribbon_components"] - q["cell_b1"]
            if q["non_disk_cells"] == 0:
                assert q["ribbon_b1"] == 2 * g and q["trivalent"] == q["N"] + 4 * g - 2


def test_operation_a_shortens_when_directions_differ():
    rows = [a for s in RES["surfaces"] for q in s["sweep"] for a in q.get("operation_a", [])]
    clear = [a for a in rows if a["cos1"] - a["cos2"] > 0.1]
    assert len(clear) >= 10 and all(a["after"] < 0.95 * a["before"] for a in clear)


def test_shortcut_inequality():
    rng = np.random.default_rng(1)
    p = np.sort(rng.uniform(0, math.pi, (2000, 2)), axis=1)
    d = np.cos(p[:, 0]) - np.cos(p[:, 1])
    k = d * rng.uniform(0.05, 0.95, len(d))
    ok = d > 1e-3
    s = np.sqrt(1 + k * k - 2 * k * np.cos(p[:, 0])) + np.sqrt(1 + k * k + 2 * k * np.cos(p[:, 1]))
    assert (s[ok] < 2).all()


def test_capping_and_collar_bounds_on_meshes():
    for s in RES["surfaces"]:
        for r, A, _, sq, g, _ in s["levels"]:
            if g <= 1:
                assert A + sq / (2 * math.pi) > 2 * math.pi
                assert A > 2 * math.pi * (r - r * r / 4)


def test_symmetric_collars():
    pytest.importorskip("mpmath")
    assert vr.abel_identity_error() < 1e-6
    ratios, _ = vr.symmetric_collars(60, seed=3)
    assert ratios.min() > 1 - 1e-3
