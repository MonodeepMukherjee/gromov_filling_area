"""Fast checks of the punctured Klein quartic computations (scripts/klein_quartic)."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

for mod in ("numba", "scipy", "mpmath"):
    pytest.importorskip(mod)
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "klein_quartic"))

import conformal as cf  # noqa: E402
from geodesics import Geodesics, cost  # noqa: E402
from handle_cost import CLZ, X_MAX, area_bound, check_energy  # noqa: E402
from lower_bound import lower_bound  # noqa: E402
from mesh import Mesh  # noqa: E402
from round_hole import cost_at  # noqa: E402
from surface import PI, act, genus, group_facts, length_spectrum, pairings  # noqa: E402
from tiling import Tiling  # noqa: E402


def test_group_and_genus():
    g = group_facts()
    assert g["order"] == 336 and sum(g["psl_orders"].values()) == 168
    assert g["outer_involutions"] == 28 and g["one_class"]
    assert [genus(k) for k in (1, 3, 5, 7)] == [0, 3, 3, 3]
    assert length_spectrum(5)[0] == pytest.approx(3.93595, abs=1e-4)


def test_pattern_is_compatible_with_the_klein_gluing_only():
    t, rng = Tiling(), np.random.default_rng(0)
    w = .8 * np.sqrt(rng.random(300)) * np.exp(2j * PI * rng.random(300))
    base = t.fold(w)[0]
    assert len(set(t.heptagon)) == 24
    assert all((t.fold(act(g, w))[0] == base).all() for g in pairings(5).values())
    assert not all((t.fold(act(g, w))[0] == base).all() for g in pairings(3).values())


def test_conformal_data():
    x = np.array([.3 + .4j, -1.2 + .7j, 2.1 + .3j])
    assert np.abs(cf.quartic(x)[0]).max() < 1e-12
    assert cf.bergman_at_centre(5) == pytest.approx(.4738473634841734, rel=1e-10)


def test_exact_and_graph_shortcuts_agree():
    geo = Geodesics(Mesh(5, .82, 8, 1, 2), 4)
    val, lam = cost(geo, np.ones((geo.mesh.nt, 3)))
    exact = cost_at(5, 0, .82)
    assert val == pytest.approx(exact[0], rel=5e-3) and lam == pytest.approx(exact[1], rel=3e-3)


def test_energy_formula():
    e = check_energy(5, .82, 16)
    assert e["fem_lower"] < e["formula"] < e["fem_upper"]


def test_handle_bound():
    assert area_bound(0) == CLZ == pytest.approx(5.35679, abs=1e-4)
    assert area_bound(X_MAX) == pytest.approx(2 * PI)


def test_certified_lower_bounds():
    klein = lower_bound(Mesh(5, .82, 8, 1, 4), 150)[0] / 2 / PI
    sphere = lower_bound(Mesh(1, .82, 8, 1, 4), 150)[0] / 2 / PI
    assert 2.2 < klein < 2.41
    assert .9 < sphere <= 1
