"""Checks for scripts/spin_scalar: hyperbolic identities, isometric fillings, curvature bound."""
import json
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_scalar"))
import charts  # noqa: E402
import hexagons as hx  # noqa: E402
import search  # noqa: E402

PI = np.pi


def load(g):
    return json.load(open(f"{ROOT}/results/spin_scalar/constant_curvature_g{g}.json"))


def test_trace_identity_of_the_one_holed_torus():
    """x^2 + y^2 + z^2 - xyz = 2 - 2 cosh(L/2) with x = y = z on the symmetric torus."""
    m = np.array(hx.random_gluing(1, np.random.default_rng(0)))
    for t in (1.5, 1.9, 2.6):
        d = np.full(6, t); L = hx.orthos(m, d, cut=.1)[2]
        x = 2 * np.cosh(hx.systole(m, d) / 2)
        assert abs(3 * x ** 2 - x ** 3 - 2 + 2 * np.cosh(L / 2)) < 1e-8


def test_genus_one_optimum_solves_the_cubic():
    """Symmetric optimum: c = cosh(pi k / 3) is the root near 1.28 of 4c^3 - 4c^2 - 3c + 2."""
    c = max(np.roots([4, -4, -3, 2]).real); k = 3 / PI * np.arccosh(c)
    assert abs(load(1)[0]["area"] - 2 * PI / k ** 2) < 1e-5


def test_genus_two_gluings_are_complete():
    """There are 9 one-face cubic maps of genus 2 (1 of genus 1)."""
    rng = np.random.default_rng(1)
    assert len({hx.random_gluing(2, rng) for _ in range(300)}) == 9 == len(load(2))


@pytest.mark.parametrize("g", [1, 2, 3, 4, 5, 6])
def test_stored_surfaces_are_fillings(g):
    rows = load(g)
    for r in rows:
        assert len(hx.faces(r["gluing"])) == 1 and len(r["gluing"]) == 12 * g - 6
        assert r["ratio"] > 1 - 1e-7 and r["grid_check"] > -1e-6 and r["area"] > 2 * PI
        assert abs(r["area"] * -r["K"] - 2 * PI * (2 * g - 1)) < 1e-9       # Gauss-Bonnet
        assert r["half_disc_bound"] <= r["area"]
    r = rows[0]; m, d = np.array(r["gluing"]), np.array(r["seams"])
    assert search.brute(m, d, 60) > -1e-6
    assert search.brute(m, d * .9, 60) < -1e-3            # shorter seams create shortcuts


def test_threshold_curve():
    k = np.array([-4, -1, -.01, .01, .5, 1.]); s = charts.threshold(k)
    assert np.allclose(charts.bound(k, s), 2 * PI)
    assert np.isclose(charts.threshold(0.), 4) and np.isclose(s[-1], 2 * PI)
    assert np.isclose(s[1], 4 * np.arcsinh(1))


@pytest.mark.parametrize("g", [2, 3, 4])
def test_fast_path_lengths_match_the_search(g):
    """`follow` recomputes the shortcut condition from stored path codes."""
    m = np.array(hx.random_gluing(g, np.random.default_rng(g))); d = np.zeros(len(m))
    for c, x in enumerate(np.exp(np.random.default_rng(g).normal(1.3, .2, len(m)))):
        d[c] = d[m[c]] = x
    o, code, L = hx.orthos(m, d); a = hx.arcs(d); s = hx.positions(m, a)[0]
    assert len({tuple(c) for c in code}) == len(code)
    assert np.allclose(hx.follow(m, d, a, s, L, code), hx.antipodal(o, L)[0] - L / 2, atol=1e-10)


def test_hop_never_raises_the_area():
    r = load(2)[-1]; q = search.hop((2, r, 3, 0))
    assert q["area"] <= r["area"] and abs(q["equal_seams_area"] / r["equal_seams_area"] - 1) < 1e-9
