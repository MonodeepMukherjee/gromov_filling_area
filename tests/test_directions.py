"""Fast checks for scripts/directions (certificates, combinatorics, relaxations)."""
import math
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "directions"))
RES = ROOT / "results" / "directions"


@pytest.mark.parametrize("name,least", [("torus_n4_m1-2", 5.533), ("torus_n5_m1-2", 5.668),
                                        ("torus_n8_m1", 5.774)])
def test_certificate(name, least):
    from verify_torus import verify
    r = verify(str(RES / f"{name}.json"))
    assert least < r["bound"] < 2 * math.pi


def test_tampered_certificate_loses_value():
    """Doubling the weights must not raise the bound: the sup is recomputed."""
    from verify_torus import all_boxes, certify, load
    _, n, g, W = load(str(RES / "torus_n4_m1-2.json"))
    _, c = certify(n, 2 * W, all_boxes(n, g))
    assert c.max() > 1.99


def test_genus_is_interchange_distance():
    from genus_calibration import genus, interchange_distance
    for N in (4, 5, 6):
        d = interchange_distance(N)
        assert len(d) == math.factorial(N - 1)
        assert all(genus(s) == k for s, k in d.items())


def test_santalo_closed_form():
    from santalo_relaxation import lp
    assert lp(400)[0] == pytest.approx(2 * math.pi * (4 * math.sqrt(2) - 5), abs=1e-4)
    assert lp(50, pin=False)[0] == pytest.approx(0, abs=1e-9)


@pytest.mark.parametrize("n,count", [(3, 1), (4, 4), (5, 5), (6, 10), (7, 13)])
def test_triangle_minimum(n, count):
    from triangle_filling import solve
    r = solve(n, 20)
    assert r["T_Z"] == r["T_2"] == [count, count] and r["surface_Z"]["isometric"]
