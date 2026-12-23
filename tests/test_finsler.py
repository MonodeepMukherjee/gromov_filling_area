"""Tests for the Finsler filling-area pipeline (scripts/finsler) and its stored certificates."""

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

np = pytest.importorskip("numpy")
pytest.importorskip("numba")
pytest.importorskip("highspy")

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results" / "finsler"
sys.path.insert(0, str(ROOT / "scripts" / "finsler"))

import constant_calibration as cc  # noqa: E402
import export_hull_certificate as ex  # noqa: E402
import hemisphere as hs  # noqa: E402
import integer_filling as intf  # noqa: E402
import rational_filling as rf  # noqa: E402
import verify_composition as vcomp  # noqa: E402
import verify_double_filling as vd  # noqa: E402
import verify_rational_filling as vr  # noqa: E402
import verify_whitney as vw  # noqa: E402

F_Q = {2: 1, 3: 3, 4: 6, 5: 10, 6: 15, 7: Fraction(41, 2), 8: Fraction(373, 14)}


@pytest.mark.parametrize("n", range(2, 8))
def test_solver_finds_the_exact_rational_filling_number(n):
    lp = rf.FillingLP(n)
    x, w, rows = lp.solve()
    xq, wq = lp.exact(x, w, rows)
    assert sum(int(o) * f for o, f in zip(lp.ob, xq)) == F_Q[n]
    assert sum(t for t, _ in wq) == F_Q[n]


@pytest.mark.parametrize("n", range(2, 9))
def test_stored_filling_certificates_are_exact(n):
    rec = json.loads((RES / f"rational_filling_n{n}.json").read_text())
    assert vr.check_dual(n, rec["dual"]) == vr.check_primal(n, rec["primal"]) == F_Q[n]


def test_tampered_filling_certificate_is_rejected():
    rec = json.loads((RES / "rational_filling_n7.json").read_text())
    rec["primal"][0][0] = str(Fraction(rec["primal"][0][0]) + Fraction(1, 7))
    with pytest.raises(AssertionError):
        vr.check_primal(7, rec["primal"])
    u, v, a = rec["dual"][0]
    rec["dual"][0] = [u, v, str(Fraction(a) + 5)]
    with pytest.raises(AssertionError):
        vr.check_dual(7, rec["dual"])


def test_double_filling_is_a_disk_with_41_squares():
    rec = json.loads((RES / "double_filling_n7.json").read_text())
    assert vd.check(rec["n"], rec["wraps"], rec["squares"]) == {
        "squares": 41, "wraps": 2, "euler_characteristic": 1, "rims": [28], "components": 1}


@pytest.mark.parametrize("n", range(2, 8))
def test_lean_certificates_force_the_hemisphere_count(n):
    """The tables exported to Lean: flux <= D on every square, > D (n(n-1)/2 - 1) on the cycle."""
    D = ex.SCALE[n]
    s, w, m, flux = ex.tables(n, D)
    lp = rf.FillingLP(n)
    val = w[lp.src, lp.adj] - s
    best, _ = rf.separate(lp.R, lp.ptr, lp.adj, val, 10**9, 1 << n)
    assert best <= D and flux > D * (n * (n - 1) // 2 - 1)
    source = (ROOT / "GromovFillingArea" / "SharpSquareCount.lean").read_text()
    assert f"theorem card_ge_{n} " in source and f"= {flux} := by" in source


@pytest.mark.parametrize("n", range(2, 9))
def test_hemisphere_is_an_integral_filling(n):
    cyc = rf.Hull(n).cycle()
    C = intf.hemisphere(n)
    A, b = intf.system(n, C, cyc)
    total = A @ np.ones(len(C), int)
    assert len(C) == n * (n - 1) // 2 and ((total == b).all() or (total == -b).all())


def test_constant_calibrations():
    exact = {2: 1, 3: 3, 4: 6, 5: 9, 6: 13, 7: Fraction(91, 5), 8: 24}
    assert {n: cc.certified(n)[1] for n in exact} == exact


def test_four_anchor_inequality():
    """det(a,b) + det(b,c) + det(c,d) + det(a,d) <= |conv{+-a, +-b, +-c, +-d}| in the plane."""
    from scipy.spatial import ConvexHull
    rng = np.random.default_rng(0)
    det = lambda p, q: p[0] * q[1] - p[1] * q[0]  # noqa: E731
    for _ in range(300):
        a, b, c, d = rng.normal(size=(4, 2)) * rng.exponential(size=(4, 1))
        lhs = det(a, b) + det(b, c) + det(c, d) + det(a, d)
        assert lhs <= ConvexHull(np.array([a, b, c, d, -a, -b, -c, -d])).volume * (1 + 1e-9)


@pytest.mark.parametrize("name, least", [("n4_k1", 5.999999), ("n5_k1", 9.3333), ("n5_k2", 9.391),
                                         ("n6_k1", 13.5166), ("n7_k1", 18.7839),
                                         ("n8_k1", 24.735)])
def test_whitney_certificates(name, least):
    path = RES / f"whitney_{name}.txt.gz"
    rec = vw.check(path, verbose=False)
    assert Fraction(rec["L"]) > Fraction(str(least))
    stored = {(r["n"], r["k"]): r["L"] for r in json.loads((RES / "whitney_verified.json").read_text())}
    assert stored[rec["n"], rec["k"]] == rec["L"]


@pytest.mark.parametrize("name", ["n4_k1", "n5_k1", "n6_k1"])
def test_all_simplices_agree_with_one_per_orbit(name):
    path = RES / f"whitney_{name}.txt.gz"
    assert vw.check(path, True, False)["L"] == vw.check(path, False, False)["L"]


@pytest.mark.parametrize("name", ["n4_k1", "n5_k2", "n7_k1"])
def test_stokes_on_the_round_hemisphere(name):
    """The mean pointwise efficiency equals the certified fraction 2 L / n^2."""
    cert = vw.Certificate(RES / f"whitney_{name}.txt.gz")
    e = hs.efficiency(cert, hs.sphere_grid(300))
    L = cert.flux() / (cert.k**2 * cert.top)
    assert np.nanmax(np.abs(e)) <= 1
    assert abs(np.nanmean(e) - 2 * L / cert.n**2) < 1e-3


@pytest.mark.parametrize("pick", [0, -1])
def test_recursive_surface_has_no_shortcuts(pick):
    """Slits anywhere along the walls, also where they touch the rim."""
    rec = json.loads((RES / "double_filling_n7.json").read_text())
    out = vcomp.check(rec, choose=lambda path: path[pick])
    assert (out["n"], out["turns"], out["squares"]) == (49, 4, 4592)
    assert out["smallest_distance_minus_cycle_distance"] == 0
