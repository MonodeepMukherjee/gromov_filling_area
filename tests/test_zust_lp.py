"""Fast checks for scripts/zust_lp: the box search, the symmetry reduction, known values."""
import itertools
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "zust_lp"))
sys.path.insert(0, str(ROOT / "scripts"))
pytest.importorskip("highspy")

import program  # noqa: E402


@pytest.fixture(autouse=True)
def fresh_highs_scheduler():
    """HiGHS keeps one thread pool per process; other tests start it with another size."""
    import highspy
    highspy.Highs.resetGlobalScheduler(True)


def every_box(n, m):
    """All boxes straight from the definition: pairwise distances around the antiperiodic cycle."""
    N = n * m
    for c in itertools.product(range(N), repeat=n):
        cyc = list(c) + [N - 1 - v for v in c]
        if all(abs(cyc[i] - cyc[j]) <= m * min(j - i, 2 * n - j + i)
               for i in range(2 * n) for j in range(i + 1, 2 * n)):
            yield c


@pytest.mark.parametrize("n,m", [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (6, 1)])
def test_search_finds_the_worst_box(n, m):
    boxes = np.array(list(every_box(n, m)))
    assert len(boxes) == ((2 * m + 1) ** n - 1) // 2
    var, w4 = program.orbits(n, m)
    iu, ju = np.triu_indices(n, 1)
    V = var[ju - iu, boxes[:, iu], boxes[:, ju]]
    assert (V >= 0).all()
    rng = np.random.default_rng(n * 10 + m)
    for _ in range(12):
        x = rng.random(len(w4)) ** 3
        F, fm = program.table(x, var)
        v, B = program.scan(F, fm, n, m, program.prefixes(n, m), 0.0)
        assert v.max() == pytest.approx(x[V].sum(1).max(), rel=1e-12)
        b = B[v.argmax()]
        assert x[var[ju - iu, b[iu], b[ju]]].sum() == pytest.approx(v.max(), rel=1e-12)


def test_areas_match_the_old_script():
    from zust_linf_lp import cell_area
    for n, m in ((4, 2), (5, 3), (6, 1)):
        q, N = program.quarters(n, m), n * m
        for k in range(1, n):
            for a, b in itertools.product(range(N), repeat=2):
                lo = lambda i: -n / 2 + i / m  # noqa: E731
                assert q[k, a, b] / (4 * m * m) == pytest.approx(
                    cell_area(n, k, lo(a), lo(a + 1), lo(b), lo(b + 1)), abs=1e-12)


@pytest.mark.parametrize("n,m,value", [(4, 2, Fraction(26, 3)), (4, 5, Fraction(44, 5)),
                                       (6, 2, Fraction(20)),
                                       (6, 4, Fraction(323, 16)), (8, 2, Fraction(215, 6))])
def test_known_values(n, m, value):
    """Values already in the repository (44/5 is Züst's exact one)."""
    out, x = program.solve(n, m, verbose=False)
    assert out["converged"]
    assert out["A_lower"] == pytest.approx(float(value), rel=1e-6)
    assert out["lower"] < 2 * math.pi


@pytest.mark.parametrize("n,m,low", [(4, 5, 5.428282), (6, 4, 5.534517), (8, 2, 5.525780)])
def test_stored_certificates(n, m, low):
    """Rounded integer weights, every box enumerated, rational value."""
    import verify
    r = verify.check(n, m, 1e7)
    assert r["method"] == "every box"
    assert low <= r["bound"] < 2 * math.pi
    assert r["bound"] <= 11 * math.pi ** 2 / 20 or n > 4       # Züst: exact for n = 4


def test_bounds_stay_below_explicit_surfaces():
    """Weak duality: any surface with the rim curve has at least the mass given by the program."""
    import json
    import trend
    D = json.loads((program.OUT / "discs.json").read_text())
    for (n, _), r in trend.rows().items():
        assert r["bound"] < D["hemisphere"][str(n)] < 2 * math.pi
        if str(n) in D["disc"]:
            assert r["bound"] < D["disc"][str(n)]["mass"]


def test_every_stored_optimum_is_verified_and_converged():
    import json
    import trend
    R = trend.rows()
    for p in program.OUT.glob("n*_m*.json"):
        d = json.loads(p.read_text())
        r = R[d["n"], d["m"]]
        assert r["bound"] <= d["upper"] + 1e-6
        assert d["upper"] - r["bound"] < 2e-4, p.name


@pytest.mark.parametrize("lat,th", [(0.3, 0.6), (0.5, math.pi / 4), (0.8, 2.0)])
def test_coverage_lemma(lat, th):
    """Wiggled functions are 1-Lipschitz, antiperiodic, and cover right angles more than once."""
    import gap_lemma as G
    d, K = 0.4 * G.lipschitz_budget(lat), 4002
    a = np.linspace(-math.pi, 2 * math.pi, 300001)
    for om in (0.0, 1.0, 4.0):
        w = G.u(0.0, lat, a, d, K, om)
        assert np.abs(np.diff(w) / np.diff(a)).max() < 1
        np.testing.assert_allclose(w[:200001], -w[100000:], atol=1e-9)
    gain, want = G.density(lat, th, d, K) - 1, G.predicted(lat, th, d) - 1
    assert want > 1e-4
    assert gain == pytest.approx(want, rel=0.1)
    # without the wiggle the round hemisphere covers the pair exactly once
    assert G.density(lat, th, 0.0, K, samples=4) == pytest.approx(1, abs=1e-9)
