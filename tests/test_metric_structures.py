import json
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("shapely")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "metric_structures"))
from stability import PI, eroded_area, row, shrink, tile  # noqa: E402

DATA = json.loads((ROOT / "results" / "metric_structures" / "stability.json").read_text())


def test_erosion_of_a_square():
    t = np.linspace(0, 1, 400, endpoint=False)
    P = np.r_[np.c_[t, 0 * t], np.c_[0 * t + 1, t], np.c_[1 - t, 0 * t + 1], np.c_[0 * t, 1 - t]]
    assert eroded_area(P, .1, .2) == pytest.approx(.8 * .6, abs=1e-4)
    assert eroded_area(P, .6, .1) == 0


def test_full_cap_is_the_diamond():
    P = tile(0, PI / 2, 1, 200)
    assert np.allclose(np.abs(P - PI / 2).sum(1), PI / 2, atol=1e-6)


def test_tiles_do_not_gain_area():
    for t1, t2 in ((0, .3), (.5, .7), (1.2, 1.4)):
        assert row(t1, t2, 0)[0] <= 2 * PI * (np.cos(t1) - np.cos(t2)) + 1e-9


def test_shrink_between_eps_and_three_eps():
    for e in (1e-4, 1e-2):
        assert e <= shrink(e, .5, 1.) <= 3 * e
        assert shrink(e, 0, 1.) == 3 * e


def test_table_is_monotone_and_below_two_pi():
    b = [r["certified"] for r in DATA]
    assert b == sorted(b, reverse=True) and b[0] < 2 * PI
    assert next(r["certified"] for r in DATA if r["eps"] == 1e-3) > 6.0289


def test_profiles_from_the_rim_are_isometric():
    """sup over the rim of |d(x, a) - d(x, b)| is d(a, b) on the hemisphere."""
    rng = np.random.default_rng(0)
    t = np.linspace(0, 2 * PI, 20001)
    X = np.c_[np.cos(t), np.sin(t), 0 * t]
    for _ in range(50):
        a, b = rng.normal(size=(2, 3))
        a, b = (v / np.linalg.norm(v) * [1, 1, np.sign(v[2])] for v in (a, b))
        s = np.abs(np.arccos(np.clip(X @ a, -1, 1)) - np.arccos(np.clip(X @ b, -1, 1))).max()
        assert s == pytest.approx(np.arccos(a @ b), abs=1e-3)
