"""Checks for scripts/delta_lipschitz_search.py and the repair map."""
import math
import sys

import numpy as np
import pytest

sys.path.insert(0, "scripts")
import delta_lipschitz_search as D  # noqa: E402

H = math.pi / 2


@pytest.mark.parametrize("g,kind", [(0, "none"), (1, "near"), (2, "inner"), (3, "far")])
def test_genus_and_orientation(g, kind):
    S = D.Surface(8, H, D.handle_layout(8, g, kind, 0))
    assert S.chi == 1 - 2 * g
    seen = {}
    for f, t in enumerate(S.tri):       # each interior edge is crossed once in each direction
        for k in range(3):
            i, j = t[(k + 1) % 3], t[(k + 2) % 3]
            seen.setdefault(S.te[f, k], []).append(i < j)
    rim = set(S.rim_e)
    for e, s in seen.items():
        assert len(s) == 1 if e in rim else sorted(s) == [False, True]


def test_hemisphere_and_flat_disk():
    S = D.Surface(8, H, [])
    A, d, Q, _ = D.evaluate(S, S.x0, 4)
    assert abs(Q - 1) < 0.01 and d > 0.99
    S = D.Surface(8, 0.02, [])          # nearly flat: delta = 2/pi, Q = pi^2/8
    A, d, Q, _ = D.evaluate(S, S.x0, 4)
    assert abs(d - 2 / math.pi) < 0.01 and abs(Q - math.pi ** 2 / 8) < 0.03


def test_scaling_invariance():
    """Multiplying the metric by c multiplies the area by c^2 and all distances by c."""
    S = D.Surface(6, H, D.handle_layout(6, 1, "near", 0))
    G = S.graph(2)
    r = [D.rim_ratios(G["rim"], G["th"], G["ptr"], G["dst"], G["arc"], D.arcs_len(G, x))
         for x in (S.x0, 0.25 * S.x0)]
    off = ~np.eye(len(r[0]), dtype=bool)
    assert np.allclose(r[1][off], 0.5 * r[0][off])


def test_gradients():
    S = D.Surface(4, H, [])
    rng = np.random.default_rng(0)
    x = S.x0 * np.exp(0.02 * rng.normal(size=len(S.x0)))
    G = S.graph(1)
    def f(x):
        return D.soft_delta(G["rim"], G["th"], G["ptr"], G["dst"], G["arc"], D.arcs_len(G, x),
                            40.0, 0.5, 0, 1)
    gw = f(x)[1]
    g = np.zeros_like(x)
    np.add.at(g, G["E"].ravel(), ((gw / 2 / D.arcs_len(G, x))[:, None] * G["C"]).ravel())
    v = rng.normal(size=len(x)) * 1e-6
    assert (f(x + v)[0] - f(x - v)[0]) / 2 == pytest.approx(g @ v, rel=1e-3)
    A = D.area_grad(x, S.te)[1]
    assert (D.area_grad(x + v, S.te)[0] - D.area_grad(x - v, S.te)[0]) / 2 == \
        pytest.approx(A @ v, rel=1e-4)


def test_repair_map():
    """The profile map of the flat disk is 1/delta-Lipschitz and isometric on the rim."""
    delta, t = 2 / math.pi, np.linspace(0, 2 * math.pi, 180, endpoint=False)
    rim = np.column_stack([np.cos(t), np.sin(t)])
    d0 = np.abs((t[:, None] - t[None] + math.pi) % (2 * math.pi) - math.pi)
    prof = lambda P: (d0[None] + np.linalg.norm(P[:, None, None] - rim[None, None], axis=-1)
                      / delta).min(-1)
    F = prof(rim)
    assert np.allclose(F, d0, atol=1e-12)
    assert np.allclose(np.abs(F[:, None] - F[None]).max(-1), d0, atol=1e-12)
    P = np.random.default_rng(1).normal(size=(60, 2))
    P /= np.maximum(1, np.linalg.norm(P, axis=1))[:, None]
    G = prof(P)
    lhs = np.abs(G[:, None] - G[None]).max(-1)
    assert (lhs <= np.linalg.norm(P[:, None] - P[None], axis=-1) / delta + 1e-12).all()


def test_polish_restarts_from_a_rounded_result():
    r = D.job((1, "near", math.pi / 2, 0, 1.0, 6, 40))
    q = D.polish((r, 10))
    assert len(q["hist"]) == 10 and all(math.isfinite(v) for v in q["Q"].values())
    assert q["Q"]["16"] > 1
