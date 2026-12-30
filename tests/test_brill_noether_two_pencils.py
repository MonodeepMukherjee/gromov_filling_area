"""Checks for scripts/brill_noether_two_pencils.py."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import brill_noether_monodromy as bn  # noqa: E402
import brill_noether_two_pencils as tp  # noqa: E402


def curve(seed):
    return tp.real_form(np.random.default_rng(seed).normal(size=32))


def test_curve_is_tau_invariant():
    a, x = curve(0), bn.random_points(20, np.random.default_rng(1))
    _, bad = tp.match(-tp.fibres(a, x), tp.fibres(a, -x))
    assert bad.max() < 1e-6


def test_monodromy_does_not_depend_on_the_chart():
    # _line_cover itself raises unless t_i are transpositions and a^2 t_1...t_6 = 1
    for s in range(4):
        v = [tp.line_cover(curve(s), np.random.default_rng(k)).B(20000)[0] for k in range(3)]
        assert np.ptp(v) < 0.02


def test_stretch_matches_finite_differences():
    a, x, h = curve(1), bn.random_points(6, np.random.default_rng(2)), 1e-5
    e = np.cross(x, [1, 0.2, 0.3])
    y = x + h * e / np.linalg.norm(e, axis=1)[:, None]
    y /= np.linalg.norm(y, axis=1)[:, None]
    f, g = tp.fibres(a, x), tp.fibres(a, y)
    P, _ = tp.match(f, g)
    num = np.linalg.norm(np.take_along_axis(g, P[..., None], 1) - f, axis=2) / h
    assert np.allclose(num.ravel(), tp.stretch(a, np.repeat(x, 3, 0), f.reshape(-1, 3)), rtol=1e-3)


def test_joint_rows_reproduce_single_pencil_bounds():
    a, rng = curve(3), np.random.default_rng(4)
    C = [tp.line_cover(m, rng) for m in (a, a.T)]
    ids = [c.rows(c.sample(20000, rng)[0])[1] for c in C]
    R, V = tp.joint_rows(a, C, 800, ids, rng)
    for i, c in enumerate(C):
        x = c.sample(20000, rng)[0]
        ln = c.rows(x, ids[i])[2]
        assert abs(V[i] @ (1 / ln) - c.B(20000)[0]) < 0.05
        assert abs(bn.score(R[i], V[i], 1 / ln) / c.N(10000, rng)[0] - 1) < 0.08


def test_labels_are_permutations():
    a, rng = curve(5), np.random.default_rng(6)
    c = tp.line_cover(a, rng)
    x, _ = c.sample(30, rng)
    for p, f in zip(x, tp.fibres(c.form, x)):
        assert sorted(tp.label(c, p, f)) == [0, 1, 2]
