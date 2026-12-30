"""Checks for scripts/brill_noether_monodromy.py."""
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import brill_noether_monodromy as bn  # noqa: E402


def all_covers(d, n):
    tr = bn.Sampler(d, 0).tr
    for ts in itertools.product(tr, repeat=n):
        for a in itertools.permutations(range(d)):
            p = list(range(d))
            for t in ts:
                p = [t[s] for s in p]
            if all(a[a[p[s]]] == s for s in range(d)) and bn.transitive(ts, a):
                yield ts, a


@pytest.mark.parametrize("d,n", [(3, 4), (3, 6), (4, 3), (4, 4)])
def test_exact_average_matches_enumeration(d, n):
    C, CS = bn.connected_averages(d, n)
    reps = list(all_covers(d, n))
    assert len(reps) == C[d][n]
    assert sum((bn.odd_weight(bn.cycle_type(a)) for _, a in reps), Fraction(0)) == CS[d][n]


def test_degree_three_closed_form():
    C, CS = bn.connected_averages(3, 12)
    for n in (4, 6, 8, 10, 12):
        T = 3 ** (n - 1)
        assert CS[3][n] / C[3][n] == (Fraction(20 * T, 3) - 12) / (6 * T - 6) > 1


@pytest.mark.parametrize("d", [3, 5])
def test_monodromy_is_constant_on_cells(d):
    """Lines separating the branch points in the same way have the same cycle type."""
    rng = np.random.default_rng(1)
    draw = bn.Sampler(d, d + 3)
    for _ in range(10):
        ts, a = draw(rng)
        c = bn.LineCover(bn.random_points(d + 3, rng), ts, a)
        n = bn.fibonacci(3000)
        side = n @ c.pts.T > 0
        side ^= side[:, :1]  # a line has no preferred side
        types = np.sort(bn.cycle_lengths(c.sigma(n)), 1)
        cells = {}
        for q, t in zip(map(bytes, side), map(tuple, types)):
            assert cells.setdefault(q, t) == t


def test_bounds_are_ordered_and_flags_agree():
    rng = np.random.default_rng(2)
    draw = bn.Sampler(3, 6)
    for _ in range(10):
        ts, a = draw(rng)
        c = bn.LineCover(bn.random_points(6, rng), ts, a)
        b, _ = c.B(4000)
        x, q = c.sample(4000, rng)
        width, k, _ = c.flags(x)
        assert np.allclose(width.sum(1), 1)
        mean = (np.where(k % 2 == 1, 1 / k ** 2, 0).sum(2) * width).sum(1) / q
        assert abs(mean.mean() - b) < 0.1
        n, opt = c.N(4000, rng)
        assert n > b - 0.05 and opt > n - 0.05 and opt < 3.05


def test_disk_is_sharp():
    c = bn.LineCover(np.zeros((0, 3)), np.zeros((0, 1), int), [0])
    assert c.B()[0] == 1.0


def test_cap_theorem():
    """a = 1 and branch points in a cap of radius r: B >= d - (d - 1/d) sin r."""
    rng = np.random.default_rng(4)
    draw = bn.Sampler(3, 6)
    for r in (0.3, 0.6, 0.84):
        ts, a = draw(rng)
        while a != (0, 1, 2):
            ts, a = draw(rng)
        z = 1 - rng.random(6) * (1 - np.cos(r))
        t = rng.random(6) * 6.283
        q = np.sqrt(1 - z * z)
        c = bn.LineCover(np.stack([q * np.cos(t), q * np.sin(t), z], 1), ts, a)
        assert c.B()[0] >= 3 - (8 / 3) * np.sin(r) - 0.01


def test_entropy_cutoffs():
    assert abs(bn.entropy_cutoff(3 ** 0.5 / 2) - 18.201) < 1e-3  # published value
    assert 30 < bn.entropy_cutoff(4 / np.pi) < 31


def test_swapped_ruling_curve():
    assert bn.swapped_ruling_example() is not None
    x = bn.fibonacci(20000)
    c = 4 + x[:, 0] ** 3 + 2 * x[:, 1] ** 3 + 3 * x[:, 2] ** 3
    assert c.min() >= 1 and 4 - (x[:, 0] ** 3 + 2 * x[:, 1] ** 3 + 3 * x[:, 2] ** 3).max() >= 1
