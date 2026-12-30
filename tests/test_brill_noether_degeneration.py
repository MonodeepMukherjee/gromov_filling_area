"""Checks for scripts/brill_noether_degeneration.py."""
import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import brill_noether_degeneration as dg  # noqa: E402
import brill_noether_monodromy as bn  # noqa: E402
import brill_noether_two_pencils as tp  # noqa: E402


def f(u, b):
    return u * (u * u + b) / (1 + b * u * u)


def test_cubic_maps():
    a, b1, b2 = dg.cubics(1.0)
    u = 0.3 + 0.8j
    for b in (b1, b2):
        assert abs(f(-1 / np.conj(u), b) + 1 / np.conj(f(u, b))) < 1e-12
        for c in (a, -a, 1 / a, -1 / a):
            assert abs(f(c + 1e-5, b) - f(c - 1e-5, b)) < 1e-9
    p, q = (tp.to_sphere(np.array([z + 0j]), np.array([1 + 0j]))[0] for z in (a, -a))
    assert abs(math.acos(abs(p @ q)) - 1.0) < 1e-12


def test_gram_matches_sampling():
    B = dg.basis(bn.random_points(400000, np.random.default_rng(0)), 4)
    assert np.allclose(B.T @ B / len(B), dg.gram(4), atol=2e-3)


def test_identity_limit_is_sharp():
    r = dg.dual_metric((0.02, 4, (0,), 200, 200))
    assert abs(r["bound"] - 1) < 1e-4 and r["shortest_round"] > 1 - 1e-6


def test_stored_density_caps_the_joint_bound():
    """Re-verify the 90 degree density on fresh lines, with a finer quadrature."""
    rows = json.load(open(bn.OUT / "degeneration.json"))
    r = min((r for r in rows if len(r["pencils"]) == 2), key=lambda r: r["bound"])
    c, L = np.array(r["coefficients"]), r["L"]
    assert r["phi_min"] > 0
    rng = np.random.default_rng(99)
    low = min((dg.curve_rows(b, bn.random_points(400, rng), L, 400)[0] @ c).min() / math.pi
              for b in dg.cubics(r["delta"])[1:])
    assert c @ dg.gram(L) @ c / low ** 2 < 0.92


def test_cuspidal_form_contains_the_curve():
    a, (_, b1, b2) = dg.cuspidal_form(1.2), dg.cubics(1.2)
    u = 0.7 - 0.4j
    z, w = f(u, b1), f(u, b2)
    v = sum(a[i, j] * z ** i * w ** j for i in range(4) for j in range(4))
    assert abs(v) < 1e-9
