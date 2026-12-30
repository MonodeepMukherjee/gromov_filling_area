import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/genus_reduction"))
import model as m  # noqa: E402

PI = np.pi


def test_flat_cap_shortens_every_arc():
    s = np.linspace(1e-3, 0.5, 200)
    assert np.all(m.flat_chord(s) < s)


def test_loop_floor_is_the_break_even_length():
    for a in (4.0, 6.0, 6.28):
        assert np.isclose(a + m.loop_floor(a) ** 2 / PI, 2 * PI)


@pytest.mark.parametrize("d", [0.25, 0.01, 1e-4])
def test_hyperbolic_floor(d):
    h = m.hyperbolic_floor(d)
    assert np.isclose(m.collar_modulus(h), m.modulus_ceiling(d))
    assert m.collar_modulus(h / 2) > m.modulus_ceiling(d)


def test_disc_loses_to_one_holed_torus():
    assert m.torus_area(1 / 74) < m.disc_floor(1 / 74)
    assert m.torus_area(0.014) > m.disc_floor(0.014)


def test_rim_word_is_the_commutator():
    """Walk round the removed square and record the crossed edges of the figure eight."""
    corners = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
    word = "".join(("a" if q[0] != p[0] else "b") if sum(q) > sum(p) else
                   ("A" if q[0] != p[0] else "B") for p, q in zip(corners, corners[1:]))
    assert word == "abAB"


def test_hexagonal_torus_is_a_strict_minimum():
    th = np.linspace(0, 2 * PI, 721)
    x0, y0 = 0.5, np.sqrt(3) / 2
    for r in (1e-4, 1e-2, 0.1):
        v = m.torus_min_area(x0 + r * np.cos(th), y0 + r * np.sin(th))
        assert v.min() > y0 + 0.1 * r


def test_webs_are_isotropic():
    for k in (2, 3, 7):
        assert np.allclose(m.web_tensor(np.arange(k) * PI / k), np.eye(2))
