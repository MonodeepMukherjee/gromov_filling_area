"""Checks for scripts/polyhedral_cap: the proposed pyramid in l-infinity^3."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "polyhedral_cap"))

from cap import (APEX, CORNERS, PI, R, SLICE, arc, bh_area, euclid_area, face_area, ht_area,  # noqa: E402
                 lift, norm, rim)

S = np.arange(256) / 256 * 2 * PI


def test_rim_has_length_two_pi_but_opposite_points_are_half_as_far():
    assert sum(norm(CORNERS[k] - CORNERS[k - 1]) for k in range(4)) == pytest.approx(2 * PI)
    assert norm(rim(S) - rim(S + PI)) == pytest.approx(PI / 2)
    assert norm(rim(S) - APEX) == pytest.approx(PI / 4)      # so every path over P has length pi/2


def test_rim_keeps_at_least_half_of_every_distance():
    """So the pyramid of twice the size has no shortcuts."""
    d = norm(rim(S)[:, None] - rim(S)[None])
    a = arc(S[:, None], S[None])
    assert (d <= a + 1e-12).all() and (2 * d >= a - 1e-12).all()


def test_pyramid_is_isometric_to_the_square():
    p, q = np.random.default_rng(0).uniform(-R, R, (2, 5000, 2))
    assert norm(lift(p) - lift(q)) == pytest.approx(norm(p - q))
    assert lift(CORNERS[:, :2]) == pytest.approx(CORNERS)
    assert lift(np.zeros(2)) == pytest.approx(APEX)


def test_area():
    assert euclid_area(*SLICE) == pytest.approx(4 * math.sqrt(2))    # the proposal has 2 sqrt 2
    assert 4 * face_area() == pytest.approx(PI ** 3 / 16) == pytest.approx(bh_area(PI / 2))
    assert bh_area(PI) == pytest.approx(PI ** 3 / 4) and bh_area(PI) > 2 * PI
    assert ht_area(PI) == pytest.approx(2 * PI)
