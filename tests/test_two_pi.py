"""The wording that experiments/ uses to compare an area with 2π must follow the number."""

import sys
from math import inf, nan, pi
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from two_pi import breakdown_note, versus_two_pi  # noqa: E402


@pytest.mark.parametrize("area, phrase", [
    (2.81749388, "55.2% below 2π"),
    (8.883383, "41.4% above 2π"),
    (6.265705, "0.3% below 2π"),
    (2 * pi, "within 0.1% of 2π"),
    (nan, "no result to compare with 2π"),
    (inf, "no result to compare with 2π"),
])
def test_versus_two_pi(area, phrase):
    assert versus_two_pi(area) == phrase


def test_breakdown_note():
    assert breakdown_note([6.5, 6.4]) == ""
    assert "by step 1 of 3" in breakdown_note([6.5, inf, nan])
