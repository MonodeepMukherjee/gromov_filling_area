"""Exact checks on benchmarks/jenkins_strebel_g0_to_100.json (fast, no optimisation)."""
import json
from fractions import Fraction
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "benchmarks/jenkins_strebel_g0_to_100.json"


def test_rows():
    rows = json.loads(DATA.read_text())["rows"]
    assert [r["g"] for r in rows] == list(range(len(rows)))
    two_pi = Fraction(json.loads(DATA.read_text())["two_pi"])
    for r in rows[1:]:
        g, E, V = r["g"], r["E"], r["V"]
        assert V - E + 1 == 2 - 2 * g                 # one-face Euler formula
        assert 3 * V <= 2 * E                         # valence >= 3
        assert V <= 4 * g - 2 and E <= 6 * g - 3      # JenkinsStrebelUniform.one_boundary
        assert r["cylinders_with_collar"] == 3 * g - 1
        area = Fraction(r["area_min"])
        assert Fraction(r["ratio_to_2pi"]) * two_pi - area < Fraction(1, 10**9)
        assert area <= Fraction(r["area_uniform"]) + Fraction(1, 10**9)


if __name__ == "__main__":
    test_rows()
    print("ok")
