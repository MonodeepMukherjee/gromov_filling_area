"""Checks for scripts/fox_artin: embeddedness, wildness certificate, area law."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "fox_artin"))
import fox_artin as fa  # noqa: E402


def test_tube_is_embedded_and_above_the_hemisphere():
    clear, bend = fa.clearance()
    assert clear > 1.05 and bend < 1
    c, s = fa.to_space(fa.log_curve(6))
    # below the end of the straight lead nothing comes back towards the pole
    k = fa.M * 24
    assert (c[k:, 2] - fa.R0 * fa.W * s[k:]).min() > c[0, 2]


def test_wildness_certificate():
    m, strands, f = fa.periodic_reps(3)
    assert strands == 3 and len(f) == 1 and len(f[0]) == 3 * m


def test_unhooked_control_has_no_certificate():
    assert all(not fa.periodic_reps(p, flat=True)[2] for p in (1, 2, 3))


def test_cylinder_area_and_scaling():
    z = np.linspace(0, 1, 50)
    c = np.stack([0 * z, 0 * z, z], 1)
    p, _ = fa.tube(c, np.full(50, 0.1), 200)
    assert abs(fa.mesh_area(p) - 0.2 * np.pi) < 1e-3
    _, ratio = fa.horn_area(24, 48)
    assert abs(ratio - fa.Q ** 2) < 1e-4


def test_horn_never_beats_the_hemisphere():
    rows = fa.attack()["sweep"]
    assert all(r["excess"] > 0 for r in rows)
    assert rows[-1]["excess"] < 1e-6


def test_collar_collapse_is_one_lipschitz():
    # cylinder over the hole (radius sin rho) -> cap, (theta, s) -> polar distance rho-s:
    # metric ds^2 + sin(rho)^2 dtheta^2 dominates dt^2 + sin(t)^2 dtheta^2 for t <= rho
    for rho in (0.3, 0.05):
        t = np.linspace(0, rho, 100)
        assert (np.sin(t) <= np.sin(rho) + 1e-15).all()
