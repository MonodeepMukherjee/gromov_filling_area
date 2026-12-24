"""Numbers behind the systolic obstruction for a genus-3 handle core.

All filling boundaries have length 2*pi (hemisphere of radius 1, area 2*pi).
"""

import numpy as np

COS1 = np.cos(1.0)
L_INNER = 2 * np.pi * COS1                  # 3.3948: latitude circle of radius cos 1
SIGMA_HEBDA = 0.5                           # any closed surface of genus >= 1
SIGMA_GROMOV = 0.75                         # aspherical surfaces (recalled, not re-checked)
SIGMA_LOEWNER = np.sqrt(3) / 2              # torus; all nonpositively curved surfaces
SYS_M3 = 2 * np.arccosh(2 + np.sqrt(3))     # Schmutz Schaller's surface M(3)
SIGMA_M3 = 8 * np.pi / SYS_M3**2            # hyperbolic metrics only
SIGMA_KLEIN_QUARTIC = 8 * np.pi / (8 * np.arccosh(0.5 + np.cos(2 * np.pi / 7)))**2


def core_area_bound(sigma, c=0.5, length=L_INNER, cap="flat_naive"):
    """Lower bound on the core area given sigma = inf Area/sys^2 of the capped surface.

    flat_naive: flat disk cap, assumes capping keeps the systole (the pasted argument).
    flat: flat disk cap, with the rigorous systole loss factor 2/pi.
    hemisphere: hemisphere cap (area length^2 / 2 pi), no systole loss.
    """
    cap_area = {"flat_naive": 1 / (4 * np.pi), "flat": 1 / (4 * np.pi),
                "hemisphere": 1 / (2 * np.pi)}[cap]
    keep = 2 / np.pi if cap == "flat" else 1.0
    return np.maximum(sigma * (keep * c)**2 - cap_area, 0.0) * length**2


def sigma_needed(budget, c=0.5, length=L_INNER):
    """sigma above which the naive bound exceeds the budget."""
    return (budget / length**2 + 1 / (4 * np.pi)) / c**2


def budget_hemisphere_collar(rho=COS1):
    """Area left for a core after a hemisphere collar from the equator to radius rho."""
    return 2 * np.pi * (1 - np.sqrt(1 - rho**2))


def flat_chord(alpha):
    """Chord of the unit flat disk entering at angle alpha from the inward normal."""
    return 2 * np.cos(alpha)


def boundary_distance(alpha):
    """Arc distance on the unit circle between the two ends of that chord."""
    return np.pi - 2 * alpha


def alpha_max(rho=COS1):
    """Largest entry angle whose ray reaches the core (Clairaut), flat or spherical collar."""
    return np.arcsin(rho)


def self_check():
    assert abs(SYS_M3 - 3.9833) < 1e-4 and abs(SIGMA_M3 - 1.5840) < 1e-3
    assert abs(core_area_bound(SIGMA_LOEWNER) - 1.578) < 1e-3
    assert abs(core_area_bound(SIGMA_M3) - 3.647) < 2e-3
    assert SIGMA_LOEWNER < 1.0                                # flat hex torus breaks sigma >= 1
    a = np.linspace(alpha_max() + 1e-6, np.pi / 2 - 1e-3, 10001)
    assert np.all(flat_chord(a) < boundary_distance(a))       # every unblocked chord shortcuts
    # great circle from (1,0,0) at angle alpha: antipodal exit, length pi, min radius sin(alpha)
    t = np.linspace(0, np.pi, 20001)
    for al in np.linspace(0.05, 1.5, 30):
        p = np.outer(np.cos(t), [1, 0, 0]) + np.outer(np.sin(t), [0, np.sin(al), np.cos(al)])
        v = np.stack([np.cos(t), np.sin(t) * np.sin(al)], 1)
        assert np.allclose(p[-1], [-1, 0, 0], atol=1e-9)
        assert abs(np.linalg.norm(v, axis=1).min() - np.sin(al)) < 1e-6
    # capping by a flat disk: chord -> arc replacement costs at most pi/2
    th = np.linspace(1e-3, np.pi, 2000)
    assert np.all(th / (2 * np.sin(th / 2)) <= np.pi / 2 + 1e-12)


def results():
    out = {
        "L_inner": L_INNER, "sys_M3": SYS_M3, "sigma_M3": SIGMA_M3,
        "sigma_klein_quartic": SIGMA_KLEIN_QUARTIC, "sigma_loewner": SIGMA_LOEWNER,
        "budget_quoted": 2.789, "budget_hemisphere_collar": budget_hemisphere_collar(),
        "sigma_needed_quoted_budget": sigma_needed(2.789),
        "sigma_needed_hemisphere_budget": sigma_needed(budget_hemisphere_collar()),
        "alpha_max_deg": np.degrees(alpha_max()),
        "worst_flat_shortcut_defect": boundary_distance(alpha_max()) - flat_chord(alpha_max()),
    }
    for name, s in [("hebda", SIGMA_HEBDA), ("gromov", SIGMA_GROMOV),
                    ("loewner", SIGMA_LOEWNER), ("hyperbolic_M3", SIGMA_M3)]:
        for cap in ["flat_naive", "flat", "hemisphere"]:
            out[f"area_bound_{name}_{cap}"] = core_area_bound(s, cap=cap)
    return {k: float(v) for k, v in out.items()}
