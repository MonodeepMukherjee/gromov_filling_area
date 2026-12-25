"""For each mouth radius and waist, place one handle so that its worst shortcut is smallest."""
import json
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import differential_evolution

from neck import cost, neck, worst_shortcut

OUT = Path(__file__).resolve().parents[2] / "results/bounded_collapse/scan.json"
RHOS = [0.1, 0.2, 0.35, 0.5, 0.65]
FRACTIONS = [0.05, 0.2, 0.4, 0.55, 0.65, 0.71, 0.76, 0.82, 0.9, 0.97]


def centres(x):
    """Two points of the hemisphere from polar angles and azimuth difference."""
    p1, p2, dphi = x[:3]
    return (np.array([np.sin(p1), 0, np.cos(p1)]),
            np.array([np.sin(p2) * np.cos(dphi), np.sin(p2) * np.sin(dphi), np.cos(p2)]))


def objective(x, rho, a, nrim, nmouth):
    c1, c2 = centres(x)
    gap = np.arccos(np.clip(c1 @ c2, -1, 1)) - 2 * rho
    if gap < 0:
        return 10 - gap
    return worst_shortcut(rho, a, c1, c2, x[3], nrim, nmouth)


def job(arg):
    rho, q, seed = arg
    a = q * np.sin(rho)
    top = np.pi / 2 - rho - 1e-3
    box = [(0, top), (0, top), (0, np.pi), (0, 2 * np.pi)]
    r = differential_evolution(objective, box, args=(rho, a, 36, 24), maxiter=30, popsize=10,
                               seed=seed, polish=False, tol=1e-6)
    fine = objective(r.x, rho, a, 180, 120)
    kappa, T = neck(rho, a)
    return dict(rho=rho, q=q, a=a, kappa=float(kappa), length=float(2 * T), seed=seed,
                cost=float(cost(rho, a)), shortcut=fine, x=[float(v) for v in r.x])


if __name__ == "__main__":
    jobs = [(r, q, s) for r in RHOS for q in FRACTIONS for s in (0, 1)]
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        rows = pool.map(job, jobs, chunksize=1)
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    for w in rows:
        print("rho %.2f a/sin %.2f length %.2f cost %+.4f shortcut %+.4f" % (
            w["rho"], w["q"], w["length"], w["cost"], w["shortcut"]))
