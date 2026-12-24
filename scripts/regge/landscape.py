"""Area and constraint on a plane through three feasible metrics of one triangulation."""

import sys

import numpy as np

from campaign import OUT, load
from geodesic import Geodesics
from optimize import make_feasible, total_area


def main(name="F4_l1_s0", m=61):
    s, x = load(OUT / "runs" / f"{name}.npz")
    x = x * Geodesics(s, x).stretch ** 2                       # exactly feasible
    rim, rng = s.rim_edges(), np.random.default_rng(3)
    dirs = []
    for _ in range(2):
        y = x * np.exp(0.25 * rng.normal(size=len(x)))
        y[rim] = x[rim]
        lam = 1.0
        while True:                                            # blend back until Euclidean
            z = x + lam * (y - x)
            if total_area(s, z)[0] < np.inf:
                break
            lam *= 0.8
        z = make_feasible(s, z, slack=1e-3)
        dirs.append((z - x) / np.linalg.norm(z - x) * np.linalg.norm(x) * 0.1)
    # orthogonal pair in the same plane
    b = dirs[1] - dirs[0] * (dirs[0] @ dirs[1]) / (dirs[0] @ dirs[0])
    b *= np.linalg.norm(dirs[0]) / np.linalg.norm(b)
    u = v = np.linspace(-1.5, 2.5, m)
    area, stretch = np.full((m, m), np.nan), np.full((m, m), np.nan)
    for i in range(m):
        for j in range(m):
            z = x + u[i] * dirs[0] + v[j] * b
            if (z <= 0).any():
                continue
            a = total_area(s, z)[0]
            if np.isfinite(a):
                area[i, j] = a
                try:
                    stretch[i, j] = Geodesics(s, z).stretch
                except RuntimeError:
                    pass
    ok = stretch < 1.0005
    # convexity check on the grid: midpoints of feasible points are feasible
    p = np.argwhere(ok)
    q = p[rng.integers(0, len(p), (20000, 2))]
    q = q[(q.sum(1) % 2 == 0).all(1)].sum(1) // 2
    print("feasible grid points", ok.sum(), "midpoints feasible:",
          bool((stretch[q[:, 0], q[:, 1]] < 1.0005 + 1e-9).all()), "area range",
          np.nanmin(area[ok]), np.nanmax(area[ok]))
    np.savez_compressed(OUT / "landscape.npz", u=u, v=v, area=area, stretch=stretch)


if __name__ == "__main__":
    main(*sys.argv[1:])
