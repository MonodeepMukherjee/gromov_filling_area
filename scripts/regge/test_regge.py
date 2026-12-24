"""Checks of the exact geodesic code and of the two structural facts .

Run directly, or split in four parallel parts: ``test_regge.py 0`` ... ``test_regge.py 3``."""
import sys

import numpy as np
from geodesic import Geodesics, face_areas
from optimize import make_feasible, score, total_area
from surface import refine_rim, split_rim, subdivide, symmetric, with_handles

from verify_runs import steiner

rng = np.random.default_rng(1)


cases = [with_handles(12, 0), with_handles(16, 3, seed=2), symmetric("F4", 1),
         symmetric("Klein", 1), symmetric("Macbeath", 0), symmetric("F3", 1), symmetric("F5", 1)]
for surf, x in cases[int(sys.argv[1])::4] if len(sys.argv) > 1 else cases:
    for noise in (0.0, 0.1):
        y = x * np.exp(noise * rng.normal(size=len(x)))
        if (face_areas(surf.edge, y)[0] <= 0).any():
            print("   (noisy metric not Euclidean, skipped)"); continue
        geo = Geodesics(surf, y, cap=6.0)
        up = [steiner(surf, y, k) for k in (6, 20)]
        near = geo.dist < 5.9
        gap = [(u - geo.dist)[near] for u in up]
        assert min(g.min() for g in gap) > -1e-9, gap[1].min()
        # gradient vs finite differences, and homogeneity L = 2 x.grad L
        a, b = 0, surf.n_rim // 2
        g, L = geo.path_gradient(a, b)
        assert abs(L - geo.dist[a, b]) < 1e-9 and abs(2 * g @ y - L) < 1e-9
        v = rng.normal(size=len(y)) * y * 1e-6
        fd = (Geodesics(surf, y + v, cap=6.0).dist[a, b]
              - Geodesics(surf, y - v, cap=6.0).dist[a, b]) / 2
        # concavity along a segment
        z = y * np.exp(0.05 * rng.normal(size=len(y)))
        if (face_areas(surf.edge, z)[0] > 0).all():
            mid = Geodesics(surf, (y + z) / 2, cap=6.0).dist
            ends = (geo.dist + Geodesics(surf, z, cap=6.0).dist) / 2
            assert (mid - ends)[near].min() > -1e-9
            assert total_area(surf, (y + z) / 2)[0] >= (total_area(surf, y)[0]
                                                       + total_area(surf, z)[0]) / 2 - 1e-9
        # flips and refinements do not change the metric
        s2, y2 = surf.copy(), y.copy()
        n = sum(s2.flip(y2, int(e)) for e in rng.integers(0, surf.n_edges, 60))
        assert n > 5, 'flips not exercised'
        assert s2.genus == surf.genus
        s2.check_links()
        flipdiff = np.abs(Geodesics(s2, y2, cap=6.0).dist - geo.dist).max()
        s3, y3 = subdivide(surf, y)
        subdiff = np.abs(Geodesics(s3, y3, cap=6.0).dist[::2, ::2] - geo.dist).max()
        for s4, y4 in (refine_rim(surf, y), subdivide(s3, y3), split_rim(s3, y3, 2)):
            d4 = Geodesics(s4, y4, cap=2.5).dist[::4, ::4]
            both = geo.dist < 2.49
            assert s4.n_rim == 4 * surf.n_rim
            assert np.abs(np.minimum(d4, 2.5) - np.minimum(geo.dist, 2.5)).max() < 1e-8
            assert np.abs(d4 - geo.dist)[both].max() < 1e-8
        assert flipdiff < 1e-8 and subdiff < 1e-8, (flipdiff, subdiff)
        print(f"{surf.name:32s} g={surf.genus} F={len(surf.faces):4d} steiner gap "
              f"{gap[0].max():.1e} -> {gap[1].max():.1e}; fd err {abs(fd - g @ v) / 1e-6:.1e}; "
              f"{n} flips, change {flipdiff:.0e}")
print("ALL CHECKS PASS")
