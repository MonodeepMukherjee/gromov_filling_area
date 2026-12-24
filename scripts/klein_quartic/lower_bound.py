"""Certified lower bounds for the area of every metric in a conformal class.

If M (boundary length 2 pi) has no shortcuts, the distance function f_x = d_M(x, .) restricts to
the circle distance g_x on the boundary and |df_x| <= 1.  For any closed one-forms eta_x on M,
Stokes gives  integral df_x ^ eta_x = boundary integral g_x eta_x, hence for the metric phi^2 |dz|^2

    sum_x \\oint g_x eta_x  <=  int phi sum_x |eta_x|  <=  Area(M)^{1/2} (int (sum_x |eta_x|)^2)^{1/2}

    Area(M) >= ( sum_x \\oint g_x eta_x )^2 / int ( sum_x |eta_x| )^2 .

The right-hand side is conformally invariant.  Here eta_x = d psi_x with psi_x piecewise linear and
multivalued (all 2g periods free), so every value printed is a valid bound for the exact Riemann
surface, up to round-off and the inscribed polygon that replaces the round rim.  The one-forms are
found with ADMM; stopping early only weakens the bound.

    python3 lower_bound.py K R N,L,Q[,h] ...      e.g.  5 0.5 16,1,4   (h: half a wedge of x)
"""
import math
import sys
import time

import numba as nb
import numpy as np
from scipy.sparse.linalg import splu

from mesh import Mesh
from surface import PI


@nb.njit(cache=True)
def _shrink(v, nt, m, beta, p):
    """argmin_p (sum |p_i|)^2 + beta/14 sum |p_i - v_i|^2, over the 14 m vectors of each orbit."""
    n = 14 * m
    a = np.empty(n)
    for t in range(nt):
        i, s = 0, 0.
        for c in range(14):
            for x in range(m):
                a[i] = math.sqrt(v[c * nt + t, x] ** 2 + v[(14 + c) * nt + t, x] ** 2)
                s += a[i]
                i += 1
        count = n
        level = s / (beta / 7 + count)
        while True:
            s, new = 0., 0
            for i in range(n):
                if a[i] > level:
                    s += a[i]
                    new += 1
            if new == count:
                break
            count = new
            level = s / (beta / 7 + count)
        i = 0
        for c in range(14):
            for x in range(m):
                f = 0. if a[i] <= level else 1 - level / a[i]
                p[c * nt + t, x] = v[c * nt + t, x] * f
                p[(14 + c) * nt + t, x] = v[(14 + c) * nt + t, x] * f
                i += 1


def boundary_data(mesh, kind="circle"):
    """circle: distance on the circle of length 2 pi.  flat: cos, for the chord problem."""
    d = np.array([mesh.arc(i) for i in mesh.anchors])
    return d if kind == "circle" else np.cos(d)


def evaluate(mesh, y, kind="circle"):
    """The certified bound for potentials y, and the density sum_x |eta_x| on wedge triangles."""
    g = boundary_data(mesh, kind)
    q = mesh.Gd @ y
    nt = mesh.nt
    dens = np.hypot(q[:14 * nt], q[14 * nt:]).reshape(14, nt, -1).sum((0, 2))
    flux = 14 * (((np.roll(g, 1, 1) - np.roll(g, -1, 1)) / 2).T * y[mesh.rim]).sum()
    mass = 14 * (mesh.area * dens ** 2).sum()
    return flux ** 2 / mass, dens * flux / mass


def lower_bound(mesh, iters=600, kind="circle", tol=2e-6, relax=1.6, max_time=1e9):
    """Best area bound, potentials, and the metric density phi it suggests (flat reference)."""
    m = len(mesh.anchors)
    beta = 4. * m
    g = boundary_data(mesh, kind)
    nd = mesh.Gd.shape[1]
    load = np.zeros((nd, m))
    load[mesh.rim] = ((np.roll(g, 1, 1) - np.roll(g, -1, 1)) / 2).T
    gtw = mesh.Gd.T.multiply(mesh.W).tocsr()
    lap = (gtw @ mesh.Gd).tocsr()[1:][:, 1:]
    lu = splu(lap.tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0.,
              options=dict(SymmetricMode=True))
    gt = gtw[1:]
    y = np.zeros((nd, m))
    q = mesh.Gd @ y
    u, p = np.zeros_like(q), np.empty_like(q)
    best, hist, t0 = (0, None, None), [], time.time()
    for it in range(1, iters + 1):
        _shrink(q + u, mesh.nt, m, beta, p)
        y[1:] = lu.solve(gt @ (p - u) + 14 / beta * load[1:])
        q = mesh.Gd @ y
        u += relax * (q - p)
        if it % 10 == 0:
            val, phi = evaluate(mesh, y, kind)
            if val > best[0]:
                best = (val, y.copy(), phi)
            hist.append(best[0])
            if it > 120 and best[0] - hist[-11] < tol * best[0]:
                break
            if time.time() - t0 > max_time:
                break
    return best


if __name__ == "__main__":
    k, r = int(sys.argv[1]), float(sys.argv[2])
    for spec in sys.argv[3:]:
        n, lev, q, *half = spec.split(',')
        n, lev, q, t = int(n), int(lev), int(q), time.time()
        m = Mesh(k, r, n, lev, q, half=bool(half))
        val = lower_bound(m)[0]
        print(f"k={k} r={r} n={n} L={lev} spacing 2pi/{14 * q}: Area/2pi >= {val / 2 / PI:.5f} "
              f"({m.nodes} nodes, {time.time() - t:.0f}s)", flush=True)
