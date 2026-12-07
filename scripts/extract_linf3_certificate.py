"""Extract an exact rational dual (calibration) certificate for gamma_3 in L^inf_3.

The finest n = 3 *primal* mesh in ``benchmarks/linf_multi_point.json`` (ceiling 5.9928) stores
only areas, no dual data: a primal mesh has no support hyperplanes. The dual object is the
divergence-free field F = curl A found by ``scripts/primal_dual_linf3.py`` and stored in
``benchmarks/primal_dual_linf3.json`` (``dual_best.A_nodal``): A is continuous piecewise
quadratic on the Kuhn triangulation of the grid {0, h, .., N h}^3 with h = pi / N. The
"2-form" omega of the request is *.F, and the comass-1 condition is, for every unit n,
(F . n) a(n) <= 1 where a(n) is the central section area of the unit cube (so that
mu_H^2 = Euclid area / a(n) on the plane n-perp).

What this script does:
  1. Writes A = pi * a with ``a`` rounded to multiples of 2^-30. Then F = curl A has
     RATIONAL entries (the 1/h = N/pi in the gradients cancels the pi) and the flux over
     gamma_3 is  pi^2 * (an exact rational).
  2. Computes that flux with ``fractions.Fraction`` (Simpson is exact: A is quadratic on
     every segment between tet faces; the breakpoints are rational).
  3. Measures comass(F) at the vertex values of every tet (F is linear per tet and comass is
     a convex function, so vertices suffice) by a fine direction sweep + local refinement in
     FLOATING POINT. This is NOT interval-certified; the script applies an explicit safety
     factor and says so in the output.
  4. Emits  bound = pi^2 * flux_rational / (comass_hat * (1 + SAFETY)).

Output: ``benchmarks/linf3_certificate.json`` (plus the boundary data the Lean module uses).

Usage:  .venv/bin/python3 scripts/extract_linf3_certificate.py [--directions 20000]
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import (EDGES, HEXAGON, PERMS, Grid,  # noqa: E402
                               barycentric, fibonacci_sphere, kuhn_vertices, p2_nodes,
                               section_area, section_area_vec)

ROOT = Path(__file__).resolve().parent.parent
PI = np.pi
DENOM = 2**30
SAFETY = 1e-4


# ---------------------------------------------------------------------------
# Exact arithmetic in "half-cell units": x = (h/2) * idx, h = pi / N.
# ---------------------------------------------------------------------------

def p2_basis_exact(lam):
    vert = [l * (2 * l - 1) for l in lam]
    edge = [4 * lam[a] * lam[b] for a, b in EDGES]
    return vert + edge


def tet_of(u):
    """Kuhn tet (perm) and barycentrics (exact) of cell-local coords u in [0,1]^3."""
    order = sorted(range(3), key=lambda i: -u[i])  # stable: ties keep index order
    perm = tuple(order)
    s = [u[i] for i in perm]
    lam = [1 - s[0], s[0] - s[1], s[1] - s[2], s[2]]
    return perm, lam


def eval_A_exact(a, N, X, ref):
    """a-value (A / pi) at X (cell units, Fractions); tet chosen by ref (same segment)."""
    cell = [min(max(int(np.floor(float(r))), 0), N - 1) for r in ref]
    cell = [min(c, N - 1) for c in cell]
    # use the reference point to select the tet, the point itself to evaluate
    uref = [r - c for r, c in zip(ref, cell)]
    u = [x - c for x, c in zip(X, cell)]
    perm, _ = tet_of(uref)
    s = [u[i] for i in perm]
    lam = [1 - s[0], s[0] - s[1], s[1] - s[2], s[2]]
    B = p2_basis_exact(lam)
    nodes = p2_nodes(perm)
    m = 2 * N + 1
    out = [Fr(0)] * 3
    for b, nd in zip(B, nodes):
        idx = [2 * cell[k] + int(nd[k]) for k in range(3)]
        node = (idx[0] * m + idx[1]) * m + idx[2]
        for k in range(3):
            out[k] += b * a[3 * node + k]
    return out


def exact_flux(a, N, poly):
    """oint A . dl / pi^2 over the closed polygon ``poly`` (cell units, Fractions)."""
    total = Fr(0)
    for k in range(len(poly)):
        P, Q = poly[k], poly[(k + 1) % len(poly)]
        d = [q - p for p, q in zip(P, Q)]
        ts = {Fr(0), Fr(1)}
        lin = [(P[i], d[i]) for i in range(3)]
        lin += [(P[i] - P[j], d[i] - d[j]) for i in range(3) for j in range(i + 1, 3)]
        for c, b in lin:
            if b == 0:
                continue
            lo, hi = sorted((c, c + b))
            for kk in range(int(np.ceil(float(lo))) - 1, int(np.floor(float(hi))) + 2):
                t = (kk - c) / b
                if 0 <= t <= 1:
                    ts.add(t)
        ts = sorted(ts)
        for t0, t1 in zip(ts[:-1], ts[1:]):
            tm = (t0 + t1) / 2
            pt = lambda t: [p + t * dd for p, dd in zip(P, d)]  # noqa: E731
            ref = pt(tm)
            vals = [eval_A_exact(a, N, pt(t), ref) for t in (t0, tm, t1)]
            w = (t1 - t0) / 6
            for comp in range(3):
                total += w * d[comp] * (vals[0][comp] + 4 * vals[1][comp] + vals[2][comp])
    # A = pi * a and x = (pi/N) * (cell coords): dl = (pi/N) d(cell)  =>  flux = pi^2/N * total
    return total / N


def tet_vertex_F_exact(a, N):
    """Exact F = curl A at all tet vertices (rational; A = pi a, gradient ~ N/pi)."""
    out = []
    for perm in PERMS:
        nodes = p2_nodes(perm)
        v = kuhn_vertices(perm)
        # gradient of lambda in cell units: lam = (1 - s0, s0 - s1, s1 - s2, s2), s_i = u[perm[i]]
        gl = np.zeros((4, 3), int)
        gl[0, perm[0]] = -1
        gl[1, perm[0]], gl[1, perm[1]] = 1, -1
        gl[2, perm[1]], gl[2, perm[2]] = 1, -1
        gl[3, perm[2]] = 1
        for cell in itertools.product(range(N), repeat=3):
            idxs = []
            m = 2 * N + 1
            for nd in nodes:
                ii = [2 * cell[k] + int(nd[k]) for k in range(3)]
                idxs.append((ii[0] * m + ii[1]) * m + ii[2])
            for c in range(4):
                F = [Fr(0)] * 3
                for j in range(10):
                    if j < 4:
                        g = [(4 * (j == c) - 1) * int(gl[j, k]) for k in range(3)]
                    else:
                        aa, bb = EDGES[j - 4]
                        g = [4 * ((bb == c) * int(gl[aa, k]) + (aa == c) * int(gl[bb, k]))
                             for k in range(3)]
                    A = [a[3 * idxs[j] + k] for k in range(3)]
                    # (g x A), then F = (N / pi) * pi * (that) = N * (g x A)
                    F[0] += g[1] * A[2] - g[2] * A[1]
                    F[1] += g[2] * A[0] - g[0] * A[2]
                    F[2] += g[0] * A[1] - g[1] * A[0]
                out.append(([int(x) for x in cell + (0,)][:3], int(c), perm,
                            [N * f for f in F]))
    return out


# ---------------------------------------------------------------------------
# Comass of F at a vector (floating point)
# ---------------------------------------------------------------------------

def comass(F, dirs, chunk=4000):
    F = np.asarray(F, float)
    if not F.any():
        return 0.0
    best, bn = 0.0, None
    for s in range(0, len(dirs), chunk):
        D = dirs[s:s + chunk]
        val = np.abs(D @ F) * section_area_vec(D)
        k = int(val.argmax())
        if val[k] > best:
            best, bn = float(val[k]), D[k]
    # local refinement (Nelder-Mead on the sphere)
    from scipy.optimize import minimize

    def f(x):
        n = x / np.linalg.norm(x)
        return -abs(n @ F) * section_area(n)

    r = minimize(f, bn, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-14})
    return max(best, -float(r.fun))


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--in", dest="inp", default="benchmarks/primal_dual_linf3.json")
    ap.add_argument("--out", default="benchmarks/linf3_certificate.json")
    ap.add_argument("--directions", type=int, default=20000)
    args = ap.parse_args()

    d = json.loads((ROOT / args.inp).read_text())
    db = d["dual_best"]
    N = db["N"]
    A_float = np.array(db["A_nodal"], float)
    grid = Grid(N)
    assert grid.nA == len(A_float) and abs(grid.h - PI / N) < 1e-12
    # A = pi * a, a rational; nodal values are at (h/2) * idx so A/pi is O(1)
    a = [Fr(int(round(v / PI * DENOM)), DENOM) for v in A_float]

    # hexagon vertices in cell units: gamma_3 (k pi / 3) / h = (N / pi) * gamma_3
    hexa = [[Fr(int(round(float(x) * 3 / PI)) * N, 3) for x in row] for row in HEXAGON]
    for row, hv in zip(HEXAGON, hexa):
        assert max(abs(float(h_) - x * N / PI) for h_, x in zip(hv, row)) < 1e-9
    flux_rat = exact_flux(a, N, hexa)  # flux = pi^2 * flux_rat

    # comass at all tet vertex values
    verts = tet_vertex_F_exact(a, N)
    uniq = {}
    for cell, c, perm, F in verts:
        uniq[tuple(F)] = True
    dirs = fibonacci_sphere(args.directions)
    cm = 0.0
    for F in uniq:
        cm = max(cm, comass([float(x) for x in F], dirs))
    bound = float(flux_rat) * PI**2 / (cm * (1 + SAFETY))
    out = {
        "description": "Rational dual certificate for gamma_3 in L^inf_3 (mu_H^2 units)",
        "N": N, "h_over_pi": f"1/{N}", "denominator": DENOM,
        "hexagon_cell_units": [[str(x) for x in row] for row in hexa],
        "flux_over_pi_sq": [flux_rat.numerator, flux_rat.denominator],
        "flux_float": float(flux_rat) * PI**2,
        "comass_float_max": cm, "safety": SAFETY,
        "certified_bound_float": bound,
        "sixteen_pi_sq_over_27": 16 * PI**2 / 27,
        "gain_over_sixteen_pi_sq_27": bound - 16 * PI**2 / 27,
        "n_distinct_vertex_values": len(uniq),
        "status": "flux EXACT rational; comass FLOAT (not interval-certified), "
                  "rescaled by (1+safety)",
        "A_over_pi_numerators": [int(v * DENOM) for v in a],
    }
    (ROOT / args.out).write_text(json.dumps(out) + "\n")
    print(f"flux/pi^2 = {flux_rat}  (= {float(flux_rat):.12f})")
    print(f"flux      = {out['flux_float']:.9f}")
    print(f"comass    = {cm:.9f}   ({len(uniq)} distinct tet-vertex values)")
    print(f"bound     = {bound:.9f}  vs 16pi^2/27 = {16 * PI**2 / 27:.9f}"
          f"  (gain {out['gain_over_sixteen_pi_sq_27']:+.6f})")


if __name__ == "__main__":
    main()
