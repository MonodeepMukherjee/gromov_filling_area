"""Discrete normalized Ricci (vertex-scaling Yamabe) flow on closed genus-g surfaces, g = 0..9.

For each genus g we build a triangulated closed surface (icosphere for g = 0, a chain of g
n x n grid tori joined by connected sums for g >= 1), then run Luo's discrete Yamabe flow
with Newton steps on Springborn's convex energy: log conformal factors u_i, edge lengths
l_ij = exp((u_i + u_j) / 2) l0_ij, vertex curvature K_i = 2 pi - (angle sum at i), target
K_i = 2 pi chi / V (uniform curvature, the discrete analogue of the constant-curvature metric
of uniformization). The Hessian dK/du is the cotangent Laplacian, solved sparsely.

What this gives for the filling-area work: a discrete conformal factor e^{u} realising the
uniformizing (round / flat / hyperbolic-type) metric in the conformal class of each mesh,
usable as a warm start for the conformal-factor searches. What it does NOT give: any lower
bound on filling area. Uniform discrete curvature is a uniformization statement only.

Usage:  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
            scripts/ricci_flow_genus.py --genus 0 1 2 3 4 5 6 7 8 9
"""

from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "benchmarks" / "ricci_genus_0_to_9.json"


def icosphere(levels: int):
    t = (1 + 5 ** 0.5) / 2
    P = [(-1, t, 0), (1, t, 0), (-1, -t, 0), (1, -t, 0), (0, -1, t), (0, 1, t),
         (0, -1, -t), (0, 1, -t), (t, 0, -1), (t, 0, 1), (-t, 0, -1), (-t, 0, 1)]
    P = [np.array(p, float) / np.linalg.norm(p) for p in P]
    F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4),
         (11, 10, 2), (10, 7, 6), (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8),
         (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]
    for _ in range(levels):
        mid: dict = {}

        def m(a, b):
            k = (min(a, b), max(a, b))
            if k not in mid:
                p = P[a] + P[b]
                P.append(p / np.linalg.norm(p))
                mid[k] = len(P) - 1
            return mid[k]

        F2 = []
        for a, b, c in F:
            ab, bc, ca = m(a, b), m(b, c), m(c, a)
            F2 += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
        F = F2
    X = np.array(P)
    lens = {}
    for f in F:
        for i in range(3):
            a, b = f[i], f[(i + 1) % 3]
            lens[(min(a, b), max(a, b))] = float(np.linalg.norm(X[a] - X[b]))
    return F, lens


def torus_chain(g: int, n: int):
    """g grid tori (equilateral triangles) glued in a chain by connected sums."""
    F = []
    base = lambda k: k * n * n  # noqa: E731
    vid = lambda k, i, j: base(k) + (i % n) * n + (j % n)  # noqa: E731
    removed = []
    for k in range(g):
        tri = []
        for i in range(n):
            for j in range(n):
                tri.append((vid(k, i, j), vid(k, i + 1, j), vid(k, i + 1, j + 1)))
                tri.append((vid(k, i, j), vid(k, i + 1, j + 1), vid(k, i, j + 1)))
        left, right = tri[0], tri[2 * ((n // 2) * n + n // 2)]
        drop = set()
        if k > 0:
            drop.add(left)
        if k < g - 1:
            drop.add(right)
        removed.append((left, right))
        F += [t for t in tri if t not in drop]
    # glue right hole of torus k to left hole of torus k+1, reversing orientation
    parent = list(range(g * n * n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for k in range(g - 1):
        a, b, c = removed[k][1]
        a2, b2, c2 = removed[k + 1][0]
        for x, y in ((a, a2), (b, c2), (c, b2)):
            parent[find(y)] = find(x)
    F = [tuple(find(v) for v in t) for t in F]
    used = sorted({v for t in F for v in t})
    re = {v: i for i, v in enumerate(used)}
    F = [tuple(re[v] for v in t) for t in F]
    lens = {}
    for f in F:
        for i in range(3):
            a, b = f[i], f[(i + 1) % 3]
            lens[(min(a, b), max(a, b))] = 1.0
    return F, lens


def check_surface(F, V):
    cnt: dict = {}
    for f in F:
        for i in range(3):
            a, b = f[i], f[(i + 1) % 3]
            cnt[(min(a, b), max(a, b))] = cnt.get((min(a, b), max(a, b)), 0) + 1
            if a == b:
                raise ValueError("degenerate face")
    bad = sum(1 for c in cnt.values() if c != 2)
    return len(cnt), bad


def geometry(F, l0, u):
    F = np.asarray(F)
    E = lambda a, b: l0[np.minimum(a, b), np.maximum(a, b)]  # noqa: E731
    i, j, k = F[:, 0], F[:, 1], F[:, 2]
    s = np.exp(u)
    lij = np.sqrt(s[i] * s[j]) * E(i, j)
    ljk = np.sqrt(s[j] * s[k]) * E(j, k)
    lki = np.sqrt(s[k] * s[i]) * E(k, i)
    if np.any(lij >= ljk + lki) or np.any(ljk >= lij + lki) or np.any(lki >= lij + ljk):
        return None

    def ang(opp, x, y):
        return np.arccos(np.clip((x * x + y * y - opp * opp) / (2 * x * y), -1, 1))

    ai, aj, ak = ang(ljk, lij, lki), ang(lki, lij, ljk), ang(lij, lki, ljk)
    return F, (ai, aj, ak), (lij, ljk, lki)


def curvature(F, angs, V):
    K = np.full(V, 2 * math.pi)
    for col, a in enumerate(angs):
        np.subtract.at(K, F[:, col], a)
    return K


def cot_laplacian(F, angs, V):
    ai, aj, ak = angs
    rows, cols, w = [], [], []
    for (p, q), opp in (((1, 2), ai), ((2, 0), aj), ((0, 1), ak)):
        c = 0.5 / np.tan(opp)
        rows += [F[:, p], F[:, q]]
        cols += [F[:, q], F[:, p]]
        w += [c, c]
    r, c_, ww = np.concatenate(rows), np.concatenate(cols), np.concatenate(w)
    W = sp.coo_matrix((ww, (r, c_)), shape=(V, V)).tocsr()
    return sp.diags(np.asarray(W.sum(axis=1)).ravel()) - W


def flow(F, lens, V, tol=1e-10, maxit=200):
    l0 = sp.dok_matrix((V, V))
    for (a, b), L in lens.items():
        l0[a, b] = L
    l0 = l0.toarray() if V <= 3000 else l0.tocsr()
    if sp.issparse(l0):
        raise ValueError("mesh too large for dense length table")
    chi = V - len(lens) + len(F)
    Kbar = 2 * math.pi * chi / V
    u = np.zeros(V)
    geo = geometry(F, l0, u)
    if geo is None:
        raise ValueError("initial lengths violate triangle inequality")
    hist = []
    for it in range(maxit):
        Fa, angs, _ = geo
        K = curvature(Fa, angs, V)
        r = K - Kbar
        err = float(np.max(np.abs(r)))
        hist.append(err)
        if err < tol:
            break
        L = cot_laplacian(Fa, angs, V)
        # dK/du = -L/... in Luo's normalisation dK = L du; Newton: L du = Kbar - K
        du = spla.spsolve((L + 1e-12 * sp.eye(V)).tocsc(), -r)
        du -= du.mean()
        t = 1.0
        while t > 1e-8:
            g2 = geometry(F, l0, u + t * du)
            if g2 is not None:
                K2 = curvature(g2[0], g2[1], V)
                if np.max(np.abs(K2 - Kbar)) < err or t < 1e-3:
                    break
            t /= 2
        else:
            return dict(converged=False, reason="no valid step", iters=it, err=err), u, geo
        u = u + t * du
        geo = g2
    Fa, angs, (a, b, c) = geo
    s = (a + b + c) / 2
    area = float(np.sum(np.sqrt(np.maximum(s * (s - a) * (s - b) * (s - c), 0))))
    K = curvature(Fa, angs, V)
    info = dict(converged=bool(hist[-1] < tol), iters=len(hist) - 1, err=hist[-1],
                err_history=hist[:12], gauss_bonnet=float(K.sum()),
                gauss_bonnet_target=2 * math.pi * chi, area=area,
                u_min=float(u.min()), u_max=float(u.max()),
                min_angle_deg=float(np.degrees(min(x.min() for x in angs))))
    return info, u, geo


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--genus", type=int, nargs="+", default=list(range(10)))
    ap.add_argument("--n", type=int, default=8, help="grid size per torus")
    ap.add_argument("--ico", type=int, default=3, help="icosphere subdivision levels")
    ap.add_argument("--out", type=Path, default=OUT)
    a = ap.parse_args()
    results = json.loads(a.out.read_text()) if a.out.exists() else {}
    for g in a.genus:
        t0 = time.time()
        F, lens = icosphere(a.ico) if g == 0 else torus_chain(g, a.n)
        V = 1 + max(v for f in F for v in f)
        E, bad = check_surface(F, V)
        chi = V - E + len(F)
        rec = dict(genus=g, V=V, E=E, F=len(F), chi=chi, nonmanifold_edges=bad)
        if chi != 2 - 2 * g or bad:
            rec["error"] = "mesh is not a closed genus-g surface"
        else:
            info, u, _ = flow(F, lens, V)
            rec.update(info)
            # normalise to the smooth constant-curvature area 4 pi |g - 1| (g != 1)
            if g != 1 and info.get("converged"):
                kbar = 2 * math.pi * chi / V
                rec["discrete_K_per_vertex"] = kbar
                rec["smooth_area_K=+-1"] = 4 * math.pi * abs(g - 1)
            rec["conformal_factor_e^u"] = [float(x) for x in np.exp(u)[:64]]
        rec["seconds"] = round(time.time() - t0, 2)
        results[str(g)] = rec
        a.out.write_text(json.dumps(results, indent=1))
        print(f"g={g} V={V} chi={chi} conv={rec.get('converged')} "
              f"err={rec.get('err', float('nan')):.2e} it={rec.get('iters')} "
              f"minang={rec.get('min_angle_deg', float('nan')):.1f} {rec['seconds']}s",
              flush=True)


if __name__ == "__main__":
    main()
