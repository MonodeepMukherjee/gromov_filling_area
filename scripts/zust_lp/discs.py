#!/usr/bin/env python3
"""Upper bounds: the Ambrosio-Kirchheim mass of explicit discs with the rim curve of n anchors.

A map R^2 -> l-infinity^n with rows a_i has mass density max_{i<j} |a_i ^ a_j|.  For f feasible in
Züst's program the calibration sum f_{j-i}(x_i, x_j) dx_i ^ dx_j is at most that density, so the
mass of ANY surface with the rim curve is at least the value of the program.  Here:
  * the hemisphere, seen by the n distance functions;
  * better discs, found by descent from the meshes of results/john (exact mass of the final mesh).

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/zust_lp/discs.py 4 6 8
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numba as nb
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "john"))
import minimise as J  # noqa: E402

OUT = ROOT / "results" / "zust_lp"


@nb.njit(cache=True, parallel=True)
def hemisphere_mass(n, M):
    """Integral over the hemisphere of max_{i<j} sin(angle between the directions to p_i, p_j).

    Midpoint rule on one of the 4n congruent sectors; z = sin(latitude) = w^2 resolves the rim."""
    tot = np.zeros(M)
    for a in nb.prange(M):
        w = (a + 0.5) / M
        z = w * w
        th = np.empty(n)
        for b in range(M):
            mu = (b + 0.5) / M * math.pi / (2 * n)
            for i in range(n):
                x = i * math.pi / n - mu
                th[i] = math.atan2(math.sin(x), z * math.cos(x)) % math.pi
            best = 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    v = abs(math.sin(th[i] - th[j]))
                    if v > best:
                        best = v
            tot[a] += best * 2 * w
    return tot.sum() / M / M * 2 * math.pi


@nb.njit(cache=True)
def mass_grad(V, T, p):
    """Mass of the mesh, exact (p = 0) or with the maximum replaced by a p-norm, and gradient."""
    n = V.shape[1]
    g, tot = np.zeros_like(V), 0.0
    e, f, x = np.empty(n), np.empty(n), np.empty((n, n))
    for t in range(T.shape[0]):
        a, b, c = T[t]
        for i in range(n):
            e[i], f[i] = V[b, i] - V[a, i], V[c, i] - V[a, i]
        mx, mi, mj = 0.0, 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                x[i, j] = e[i] * f[j] - e[j] * f[i]
                if abs(x[i, j]) > mx:
                    mx, mi, mj = abs(x[i, j]), i, j
        if mx < 1e-15:
            continue
        s = 0.0
        if p > 0:
            for i in range(n):
                for j in range(i + 1, n):
                    s += (abs(x[i, j]) / mx) ** p
        val = mx if p == 0 else mx * s ** (1 / p)
        tot += val / 2
        for i in range(n):
            for j in range(i + 1, n):
                if p == 0:
                    if i != mi or j != mj:
                        continue
                    w = 0.5
                else:
                    r = abs(x[i, j]) / mx
                    if r < 0.3:
                        continue
                    w = 0.5 * r ** (p - 1) * s ** (1 / p - 1)
                if x[i, j] < 0:
                    w = -w
                de, dj, df, dg = w * f[j], -w * f[i], -w * e[j], w * e[i]
                g[b, i] += de
                g[b, j] += dj
                g[c, i] += df
                g[c, j] += dg
                g[a, i] -= de + df
                g[a, j] -= dj + dg
    return tot, g


def relax(V, T, fixed, iters=250):
    free = np.ones(len(V), bool)
    free[fixed] = False
    n = V.shape[1]
    best = [mass_grad(V, T, 0.0)[0], V.copy()]
    for p in (12.0, 30.0, 80.0, 200.0):
        base = best[1]

        def fun(z):
            W = base.copy()
            W[free] = z.reshape(-1, n)
            a, g = mass_grad(W, T, p)
            m = mass_grad(W, T, 0.0)[0]
            if m < best[0]:
                best[0], best[1] = m, W
            return a, g[free].ravel()
        minimize(fun, base[free].ravel(), jac=True, method="L-BFGS-B",
                 options={"maxiter": iters, "maxfun": 2 * iters, "maxcor": 20, "ftol": 1e-12})
    return best[1], best[0]


def disc(n, levels, budget=60):
    t0 = time.time()
    per = 2 * n if n > 3 else 12
    M, T, fixed = J.disc_mesh(max(2, 12 // n), per)
    V = J.hemisphere_map(n, M)
    s = {int(k): math.atan2(M[k, 1], M[k, 0]) % (2 * math.pi) for k in fixed}
    log = []
    for lev in range(levels):
        V, a = relax(V, T, np.array(sorted(s)))
        log.append([len(T), a])
        print(f"n={n} triangles={len(T)} mass={a:.5f} {time.time()-t0:.0f}s", flush=True)
        if lev == levels - 1 or time.time() - t0 > budget:
            break
        V, T, s = J.refine(V, T, s, n)
    return dict(n=n, mass=a, levels=log, seconds=round(time.time() - t0, 1)), V, T


if __name__ == "__main__":
    nb.set_num_threads(2)
    OUT.mkdir(parents=True, exist_ok=True)
    f = OUT / "discs.json"
    data = json.loads(f.read_text()) if f.exists() else {}
    data["hemisphere"] = {str(n): hemisphere_mass(n, 1500) for n in range(3, 25)}
    f.write_text(json.dumps(data, indent=1) + "\n")
    print({k: round(v, 5) for k, v in data["hemisphere"].items()})
    for n in map(int, sys.argv[1:]):
        r, V, T = disc(n, 4)
        data = json.loads(f.read_text())
        if r["mass"] < data.setdefault("disc", {}).get(str(n), {}).get("mass", 9):
            data["disc"][str(n)] = r
            np.savez_compressed(OUT / f"disc_n{n}.npz", V=V.astype(np.float32), T=T)
            f.write_text(json.dumps(data, indent=1) + "\n")
