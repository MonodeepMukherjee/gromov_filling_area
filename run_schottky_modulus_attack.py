#!/usr/bin/env python3
"""Attack #11: conformal modulus (extremal length) of boundary-arc curve families.

Surfaces are the genus-g hemisphere + flat-handle fillings of Attack #10
(`run_mcshane_coarea_ot_attack.build_surface`).  For opposite boundary arcs A0, A1 of angle
alpha (centred at theta = 0 and pi), solve the mixed problem

    Delta u = 0,  u = 0 on A0,  u = 1 on A1,  du/dn = 0 on the rest of the boundary

with P1 finite elements (cotangent Laplacian).  Mod(Gamma(A0, A1; M)) = int |grad u|^2 dA.
Every curve joining A0 to A1 has length >= L = d_M(A0, A1), so rho = 1/L is admissible and

    Area(M) >= Mod * L^2            (length-area / Cauchy-Schwarz; Lean: mod_mul_sq_le_area).

On an admissible filling L = pi - alpha.  Checks: conformal invariance (stereographic
hemisphere -> flat disk), the planar duality Mod(arcs) * Mod(gaps) = 1 for genus 0 (it fails
in higher genus: the defect is a handle signature), and Mod(pi/2) = 1 for the round disk.
The Schottky double has Mod_double = 2 Mod and Area_double = 2 Area (reflection-symmetric
extremal), so the bound is the same on the double.
RAM: one sparse solve at a time; run under scripts/memguard.py with --workers <= 2.
"""
import argparse
import json
import math
import os
import time
from multiprocessing import Pool

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import dijkstra
from scipy.sparse.linalg import spsolve

import run_mcshane_coarea_ot_attack as R

PI = math.pi
OUT = "results/schottky_modulus"
ALPHAS = [PI * k / 16 for k in range(1, 16)]


def stiffness(e1, e2, area, T, V):
    """P1 stiffness from per-triangle local edge vectors (exact in each chart)."""
    # vertex positions in a local frame: x0 = 0, x1 = e1, x2 = e2
    g11, g12, g22 = (e1 * e1).sum(1), (e1 * e2).sum(1), (e2 * e2).sum(1)
    det = np.maximum(g11 * g22 - g12 * g12, 1e-300)
    # gradients of barycentric coords in the (e1, e2) dual basis: G^{-1}
    i11, i12, i22 = g22 / det, -g12 / det, g11 / det
    # grad phi1 . grad phi1 = i11, grad phi2 . grad phi2 = i22, phi1.phi2 = i12,
    # phi0 = 1 - phi1 - phi2
    k11, k22, k12 = i11, i22, i12
    k01, k02 = -(k11 + k12), -(k12 + k22)
    k00 = -(k01 + k02)
    loc = np.stack([k00, k01, k02, k01, k11, k12, k02, k12, k22], 1) * area[:, None]
    r = T[:, [0, 0, 0, 1, 1, 1, 2, 2, 2]].ravel()
    c = T[:, [0, 1, 2, 0, 1, 2, 0, 1, 2]].ravel()
    return sp.coo_matrix((loc.ravel(), (r, c)), shape=(V, V)).tocsr()


def solve_modulus(K, d0, d1):
    V = K.shape[0]
    fixed = np.zeros(V, bool)
    fixed[d0] = True
    fixed[d1] = True
    u = np.zeros(V)
    u[d1] = 1.0
    free = np.where(~fixed)[0]
    Kff = K[free][:, free].tocsc()
    rhs = -K[free][:, np.where(fixed)[0]] @ u[fixed]
    u[free] = spsolve(Kff, rhs)
    return float(u @ (K @ u)), u


def arcs(nb, alpha, phase=0.0):
    th = 2 * PI * np.arange(nb) / nb
    a0 = np.where(R.circ(th, phase) <= alpha / 2 + 1e-12)[0]
    a1 = np.where(R.circ(th, phase + PI) <= alpha / 2 + 1e-12)[0]
    return a0, a1


def run_config(cfg):
    t0 = time.time()
    g, ell, L, nb = cfg["g"], cfg["ell"], cfg["L"], cfg["nb"]
    S = R.build_surface(g, ell, L, nb)
    if S is None:
        return dict(cfg, status="infeasible_placement")
    e1, e2, area_T = R.tri_geometry(S)
    T, V = S["T"], S["V"]
    K = stiffness(e1, e2, area_T, T, V)
    G = R.build_graph(S)
    area = float(area_T.sum())
    res = dict(cfg, status="ok", V=int(V), area=area, alpha=[], mod=[], mod_gap=[],
               L_arc=[], bound=[], dual_prod=[])
    if g == 0:
        # stereographic image of the hemisphere mesh: flat unit disk, same boundary
        P = S["P"]
        Q = np.zeros_like(P)
        Q[:, :2] = P[:, :2] / (1 + P[:, 2:3])
        Kd = stiffness(Q[T[:, 1]] - Q[T[:, 0]], Q[T[:, 2]] - Q[T[:, 0]],
                       0.5 * np.abs(np.cross(Q[T[:, 1]] - Q[T[:, 0]],
                                             Q[T[:, 2]] - Q[T[:, 0]])[:, 2]), T, V)
        res["mod_disk"] = []
    for alpha in ALPHAS:
        a0, a1 = arcs(nb, alpha)
        m, _ = solve_modulus(K, a0, a1)
        # dual family: the two gaps (complementary arcs), rotated by pi/2
        b0, b1 = arcs(nb, PI - alpha, PI / 2)
        mg, _ = solve_modulus(K, b0, b1)
        D = dijkstra(G, indices=a0, min_only=True)
        Lm = float(D[a1].min())
        res["alpha"].append(alpha)
        res["mod"].append(m)
        res["mod_gap"].append(mg)
        res["L_arc"].append(Lm)
        res["bound"].append(m * min(Lm, PI - alpha) ** 2)
        res["dual_prod"].append(m * mg)
        if g == 0:
            res["mod_disk"].append(solve_modulus(Kd, a0, a1)[0])
    res["best_bound"] = max(res["bound"])
    res["best_alpha"] = res["alpha"][int(np.argmax(res["bound"]))]
    th = 2 * PI * np.arange(nb) / nb
    Dbb = np.zeros(nb)
    for s0 in range(0, nb, 32):
        src = np.arange(s0, min(nb, s0 + 32))
        D = dijkstra(G, indices=src)[:, :nb]
        Dbb[src] = (R.circ(th[src][:, None], th[None, :]) - D).max(1)
    res["shortcut_defect"] = float(Dbb.max())
    res["admissible"] = bool(res["shortcut_defect"] <= 0.02)
    res["secs"] = time.time() - t0
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    ck = os.path.join(OUT, "configs.jsonl")
    done = set()
    if os.path.exists(ck):
        for line in open(ck):
            d = json.loads(line)
            done.add((d["g"], d["ell"], d["L"], d["nb"]))
    cfgs = [dict(g=0, ell=0.0, L=0.0, nb=nb) for nb in (128, 256, 512)]
    for g in range(1, 5):
        for ell in (0.05, 0.25, 0.75, 1.5, 2.5):
            for L in (0.5, 1.5):
                cfgs.append(dict(g=g, ell=ell, L=L, nb=256))
    cfgs = [c for c in cfgs if (c["g"], c["ell"], c["L"], c["nb"]) not in done]
    print(f"{len(cfgs)} configs to run, {len(done)} checkpointed", flush=True)
    with Pool(min(a.workers, 2), maxtasksperchild=1) as pool:
        for res in pool.imap_unordered(run_config, cfgs):
            with open(ck, "a") as fh:
                fh.write(json.dumps(res) + "\n")
            print(res["g"], res["ell"], res["L"], res["nb"], res["status"],
                  round(res.get("best_bound", 0), 4), round(res.get("secs", 0), 1), flush=True)


if __name__ == "__main__":
    main()
