#!/usr/bin/env python3
"""McShane–Whitney / coarea / Kantorovich coupling on genus-g fillings of the circle.

Model surfaces.  M_g = round unit hemisphere (boundary = equator, length 2pi) with 2g geodesic
discs of radius r removed and g flat cylinders (circumference ell = 2pi sin r, length L) glued
isometrically along the hole circles.  ell is the waist (systole candidate) of each handle.

For each surface:
  * intrinsic distances by Dijkstra on a 3-hop stencil whose edge lengths are exact chart
    geodesics (great-circle arcs on the sphere part, flat geodesics on cylinders), so the graph
    metric is an upper bound on the true metric that converges under refinement;
  * admissibility: d_M(a, b) >= d_S1(a, b) on all boundary pairs (else handles are shortcuts);
  * boundary potentials: dipole potentials d_S1(., p) (optimal W1 potentials for delta_p ->
    delta_-p) and the LP-optimal W1 potential for semicircle-to-semicircle transport;
  * McShane f~ = max_j (f_j - d(., b_j)), Whitney f^ = min_j (f_j + d(., b_j));
  * coarea integral sum_T |grad f|_T A_T, exact piecewise-linear slice profile H(t), and the
    boundary-forced slice floor (minimal matching of level-crossing points in d_S1).

RAM: distances are streamed in source batches; nothing quadratic in V is materialized.
Run under scripts/memguard.py with --workers <= 2 (CLAUDE.md).
"""
import argparse
import json
import math
import os
import time
from multiprocessing import Pool

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import ConvexHull

PI = math.pi
OUT = "results/mcshane_coarea_ot"


# ------------------------------------------------------------------ mesh construction
def frame(c):
    a = np.array([1.0, 0, 0]) if abs(c[0]) < 0.9 else np.array([0, 1.0, 0])
    e1 = np.cross(c, a)
    e1 /= np.linalg.norm(e1)
    return e1, np.cross(c, e1)


def sph_pt(c, e1, e2, rho, phi):
    return (np.cos(rho) * c[None] + np.sin(rho) * (np.cos(phi)[:, None] * e1[None]
                                                   + np.sin(phi)[:, None] * e2[None]))


def place_holes(g, r, margin):
    """2g centres with pairwise distance > 2(r+margin), colatitude <= pi/2 - r - margin."""
    if g == 0:
        return []
    cmax = PI / 2 - r - margin - 0.05
    if cmax <= 0:
        return None
    best = None
    for trial in range(400):
        rng = np.random.default_rng(trial)
        cs = []
        for _ in range(4000):
            if len(cs) == 2 * g:
                break
            th = math.acos(1 - rng.random() * (1 - math.cos(cmax)))
            ph = rng.random() * 2 * PI
            c = np.array([math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph),
                          math.cos(th)])
            if all(math.acos(min(1, c @ d)) > 2 * (r + margin) for d in cs):
                cs.append(c)
        if len(cs) == 2 * g:
            best = cs
            break
    return best


def build_surface(g, ell, L, nb, seed=0):
    h = 2 * PI / nb                          # target edge length = boundary spacing
    r = math.asin(min(ell / (2 * PI), 0.99))
    m = max(24, int(math.ceil(2 * PI * math.sin(r) / h)))
    # graded rings rho_0 = r, rho_{k+1} = rho_k (1 + 2pi/m) until spacing reaches h
    rhos = [r]
    while 2 * PI * math.sin(rhos[-1]) / m < h and len(rhos) < 400:
        rhos.append(rhos[-1] * (1 + 2 * PI / m))
    margin = rhos[-1] - r + h
    cs = place_holes(g, r, margin)
    if cs is None:
        return None
    pts = [np.stack([np.cos(2 * PI * np.arange(nb) / nb),
                     np.sin(2 * PI * np.arange(nb) / nb), np.zeros(nb)], 1)]
    nint = int(2 * PI / (h * h * math.sqrt(3) / 2))
    z0 = math.sin(0.6 * h)
    i = np.arange(nint) + 0.5
    z = z0 + (1 - z0) * i / nint
    ph = i * PI * (3 - math.sqrt(5))
    s = np.sqrt(1 - z * z)
    fib = np.stack([s * np.cos(ph), s * np.sin(ph), z], 1)
    for c in cs:
        fib = fib[np.arccos(np.clip(fib @ c, -1, 1)) > rhos[-1] + 0.5 * h]
    ring0 = []
    for c in cs:
        e1, e2 = frame(c)
        for k, rho in enumerate(rhos):
            phi = 2 * PI * (np.arange(m) + 0.5 * (k % 2)) / m
            if k == 0:
                ring0.append(sum(len(p) for p in pts) + np.arange(m))
            pts.append(sph_pt(c, e1, e2, rho, phi))
    pts.append(fib)
    P = np.concatenate(pts)
    nS = len(P)
    tri = ConvexHull(P).simplices
    isb = np.zeros(nS, bool)
    isb[:nb] = True
    keep = ~isb[tri].all(1)
    for rg in ring0:
        inr = np.zeros(nS, bool)
        inr[rg] = True
        keep &= ~inr[tri].all(1)
    tri = tri[keep]
    chart = -np.ones(len(tri), int)
    # cylinders
    cyl_uv = {}                              # vertex -> (handle, s, phi) for cylinder chart
    cyl_tris, cyl_chart = [], []
    nextv = nS
    J = max(2, min(400, int(math.ceil(L / max(ell / m, 1e-9))))) if g else 0
    for hdx in range(g):
        a, b = ring0[2 * hdx], ring0[2 * hdx + 1]
        rings = [a]
        for j in range(1, J):
            rings.append(np.arange(nextv, nextv + m))
            nextv += m
        rings.append(b)
        for j, rg in enumerate(rings):
            for k in range(m):
                cyl_uv.setdefault(hdx, {})[int(rg[k])] = (j * L / J, 2 * PI * k / m)
        for j in range(J):
            u, v = rings[j], rings[j + 1]
            for k in range(m):
                k1 = (k + 1) % m
                cyl_tris += [(u[k], u[k1], v[k]), (u[k1], v[k1], v[k])]
                cyl_chart += [hdx, hdx]
    V = nextv
    T = np.concatenate([tri, np.array(cyl_tris, int).reshape(-1, 3)])
    chart = np.concatenate([chart, np.array(cyl_chart, int)])
    return dict(P=P, nS=nS, V=V, T=T, chart=chart, cyl_uv=cyl_uv, cs=cs, r=r, m=m, J=J,
                ell=2 * PI * math.sin(r), L=L, g=g, nb=nb, rho_out=rhos[-1])


def cyl_coords(S, hdx, vs):
    d = S["cyl_uv"][hdx]
    return np.array([d[int(v)] for v in vs])


def cyl_len(S, s1, p1, s2, p2):
    dp = np.abs((p1 - p2 + PI) % (2 * PI) - PI)
    return np.hypot(s1 - s2, S["ell"] / (2 * PI) * dp)


def build_graph(S, hops=3):
    T, nS, V = S["T"], S["nS"], S["V"]
    I = np.concatenate([T[:, 0], T[:, 1], T[:, 2]])
    Jx = np.concatenate([T[:, 1], T[:, 2], T[:, 0]])
    A = sp.coo_matrix((np.ones(len(I)), (I, Jx)), shape=(V, V)).tocsr()
    A = ((A + A.T) > 0).astype(np.float32)
    B = A.copy()
    for _ in range(hops - 1):
        B = ((B + B @ A) > 0).astype(np.float32)
    B = sp.triu(B, 1).tocoo()
    i, j = B.row, B.col
    w = np.full(len(i), np.inf)
    # cylinder pairs (both endpoints in the same cylinder)
    for hdx, d in S["cyl_uv"].items():
        inC = np.zeros(V, bool)
        inC[list(d.keys())] = True
        sel = inC[i] & inC[j]
        if sel.any():
            ci, cj = cyl_coords(S, hdx, i[sel]), cyl_coords(S, hdx, j[sel])
            w[sel] = np.minimum(w[sel], cyl_len(S, ci[:, 0], ci[:, 1], cj[:, 0], cj[:, 1]))
    # sphere pairs whose great-circle arc avoids every hole
    sel = (i < nS) & (j < nS)
    P = S["P"]
    pi_, pj = P[i[sel]], P[j[sel]]
    ln = np.arccos(np.clip((pi_ * pj).sum(1), -1, 1))
    ok = np.ones(sel.sum(), bool)
    for c in S["cs"]:
        for tq in (0.25, 0.5, 0.75):
            q = (1 - tq) * pi_ + tq * pj
            q /= np.linalg.norm(q, axis=1, keepdims=True)
            ok &= np.arccos(np.clip(q @ c, -1, 1)) >= S["r"] * (1 - 1e-9)
    ws = w[sel]
    ws[ok] = np.minimum(ws[ok], ln[ok])
    w[sel] = ws
    fin = np.isfinite(w)
    G = sp.coo_matrix((w[fin], (i[fin], j[fin])), shape=(V, V)).tocsr()
    return G + G.T


def tri_geometry(S):
    """Per-triangle local 3D coordinates (sphere: chordal; cylinder: flat (s, arc, 0))."""
    T, chart, P = S["T"], S["chart"], S["P"]
    X = np.zeros((len(T), 3, 3))
    sph = chart < 0
    X[sph] = P[T[sph]]
    for hdx in range(S["g"]):
        idx = np.where(chart == hdx)[0]
        if len(idx) == 0:
            continue
        uv = cyl_coords(S, hdx, T[idx].ravel()).reshape(len(idx), 3, 2)
        ph = uv[:, :, 1]
        ph = ph[:, :1] + ((ph - ph[:, :1] + PI) % (2 * PI) - PI)
        X[idx, :, 0] = uv[:, :, 0]
        X[idx, :, 1] = S["ell"] / (2 * PI) * ph
    e1, e2 = X[:, 1] - X[:, 0], X[:, 2] - X[:, 0]
    area = 0.5 * np.linalg.norm(np.cross(e1, e2), axis=1)
    return e1, e2, area


def grad_norm(e1, e2, f, T):
    df1, df2 = f[T[:, 1]] - f[T[:, 0]], f[T[:, 2]] - f[T[:, 0]]
    g11, g12, g22 = (e1 * e1).sum(1), (e1 * e2).sum(1), (e2 * e2).sum(1)
    det = np.maximum(g11 * g22 - g12 * g12, 1e-300)
    q = (g22 * df1 ** 2 - 2 * g12 * df1 * df2 + g11 * df2 ** 2) / det
    return np.sqrt(np.maximum(q, 0))


def slice_profile(f, T, w, tgrid, block=20000):
    """W(t) = sum_T w_T * |{f < t} ∩ T| / |T| for piecewise-linear f (exact)."""
    W = np.zeros(len(tgrid))
    for s0 in range(0, len(T), block):
        v = np.sort(f[T[s0:s0 + block]], axis=1)
        a, b, c = v[:, :1], v[:, 1:2], v[:, 2:]
        t = tgrid[None, :]
        e = 1e-15
        F1 = (t - a) ** 2 / np.maximum((b - a) * (c - a), e)
        F2 = 1 - (c - t) ** 2 / np.maximum((c - a) * (c - b), e)
        F = np.where(t <= a, 0.0, np.where(t >= c, 1.0, np.where(t <= b, F1, F2)))
        W += (w[s0:s0 + block, None] * F).sum(0)
    return W


# ------------------------------------------------------------------ boundary OT
def circ(a, b):
    d = np.abs(a - b) % (2 * PI)
    return np.minimum(d, 2 * PI - d)


def w1_lp(nb, mu):
    """Kantorovich dual on the cycle graph: max sum f mu, |f_{i+1}-f_i| <= h, f_0 = 0."""
    h = 2 * PI / nb
    rows, cols, vals = [], [], []
    for i in range(nb):
        k = (i + 1) % nb
        rows += [2 * i, 2 * i, 2 * i + 1, 2 * i + 1]
        cols += [k, i, i, k]
        vals += [1, -1, 1, -1]
    A = sp.coo_matrix((vals, (rows, cols)), shape=(2 * nb, nb)).tocsr()
    bounds = [(0, 0)] + [(None, None)] * (nb - 1)
    res = linprog(-mu, A_ub=A, b_ub=np.full(2 * nb, h), bounds=bounds, method="highs")
    F = np.cumsum(mu)
    exact = h * np.abs(F - np.median(F)).sum()
    return res.x, -res.fun, exact


def boundary_floor(fb, theta, tgrid):
    """Min-matching length of the points where the boundary data crosses level t."""
    out = np.zeros(len(tgrid))
    f1 = np.roll(fb, -1)
    th1 = np.where(np.roll(theta, -1) < theta, np.roll(theta, -1) + 2 * PI, np.roll(theta, -1))
    for q, t in enumerate(tgrid):
        idx = np.where((fb - t) * (f1 - t) < 0)[0]
        if len(idx) < 2:
            continue
        lam = (t - fb[idx]) / (f1[idx] - fb[idx])
        x = np.sort((theta[idx] + lam * (th1[idx] - theta[idx])) % (2 * PI))
        if len(x) % 2:
            continue
        d = circ(x, np.roll(x, -1))
        out[q] = min(d[0::2].sum(), d[1::2].sum())
    return out


# ------------------------------------------------------------------ one configuration
def run_config(cfg):
    t0 = time.time()
    g, ell, L, nb = cfg["g"], cfg["ell"], cfg["L"], cfg["nb"]
    S = build_surface(g, ell, L, nb)
    if S is None:
        return dict(cfg, status="infeasible_placement")
    G = build_graph(S)
    e1, e2, area_T = tri_geometry(S)
    T, V = S["T"], S["V"]
    theta = 2 * PI * np.arange(nb) / nb
    # boundary potentials
    pots = {}
    for k in range(8):
        p = 2 * PI * k / 8
        pots[f"dipole_{k}"] = circ(theta, p)
    mu = np.where(theta < PI, 1.0, -1.0) * (1.0 / nb)    # (mu+ - mu-), each of mass 1/2
    f_lp, w1_val, w1_exact = w1_lp(nb, mu)
    pots["lp_semicircle"] = f_lp - f_lp.mean()
    names = list(pots)
    F = np.stack([pots[n] for n in names])            # (P, nb)
    mc = np.full((len(names), V), -np.inf)
    wh = np.full((len(names), V), np.inf)
    Dbb = np.zeros((nb, nb))
    bs = 32
    for s0 in range(0, nb, bs):
        src = np.arange(s0, min(nb, s0 + bs))
        D = dijkstra(G, indices=src)                  # (bs, V)
        Dbb[src] = D[:, :nb]
        for pi_ in range(len(names)):
            fj = F[pi_, src][:, None]
            mc[pi_] = np.maximum(mc[pi_], (fj - D).max(0))
            wh[pi_] = np.minimum(wh[pi_], (fj + D).min(0))
        del D
    dS = circ(theta[:, None], theta[None, :])
    shortcut = float((dS - Dbb).max())
    area = float(area_T.sum())
    res = dict(cfg, status="ok", V=int(V), ntri=int(len(T)), m=S["m"], J=S["J"],
               r=S["r"], ell_true=S["ell"], area=area, area_minus_2pi=area - 2 * PI,
               area_formula=2 * PI - g * 4 * PI * (1 - math.cos(S["r"])) + g * S["ell"] * L,
               shortcut_defect=shortcut, admissible=bool(shortcut <= 0.02),
               w1_lp=float(w1_val), w1_exact=float(w1_exact))
    if g == 0:   # distance accuracy against exact great-circle distances
        P = S["P"]
        dex = np.arccos(np.clip(P[:nb] @ P[:S["nS"]].T, -1, 1))
        dG = dijkstra(G, indices=np.arange(0, nb, nb // 8))[:, :S["nS"]]
        rel = (dG - dex[::nb // 8]) / np.maximum(dex[::nb // 8], 1e-9)
        res["dist_rel_err_mean"] = float(rel[dex[::nb // 8] > 0.1].mean())
        res["dist_rel_err_max"] = float(rel[dex[::nb // 8] > 0.1].max())
    tgrid = np.linspace(-PI, 2 * PI, 601)
    prof = {}
    for pi_, n in enumerate(names):
        for kind, f in (("mcshane", mc[pi_]), ("whitney", wh[pi_])):
            gn = grad_norm(e1, e2, f, T)
            w = gn * area_T
            lo, hi = float(f.min()), float(f.max())
            tg = np.linspace(lo, hi, 241)
            Wt = slice_profile(f, T, w, tg)
            Ht = np.gradient(Wt, tg)
            fl = boundary_floor(F[pi_], theta, tg)
            key = f"{n}/{kind}"
            res[key] = dict(
                coarea=float(w.sum()), coarea_clip=float((np.minimum(gn, 1) * area_T).sum()),
                eff=float(w.sum() / area), grad_max=float(gn.max()),
                grad_p99=float(np.quantile(gn, 0.99)),
                bdry_agree=float(np.abs(f[:nb] - F[pi_]).max()),
                floor_int=float(np.trapezoid(fl, tg)),
                slice_ge_floor_frac=float((Ht >= fl - 0.05).mean()))
            if n in ("dipole_0", "lp_semicircle"):
                prof[key] = dict(t=tg[::4].tolist(), H=Ht[::4].tolist(), floor=fl[::4].tolist())
    res["secs"] = time.time() - t0
    res["profiles"] = prof
    return res


def floor_sup_search(nb=512, trials=4000, seed=1):
    """Sup over 1-Lipschitz boundary data of the integrated slice floor (1D, cheap)."""
    rng = np.random.default_rng(seed)
    theta = 2 * PI * np.arange(nb) / nb
    tg = np.linspace(-4, 4, 801)
    best = (0.0, None)
    rows = []
    for k in range(trials):
        K = int(rng.integers(1, 7))
        a = rng.normal(size=K) / np.arange(1, K + 1) ** rng.uniform(0, 2)
        b = rng.normal(size=K) / np.arange(1, K + 1) ** rng.uniform(0, 2)
        n = np.arange(1, K + 1)[:, None]
        f = (a[:, None] * np.cos(n * theta) + b[:, None] * np.sin(n * theta)).sum(0)
        df = (np.roll(f, -1) - f) / (2 * PI / nb)
        f = f / np.abs(df).max()
        val = float(np.trapezoid(boundary_floor(f, theta, tg), tg))
        rows.append(val)
        if val > best[0]:
            best = (val, K)
    dip = float(np.trapezoid(boundary_floor(circ(theta, 0.0), theta, tg), tg))
    return dict(trials=trials, best=best[0], best_K=best[1], dipole=dip,
                pi2_over_2=PI ** 2 / 2, mean=float(np.mean(rows)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--nb", type=int, nargs="+", default=[256, 512])
    ap.add_argument("--quick", action="store_true")
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    ck = os.path.join(OUT, "configs.jsonl")
    done = set()
    if os.path.exists(ck):
        for line in open(ck):
            d = json.loads(line)
            done.add((d["g"], d["ell"], d["L"], d["nb"]))
    ells = [0.05, 0.25, 0.75, 1.5, 2.5]
    Ls = [0.5, 1.5]
    cfgs = []
    for nb in a.nb:
        cfgs.append(dict(g=0, ell=0.0, L=0.0, nb=nb))
        for g in range(1, 5):
            for ell in ells:
                for L in Ls:
                    cfgs.append(dict(g=g, ell=ell, L=L, nb=nb))
    if a.quick:
        cfgs = cfgs[:3]
    cfgs = [c for c in cfgs if (c["g"], c["ell"], c["L"], c["nb"]) not in done]
    print(f"{len(cfgs)} configs to run, {len(done)} checkpointed", flush=True)
    with Pool(min(a.workers, 2), maxtasksperchild=1) as pool:
        for res in pool.imap_unordered(run_config, cfgs):
            with open(ck, "a") as fh:
                fh.write(json.dumps(res) + "\n")
            print(res["g"], res["ell"], res["L"], res["nb"], res["status"],
                  round(res.get("area", 0), 4), round(res.get("secs", 0), 1), flush=True)
    sup = floor_sup_search()
    json.dump(sup, open(os.path.join(OUT, "floor_sup_search.json"), "w"), indent=1)
    print("floor sup search", sup, flush=True)


if __name__ == "__main__":
    main()
