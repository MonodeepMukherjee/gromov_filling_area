#!/usr/bin/env python3
"""Voronoi cells of rim points on explicit fillings of genus 0-3: tests of the ribbon-graph plan.

The surfaces are domes over the unit circle with arch handles (half-buried tori). They lie outside
the open unit ball, so radial projection is 1-Lipschitz and they fill the circle without
shortcuts. The dome is not round: on the round hemisphere all cells meet at the pole. Distances are exact polyhedral geodesics (MMP) on a marching-cubes mesh.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/voronoi_ribbon.py
"""
import json
import math
from multiprocessing import Pool
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results" / "voronoi_ribbon"
TAU = 2 * math.pi
# (colatitude, longitude, major radius, tube radius, twist) of each handle
HANDLES = [(0.75, 0.3, 0.40, 0.17, 1.35), (0.75, 2.4, 0.38, 0.16, 1.7), (0.75, 4.5, 0.36, 0.15, 1.5)]
SWEEP = [4, 8, 16, 32, 64]


# ---------------------------------------------------------------- mesh
def dome_radius(u):
    """Distance from the origin to the dome in direction u."""
    from scipy.optimize import brentq
    return brentq(lambda t: (t * u[0]) ** 2 + (t * u[1]) ** 2
                  + (t * u[2]) ** 2 * (1 - 0.55 * (t * u[0] + 0.15) ** 2) - 1, 0.9, 1.35)


def refine(T, n, D):
    """One midpoint subdivision; columns of D are interpolated linearly."""
    E, inv = np.unique(np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), axis=1),
                       axis=0, return_inverse=True)
    m = n + inv.reshape(3, -1)
    a, b, c = T.T
    T2 = np.vstack([np.c_[a, m[0], m[2]], np.c_[m[0], b, m[1]], np.c_[m[2], m[1], c],
                    np.c_[m[0], m[1], m[2]]])
    return T2, np.vstack([D, (D[E[:, 0]] + D[E[:, 1]]) / 2])


def surface(genus, h=0.03):
    """Mesh (V, T) of the hemisphere with `genus` arch handles; the rim is z = 0."""
    from skimage.measure import marching_cubes
    x = np.arange(-1.3, 1.3 + h, h) + 0.0037
    z = np.arange(0, 1.6 + h, h)
    P = np.stack(np.meshgrid(x, x, z, indexing="ij"), -1)
    # dome x² + y² + z²(1 - s) = 1 with s >= 0: outside the ball, equal to it on the rim
    s0 = 0.55 * (P[..., 0] + 0.15) ** 2
    F = (P[..., 0] ** 2 + P[..., 1] ** 2 + P[..., 2] ** 2 * np.clip(1 - s0, 0.2, 1) - 1) / 2
    for col, lon, R, t, tw in HANDLES[:genus]:
        u = np.array([math.sin(col) * math.cos(lon), math.sin(col) * math.sin(lon), math.cos(col)])
        c = u * dome_radius(u)
        e1 = np.array([math.cos(col) * math.cos(lon), math.cos(col) * math.sin(lon), -math.sin(col)])
        e2 = np.cross(u, e1)
        a = math.cos(tw) * e1 + math.sin(tw) * e2
        Q = P - c
        n = Q @ np.cross(u, a)
        G = np.hypot(np.hypot(Q @ u, Q @ a) - R, n) - t
        k = 0.05  # polynomial smooth minimum: only adds material outside the ball
        s = np.clip(0.5 + 0.5 * (F - G) / k, 0, 1)
        F = F * (1 - s) + G * s - k * s * (1 - s)
    V, T, _, _ = marching_cubes(F, 0.0, spacing=(h, h, h))
    V = V + np.array([x[0], x[0], 0.0])
    T = T.astype(np.int64)
    # weld tiny edges' duplicate vertices, drop collapsed faces
    key = np.unique(np.round(V / 1e-7).astype(np.int64), axis=0, return_inverse=True)[1].ravel()
    W = np.zeros((key.max() + 1, 3))
    W[key] = V
    T = key[T]
    T = T[(T[:, 0] != T[:, 1]) & (T[:, 1] != T[:, 2]) & (T[:, 0] != T[:, 2])]
    return W, T


def edges(T):
    E = np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), axis=1)
    return np.unique(E, axis=0, return_counts=True)


def rim_vertices(V, T):
    E, c = edges(T)
    r = np.unique(E[c == 1])
    assert np.abs(V[r, 2]).max() < 1e-9
    return r[np.argsort(np.arctan2(V[r, 1], V[r, 0]))]


def components(n, pairs):
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    pairs = np.asarray(pairs, dtype=np.int64).reshape(-1, 2)
    m = coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(n, n))
    return connected_components(m, directed=False)


def tri_areas(V, T):
    return 0.5 * np.linalg.norm(np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]]), axis=1)


# ---------------------------------------------------------------- geodesics
def _dist(args):
    import pygeodesic.geodesic as pg
    V, T, src = args
    d, _ = pg.PyGeodesicAlgorithmExact(V, T).geodesicDistances(np.atleast_1d(src))
    return d


# ---------------------------------------------------------------- Voronoi topology
def voronoi_topology(V, T, lab, N):
    """Topology of the cells and of the ribbon graph from the vertex labels."""
    E, _ = edges(T)
    le, lt = lab[E], lab[T]
    same = le[:, 0] == le[:, 1]
    mono = (lt[:, 0] == lt[:, 1]) & (lt[:, 1] == lt[:, 2])
    chi = (np.bincount(lab, minlength=N) - np.bincount(le[same, 0], minlength=N)
           + np.bincount(lt[mono, 0], minlength=N))
    nc, comp = components(len(V), E[same])
    b0 = np.array([len(np.unique(comp[lab == i])) for i in range(N)])
    b1 = b0 - chi
    # ribbon graph: node for each mixed edge, arcs through two-label triangles, Y for three labels
    n = len(V)
    mixed = np.flatnonzero(~same)
    ekey = E[mixed, 0] * n + E[mixed, 1]
    Tm = np.sort(T[~mono], axis=1)
    lm = lab[Tm]
    sides = ((0, 1), (1, 2), (0, 2))
    node = np.stack([np.searchsorted(ekey, Tm[:, p] * n + Tm[:, q]) for p, q in sides], 1)
    cut = np.stack([lm[:, p] != lm[:, q] for p, q in sides], 1)
    two = cut.sum(1) == 2
    arcs = node[two][cut[two]].reshape(-1, 2)
    ys = int((~two).sum())
    joints = np.c_[node[~two].ravel(), len(mixed) + np.repeat(np.arange(ys), 3)]
    nn = len(mixed) + ys
    comps, _ = components(nn, np.vstack([arcs, joints]))
    g_b1 = len(arcs) + len(joints) - nn + comps
    # connected pieces of V_i ∩ V_j
    _, piece = components(nn, arcs)
    pairs = {}
    for k, m in enumerate(mixed):
        i, j = sorted(lab[E[m]])
        pairs.setdefault((int(i), int(j)), {}).setdefault(int(piece[k]), []).append(m)
    return dict(b0=b0, b1=b1, ribbon_b1=int(g_b1), ribbon_components=int(comps), trivalent=ys,
                pairs=pairs, E=E, lab=lab)


def connect_cells(D, T, sites):
    """Labels argmin D, with fragments cut off from their site moved to the next best cell.

    True cells are connected (star-shaped); fragments come from cells thinner than the mesh.
    Returns the labels and the fraction of vertices moved."""
    E, _ = edges(T)
    lab0 = D.argmin(1)
    lab, W = lab0.copy(), D
    for _ in range(12):
        _, c = components(len(D), E[lab[E[:, 0]] == lab[E[:, 1]]])
        bad = np.flatnonzero(c != c[sites][lab])
        if not len(bad):
            break
        W = W.copy() if W is D else W
        W[bad, lab[bad]] = np.inf
        lab[bad] = W[bad].argmin(1)
    return lab, float((lab != lab0).mean())


def handle_pairs(top, rim):
    """Pairs of disk cells that touch in k >= 2 pieces, with some loop through them not separating.

    Every separating loop encloses a part of the surface that does not reach the rim."""
    E, lab, out = top["E"], top["lab"], {}
    onrim = np.zeros(len(lab), bool)
    onrim[rim] = True
    for (i, j), pc in top["pairs"].items():
        if len(pc) < 2 or top["b1"][i] or top["b1"][j] or top["b0"][i] > 1 or top["b0"][j] > 1:
            continue
        rest = (lab != i) & (lab != j)
        _, c = components(len(lab), E[rest[E].all(1)])
        enclosed = len(np.setdiff1d(np.unique(c[rest]), np.unique(c[rest & onrim])))
        if enclosed < len(pc) - 1:
            out[i, j] = pc
    return out


# ---------------------------------------------------------------- level sets
def level(V, T, R, r):
    """Area {R <= r}, level-set component lengths, genus of the sublevel set."""
    f = R[T]
    below = f <= r
    n = below.sum(1)
    area = tri_areas(V, T)
    A = area[n == 3].sum()
    segs, ends = [], []
    for k in np.flatnonzero((n == 1) | (n == 2)):
        t, b = T[k], below[k]
        a = int(np.flatnonzero(b == (n[k] == 1))[0])
        o = [(a + 1) % 3, (a + 2) % 3]
        w = [(r - R[t[a]]) / (R[t[q]] - R[t[a]]) for q in o]
        p = [V[t[a]] + w[i] * (V[t[o[i]]] - V[t[a]]) for i in range(2)]
        segs.append(np.linalg.norm(p[0] - p[1]))
        ends.append([tuple(sorted((int(t[a]), int(t[q])))) for q in o])
        small = area[k] * w[0] * w[1]
        A += small if n[k] == 1 else area[k] - small
    ids = {}
    pr = [[ids.setdefault(e, len(ids)) for e in s] for s in ends]
    nc, c = components(len(ids), pr) if ids else (0, None)
    ell = np.bincount(c[[p[0] for p in pr]], weights=segs, minlength=nc) if ids else np.zeros(0)
    vs = R <= r
    E, _ = edges(T)
    chi = vs.sum() - vs[E].all(1).sum() + vs[T].all(1).sum()
    return A, ell, (2 - (nc + 1) - chi) / 2


# ---------------------------------------------------------------- Operation A
def interp(V, T, vt, P, D):
    """Piecewise-linear interpolation of the columns of D at surface points P."""
    out = []
    for p in P:
        best = (1e9, None, None)
        for v in np.argsort(((V - p) ** 2).sum(1))[:4]:
            for k in vt[v]:
                a, b, c = V[T[k]]
                M = np.stack([b - a, c - a], 1)
                uv = np.linalg.lstsq(M, p - a, rcond=None)[0]
                w = np.clip([1 - uv.sum(), uv[0], uv[1]], 0, 1)
                w /= w.sum()
                e = np.linalg.norm(w @ V[T[k]] - p)
                if e < best[0]:
                    best = (e, k, w)
        out.append(best[2] @ D[T[best[1]]])
    return np.array(out)


def resample(path, r):
    s = np.r_[0, np.cumsum(np.linalg.norm(np.diff(path, axis=0), axis=1))]
    return np.stack([np.interp(r, s, path[:, k]) for k in range(3)], 1), s[-1]


def operation_a(V, T, sites, D, pairs, E, Df, limit=24):
    """Glue the two geodesics of each doubly touching pair and measure the new rim distance."""
    import pygeodesic.geodesic as pg
    algo = pg.PyGeodesicAlgorithmExact(V, T)
    vt = [[] for _ in V]
    for k, t in enumerate(T):
        for v in t:
            vt[v].append(k)
    N, rows = len(sites), []
    for (i, j), pieces in pairs.items():
        if len(pieces) != 2:
            continue
        # nearest crossing vertex of each piece
        tg = []
        for p in pieces.values():
            w = E[p].ravel()
            w = w[(Df[w, i] + Df[w, j]).argmin()]           # vertex of the refined mesh
            tg.append(int(np.abs(D - Df[w]).max(1).argmin()))  # nearest original vertex
        for i0 in (i, j):
            q = V[sites[i0]]
            fwd = np.array([-q[1], q[0], 0])
            paths = []
            for v in tg:
                _, p = algo.geodesicDistance(int(sites[i0]), int(v))
                p = np.asarray(p)
                paths.append(p if np.linalg.norm(p[0] - q) < np.linalg.norm(p[-1] - q) else p[::-1])
            Lm = min(resample(p, [0])[1] for p in paths)
            r = np.linspace(0.02, 1, 40) * Lm
            Y = [resample(p, r)[0] for p in paths]
            # the geodesic leaning towards the next site comes first
            c = [((y[7] - q) @ fwd) / np.linalg.norm(y[7] - q) for y in Y]
            if c[0] < c[1]:
                Y, c = Y[::-1], c[::-1]
            nx, pv = (i0 + 1) % N, (i0 - 1) % N
            tot = interp(V, T, vt, Y[0], D[:, [nx]])[:, 0] + interp(V, T, vt, Y[1], D[:, [pv]])[:, 0]
            k = int(tot.argmin())
            rows.append(dict(site=int(i0), other=int(j if i0 == i else i), cos1=float(c[0]),
                             cos2=float(c[1]), before=float(D[sites[nx], pv]),
                             after=float(tot[k]), radius=float(r[k])))
            if len(rows) >= limit:
                return rows
    return rows


# ---------------------------------------------------------------- rotationally symmetric collars
def abel_identity_error():
    """Check the two integrals used in the proof of the sharp symmetric bound."""
    import mpmath as mp
    err = 0
    for F in (0.1, 0.4, 0.8):
        def m(c):
            U = mp.sqrt(c * c - F * F)
            return 2 / mp.pi * (U / c + c / U)
        for x in (F + 0.05, 0.9, 1.3):
            v = mp.quad(lambda c: m(c) * mp.sqrt(x * x - c * c), [F, (F + x) / 2, x])
            err = max(err, abs(v - x * (x - F)))
        v = mp.quad(lambda c: m(c) * mp.pi / 2 * (1 - c), [F, (F + 1) / 2, 1])
        err = max(err, abs(v - (mp.sqrt(1 - F * F) - F * mp.acos(F))))
    return float(err)


def symmetric_collars(n=300, seed=0):
    """Random profiles f(s), stretched until just free of the shortcuts used in the proof.

    Returns the smallest ratio (collar area) / (2 pi sin r) over all profiles and depths."""
    rng = np.random.default_rng(seed)
    f = (np.arange(1500) + 0.5) / 1500          # cells of the profile value, uniform in (0, 1)
    c = np.linspace(0.01, 0.99, 99)
    K = 2 * np.sqrt(np.clip(f[None] ** 2 - c[:, None] ** 2, 0, None)) / f
    ratios, curves = [], []
    for _ in range(n):
        w = np.exp(sum(rng.normal() * np.cos(k * np.pi * f + rng.uniform(0, 6)) for k in range(1, 6)))
        w = w / np.sqrt(1 - f ** 2) ** rng.uniform(0, 1.2)
        w *= (np.pi * (1 - c) / (K @ w)).max() * len(f)     # K @ (w df) >= pi (1 - c), tight
        s = np.cumsum(w[::-1]) / len(f)
        a = np.cumsum((w * f)[::-1]) / len(f)
        k = s <= np.pi / 2
        q = a[k] / np.sin(s[k])
        ratios.append(q[20:].min())
        curves.append((s[k][::25], a[k][::25]))
    return np.array(ratios), curves


# ---------------------------------------------------------------- run
def study(genus, pool, keep):
    V, T = surface(genus)
    E, _ = edges(T)
    assert len(V) - len(E) + len(T) == 1 - 2 * genus
    rim = rim_vertices(V, T)
    ang = np.unwrap(np.arctan2(V[rim, 1], V[rim, 0]))
    Nmax = SWEEP[-1]
    want = -math.pi + 0.11 + TAU * np.arange(Nmax) / Nmax
    sites = rim[np.abs((ang[None] - want[:, None] + math.pi) % TAU - math.pi).argmin(1)]
    jobs = [(V, T, s) for s in sites] + [(V, T, rim)]
    res = pool.map(_dist, jobs, chunksize=4)
    D, R = np.stack(res[:-1], 1), res[-1]
    row = dict(genus=genus, vertices=len(V), area=float(tri_areas(V, T).sum()),
               max_depth=float(R.max()), sweep=[])
    for N in SWEEP:
        st = Nmax // N
        d = D[:, ::st]
        lab = d.argmin(1)
        Tf, Df = T, d
        for _ in range(2):
            Tf, Df = refine(Tf, len(Df), Df)
        Ef, cf = edges(Tf)
        labf, moved = connect_cells(Df, Tf, sites[::st])
        top = voronoi_topology(Df, Tf, labf, N)
        hp = handle_pairs(top, np.unique(Ef[cf == 1]))
        rec = dict(N=N, moved=moved, connected=bool((top["b0"] == 1).all()),
                   non_disk_cells=int((top["b1"] > 0).sum()), cell_b1=int(top["b1"].sum()),
                   ribbon_b1=top["ribbon_b1"],
                   ribbon_components=top["ribbon_components"], trivalent=top["trivalent"],
                   expected_trivalent=N + 4 * genus - 2, handle_pairs=len(hp))
        if N >= 8 and genus:
            rec["operation_a"] = operation_a(V, T, sites[::st], d, hp, top["E"], Df)
        row["sweep"].append(rec)
        if genus == 2 and N in (4, 32):
            keep[f"lab{N}"], keep[f"b1_{N}"] = labf[:len(V)], top["b1"]
    lv = []
    for r in np.linspace(0.03, 0.985, 48) * R.max():
        A, ell, gg = level(V, T, R, r)
        lv.append([float(r), float(A), float(ell.sum()), float((ell ** 2).sum()), gg, len(ell)])
    row["levels"] = lv
    if genus == 2:
        keep.update(V=V.astype(np.float32), T=T.astype(np.int32), R=R.astype(np.float32),
                    sites=sites)
    return row


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    keep, rows = {}, []
    with Pool(2) as pool:
        for g in range(4):
            rows.append(study(g, pool, keep))
            print(f"genus {g}: area {rows[-1]['area']:.4f}", flush=True)
            for q in rows[-1]["sweep"]:
                sh = [round(a["after"] / a["before"], 3) for a in q.get("operation_a", [])]
                print("  ", {k: v for k, v in q.items() if k != "operation_a"}, sh, flush=True)
    ratios, curves = symmetric_collars()
    res = dict(surfaces=rows, abel_error=abel_identity_error(),
               symmetric_min_ratio=float(ratios.min()), symmetric_profiles=len(ratios))
    (OUT / "results.json").write_text(json.dumps(res, indent=1))
    np.savez_compressed(OUT / "genus2_mesh.npz", **keep,
                        curves=np.array([[np.pad(q, (0, 60 - len(q)), constant_values=np.nan)
                                          for q in c] for c in curves[:60]]))
    print("abel", res["abel_error"], "sym", res["symmetric_min_ratio"])


if __name__ == "__main__":
    main()
